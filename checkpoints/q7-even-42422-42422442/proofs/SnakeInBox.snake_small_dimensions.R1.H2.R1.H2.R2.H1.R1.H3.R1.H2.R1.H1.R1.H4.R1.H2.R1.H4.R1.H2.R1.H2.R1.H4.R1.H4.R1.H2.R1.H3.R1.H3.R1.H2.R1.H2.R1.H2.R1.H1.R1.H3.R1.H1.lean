import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s43730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112434528969722038816768052) (lf 936825693676175372) (lf 57349)) (node (lf 3959676955) (lf 3506545) (lf 3959676955) (lf 3959676955)) (node (lf 64324987412517) (lf 864793393237540888) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 950363984107126792) (lf 14027448521) (lf 14027448521))) (node (node (lf 40134926016521) (lf 16846250171) (lf 7674728321559367811092) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 927848736225869854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1531963) (lf 954876376337989660) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 116009617293350) (lf 16711885001) (lf 16711885001))) (node (node (lf 81605370723237347941498886) (lf 3244303) (lf 1062942977796046890) (lf 81605370723237347941498886)) (node (lf 96218878664843) (lf 864774701002719248) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551833775) (lf 9371783751342576058408) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778560549) (lf 1044951124778221630) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403094675) (lf 3277113) (lf 1153052355081388088) (lf 10403094675)) (node (lf 105015105904783) (lf 9371846788543219826704) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311039013061) (lf 954868685796442158) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 7010555456314998652936) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597575) (lf 2023543) (lf 9445471634152094990350) (lf 1597575)) (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 134702322573477) (lf 756691601501437980) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995510293) (lf 950367282910494732) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 92919001325701) (lf 115457101795695841518534718) (lf 8560081973902582349860) (lf 92919001325701)) (node (lf 1384489) (lf 954870335063883822) (lf 1384489) (lf 1384489)) (node (lf 138001528610987) (lf 900814494077878302) (lf 138001528610987) (lf 138001528610987)) (node (lf 137453047988378) (lf 1044928579018317866) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 113811198828687) (lf 3440925) (lf 1062946276330930224) (lf 113811198828687)) (node (lf 130303739125925) (lf 6420178585559972954128) (lf 130303739125925) (lf 130303739125925)) (node (lf 565315) (lf 927837192293302318) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1099005866588143720) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 1153051255569743932) (lf 83418980840616371454885892)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 647243) (lf 900825490670551092) (lf 647243) (lf 647243)) (node (lf 1144045712696983758) (lf 882780298319200264) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 4630683653) (lf 70926621122617) (lf 1062927584633257998) (lf 4630683653)) (node (lf 303139) (lf 107215269789712) (lf 303139) (lf 303139)) (node (lf 34638307680295) (lf 95669054717980) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 1044951121556996110) (lf 974937) (lf 974937))) (node (node (lf 2885804043) (lf 17249067257) (lf 8560226089090658467876) (lf 2885804043)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564735) (lf 927847086958428190) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 116010422599730) (lf 827459) (lf 827459))) (node (node (lf 5435957263) (lf 3227943) (lf 1071954575231483954) (lf 5435957263)) (node (lf 61026184060971) (lf 810742500590780432) (lf 61026184060971) (lf 61026184060971)) (node (lf 1630279) (lf 954865387127341114) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7674485120582419595272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080579607) (lf 3473749) (lf 9003083092232709718120) (lf 2080579607)) (node (lf 864788446778294416) (lf 864783497632743448) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12249124504285802479628) (lf 954868686601748538) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315726417) (lf 8781587002582412951560) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1543626759) (lf 1153058410315284696) (lf 8781442893991406600212) (lf 1543626759)) (node (lf 95119098552453) (lf 11544059932) (lf 95119098552453) (lf 95119098552453)) (node (lf 9076653868811560468630) (lf 105565196288028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 1153037513016737812) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743109) (lf 3449251) (lf 1098969576328593446) (lf 95117487743109)) (node (lf 792726454291169416) (lf 139651064529022) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691405487) (lf 954857690277511208) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892515) (lf 129756532932664) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3195187) (lf 134148203708472) (lf 114910844559503)) (node (lf 61027123585039) (lf 864790094165737488) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729259986953) (lf 1144050656337707128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 6272640657369000624136) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759301641) (lf 3228003) (lf 31337759301641) (lf 31337759301641)) (node (lf 133603213631667) (lf 6862972505321892069400) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 1144030866470584404) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679219) (lf 9445399575458545303564) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 155655) (lf 136905641320661) (lf 1152998479011184652) (lf 155655)) (node (lf 12550627475) (lf 3277173) (lf 12550627475) (lf 12550627475)) (node (lf 64325524332597) (lf 900825488791502872) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912791167120) (lf 936823495659749384) (lf 114912791167120) (lf 114912791167120))) (node (node (lf 79791760605864921497911300) (lf 17248985325) (lf 8707908119275567382548) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 94569275613224) (lf 127005338443943) (lf 127005338443943)) (node (lf 33539064487979) (lf 6420223629252828135454) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 1044951123167608870) (lf 761931) (lf 761931))) (node (node (lf 113809185431691) (lf 3457297) (lf 9445804915917683802154) (lf 113809185431691)) (node (lf 129204227498123) (lf 756683904920027152) (lf 129204227498123) (lf 129204227498123)) (node (lf 9371810785588751548590) (lf 1116998271979421736) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15638241445) (lf 950373883738456132) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013756563) (lf 3277117) (lf 1071961172301299772) (lf 12013756563)) (node (lf 131404458746023) (lf 711652306021744664) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 7822320302841473335342) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927727) (lf 7674647250169005228040) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1335443) (lf 16712130803) (lf 792711603769704462) (lf 1335443)) (node (lf 105014032031887) (lf 3441023) (lf 105014032031887) (lf 105014032031887)) (node (lf 134152566751396) (lf 954849988058529820) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632852) (lf 1071972719187050508) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110511187435657) (lf 141304358887615) (lf 9002812838871671652388) (lf 110511187435657)) (node (lf 57727112241189) (lf 105565197197364) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126004372998078634) (lf 1144008873956327454) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 1098994318964588586) (lf 778319) (lf 778319))) (node (node (lf 7600842271574581174410) (lf 3440927) (lf 8781505959779352690736) (lf 7600842271574581174410)) (node (lf 130304007577741) (lf 7822131135164449013776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 819754099771097140) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1153052355081388115) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3375437) (lf 8781695118660283990078) (lf 117110136283283)) (node (lf 97318524526737) (lf 6715326495137909162008) (lf 97318524526737) (lf 97318524526737)) (node (lf 1053955576127045770) (lf 1144019870549000244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144045712428351662) (lf 1071931485487333384) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11074084997) (lf 113643749955258445950943288) (lf 8781695092272004923406) (lf 11074084997)) (node (lf 1351843) (lf 107212584484888) (lf 1351843) (lf 1351843)) (node (lf 105015642841255) (lf 12886310940) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 950352989795991572) (lf 581655) (lf 581655))) (node (node (lf 11476770955) (lf 17249018049) (lf 9445777891021384646692) (lf 11476770955)) (node (lf 57728185999369) (lf 109964250579016) (lf 57728185999369) (lf 57728185999369)) (node (lf 34638576082975) (lf 7822320294045380313118) (lf 34638576082975) (lf 34638576082975)) (node (lf 843843) (lf 1044951123972915250) (lf 843843) (lf 843843))) (node (node (lf 3288473613) (lf 3162411) (lf 1098976173398392882) (lf 3288473613)) (node (lf 34637904994319) (lf 900814493138354192) (lf 34637904994319) (lf 34637904994319)) (node (lf 6912860231) (lf 113262583971918) (lf 6912860231) (lf 6912860231)) (node (lf 128108474212521) (lf 666607515668217864) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 63225878470707) (lf 9371702677753190219800) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 9150485882748046737466) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315529777) (lf 9003056017858387312648) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 10134560903) (lf 2056315) (lf 9002812830075578630164) (lf 10134560903)) (node (lf 99517413499013) (lf 12886237212) (lf 99517413499013) (lf 99517413499013)) (node (lf 31339772715033) (lf 900819985864507420) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 116009483042852) (lf 8120901717) (lf 8120901717))) (node (node (lf 94567664820362) (lf 3178761) (lf 1062940778772791334) (lf 94567664820362)) (node (lf 1044931881915957384) (lf 954876383787122766) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115691372703) (lf 6715398561528040243240) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 116011227922492) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559497) (lf 3375413) (lf 1071961172301299768) (lf 114910844559497)) (node (lf 105015240155307) (lf 7822239221555506102288) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729259970569) (lf 7379508373079091216430) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 747672308961034248) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825410057) (lf 3178857) (lf 3825410057) (lf 3825410057)) (node (lf 8929043885775664726162) (lf 7822203197156533583896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071970524325265550) (lf 14160748600) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846332147) (lf 8560054939110678544396) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1106053) (lf 16712114405) (lf 9445588726642895208460) (lf 1106053)) (node (lf 1946329101) (lf 3408249) (lf 1946329101) (lf 1946329101)) (node (lf 33538661720085) (lf 1144019868669952024) (lf 33538661720085) (lf 33538661720085)) (node (lf 679955) (lf 950340894631034892) (lf 679955) (lf 679955))) (node (node (lf 84122371432583) (lf 16779215084) (lf 9445804903823055896596) (lf 84122371432583)) (node (lf 127005875364007) (lf 107215269986344) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576050203) (lf 7600815249972386922526) (lf 34638576050203) (lf 34638576050203)) (node (lf 1007643) (lf 1153037514224697382) (lf 1007643) (lf 1007643))) (node (node (lf 113810124972175) (lf 3277077) (lf 96761050234928) (lf 113810124972175)) (node (lf 8633913991695816810658) (lf 819734300642738192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9371806279240076607646) (lf 9371873823335123632168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16443547845) (lf 1098994320709419076) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509587) (lf 3211583) (lf 1044949469739221052) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 810731499300290584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906121) (lf 9150512897748741242926) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438094895) (lf 855758700152291336) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 872488965) (lf 17114783987) (lf 78069352562702) (lf 872488965)) (node (lf 104464276209806) (lf 878285499884830736) (lf 104464276209806) (lf 104464276209806)) (node (lf 134152566636692) (lf 783718697226534940) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771093) (lf 950350790370050062) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7379382255801213173892) (lf 1153061709118619838) (lf 1062939679261130788) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 105565331415094) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224227823600260169882) (lf 864790095105261598) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638864) (lf 116010288382000) (lf 17181638864) (lf 17181638864))) (node (node (lf 9346855575561) (lf 3178789) (lf 8781587024572645507120) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 6420223621556246741008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 97926681115941660810297348) (lf 105565331488822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 630578718649188360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283269) (lf 3359055) (lf 9445777908613570691140) (lf 117110136283269)) (node (lf 106114751766697) (lf 7822131139562495524888) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436383245) (lf 7822257256844736544822) (lf 5436383245) (lf 5436383245)) (node (lf 7449976881) (lf 8707718961494147710984) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221601413) (lf 113643749955257345633878072) (lf 9002749779680795328532) (lf 13221601413)) (node (lf 1351717) (lf 105564056256536) (lf 1351717) (lf 1351717)) (node (lf 135801968418983) (lf 136350985551900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 116008409333780) (lf 1777863) (lf 1777863))) (node (node (lf 13624270987) (lf 3187075) (lf 792724797640802342) (lf 13624270987)) (node (lf 128104447402149) (lf 113262785462350) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216672815) (lf 9371900839435329765406) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 5570527288) (lf 1892581) (lf 1892581))) (node (node (lf 5435957257) (lf 3309867) (lf 8560226096787239862322) (lf 5435957257)) (node (lf 25841409253391) (lf 6641611572038928285712) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512007) (lf 927851485944463432) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 6125057697579801018376) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159251) (lf 3391835) (lf 12282159251) (lf 12282159251)) (node (lf 92487031319405306755432466) (lf 837764098891923480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 927851487286640712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657707057) (lf 6493893502061884063756) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 11208351879) (lf 2089211) (lf 1071938082557067284) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 116559171977244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 66524279119913) (lf 954865381221548060) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901657) (lf 1044951123033391140) (lf 8120901657) (lf 8120901657))) (node (node (lf 25840603766799) (lf 3293449) (lf 8560226090190170095654) (lf 25840603766799)) (node (lf 58827831894059) (lf 1144030866671910996) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117023) (lf 9371729708147047514152) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 129756532932668) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256140) (lf 3359031) (lf 1044949469739221048) (lf 936845489248256140)) (node (lf 97318524477583) (lf 7822257235954015617040) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485877768) (lf 7600878309163263246382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 8781397851398063046664) (lf 16846250155) (lf 16846250155))) (node (node (lf 972861642219094152) (lf 3342697) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538930286643) (lf 864790094702608408) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465169) (lf 950350789967396872) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 7674638245168773726220) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 8781695091172493295628) (lf 1597573)) (node (lf 6241624093) (lf 3506553) (lf 6241624093) (lf 6241624093)) (node (lf 93089501971846011145191444) (lf 7822347312344609701912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728659) (lf 950357387305697292) (lf 1728659) (lf 1728659))) (node (node (lf 110511187370119) (lf 115457138711704186634747998) (lf 7010510435711887654948) (lf 110511187370119)) (node (lf 8486322024707362447522) (lf 105564794544174) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015911276715) (lf 810742501530304542) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 116009885728810) (lf 1728667) (lf 1728667))) (node (node (lf 113811198697611) (lf 3490073) (lf 1071953475719856176) (lf 113811198697611)) (node (lf 97318390292645) (lf 1116971880478375952) (lf 97318390292645) (lf 97318390292645)) (node (lf 17181450430) (lf 819750801236213806) (lf 17181450430) (lf 17181450430)) (node (lf 7449944167) (lf 1098994321514725456) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 3178821) (lf 1071984262045827132) (lf 46732801155093)) (node (lf 1450033) (lf 900803493189877784) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 864791196093300788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452495) (lf 1062924286098341896) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1409392645) (lf 16577781943) (lf 1071934784022183950) (lf 1409392645)) (node (lf 2080612369) (lf 810727101253836816) (lf 2080612369) (lf 2080612369)) (node (lf 65424767508531) (lf 900812289282998300) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098997070630109332) (lf 116008006647822) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 7379454317793767399556) (lf 2105473) (lf 1062939679261163556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 107215270133818) (lf 26940786647049) (lf 26940786647049)) (node (lf 1423171021246464028) (lf 9150404802561591132190) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 17181638864) (lf 1062965522348212272) (lf 17181638864) (lf 17181638864))) (node (node (lf 1140973577) (lf 3309861) (lf 8781713125362212110384) (lf 1140973577)) (node (lf 1433647) (lf 7822176171160722800656) (lf 1433647) (lf 1433647)) (node (lf 954873085387358340) (lf 1144014372453990454) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032745) (lf 9445363544462503018504) (lf 8121032745) (lf 8121032745))) (node (node (lf 7822230218758660702340) (lf 3490127) (lf 9003056057440805912656) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 6420223625954293252120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7315431437) (lf 1116998272918945846) (lf 7315431437) (lf 7315431437)) (node (lf 8657952849) (lf 8560172030501967134728) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 7231862348606289805445) (lf 136905641238745) (lf 765693304271880212) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 1116999920173121560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1107989974220161190) (lf 954858784151683100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023635) (lf 1044951121959649300) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 3252619) (lf 8560090982201348735014) (lf 1155085)) (node (lf 97318121808009) (lf 136352529645688) (lf 97318121808009) (lf 97318121808009)) (node (lf 11732696719070832541742) (lf 837764099965665320) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1876131) (lf 116011630624824) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015053) (lf 3211569) (lf 114354578489400) (lf 97316511015053)) (node (lf 61026049810447) (lf 7822203192758487072784) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486430125394151096454) (lf 1117005968829251662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 7010501413119470108680) (lf 1925227) (lf 1925227))) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816485367955) (lf 954857689203769368) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858267791) (lf 954876383585796174) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380159482652917808) (lf 7674512144379207122956) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 7305658333200028598407) (lf 17114816755) (lf 1062930883168141332) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 878304192522305566) (lf 30239724216359) (lf 30239724216359)) (node (lf 11511308765289750364200) (lf 136352327729180) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14564368537) (lf 950352991003951142) (lf 14564368537) (lf 14564368537))) (node (node (lf 43432789794823) (lf 3260685) (lf 9445804913718660546598) (lf 43432789794823)) (node (lf 10994736874783047434250) (lf 774702708455309328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 105015911243935) (lf 6863008542915004121128) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315693637) (lf 140751649374268) (lf 7315693637) (lf 7315693637))) (node (node (lf 3422724115) (lf 3522871) (lf 1099005860212703288) (lf 3422724115)) (node (lf 131403519221903) (lf 954868683783176208) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514274869385) (lf 7822257252446690033710) (lf 110514274869385) (lf 110514274869385)) (node (lf 893029) (lf 7231889363602151653384) (lf 893029) (lf 893029))) (node (node (lf 118757524668552) (lf 3408241) (lf 118757524668552) (lf 118757524668552)) (node (lf 33538661834789) (lf 864791194214252568) (lf 33538661834789) (lf 33538661834789)) (node (lf 663625) (lf 74772361183240) (lf 663625) (lf 663625)) (node (lf 66528306045013) (lf 8560090967907697573900) (lf 66528306045013) (lf 66528306045013)))))) (node (node (node (node (node (lf 90117) (lf 13724904574675183108148) (lf 1044912086343680012) (lf 90117)) (node (lf 10671579283) (lf 3178869) (lf 10671579283) (lf 10671579283)) (node (lf 64324987412501) (lf 7822257240352062128152) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 950367282642059272) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 40134926082057) (lf 17249034485) (lf 8560172037099036901396) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 954870333990141982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638710399027) (lf 1117009263874179100) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 950363986120392742) (lf 14564270233) (lf 14564270233))) (node (node (lf 81605370723245044522893318) (lf 3260687) (lf 8560145027595900534826) (lf 81605370723245044522893318)) (node (lf 129204361732267) (lf 7822104113566684741648) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551833759) (lf 900825489865244712) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 1062965523287736382) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3391803) (lf 936853181466918972) (lf 12013707411)) (node (lf 131404458746027) (lf 7822347307946563190800) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035269) (lf 1116998272382074926) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 7674638242969750470664) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 1204363) (lf 8523817079) (lf 747675607495917582) (lf 1204363)) (node (lf 2080563215) (lf 3359103) (lf 2080563215) (lf 2080563215)) (node (lf 134702322573461) (lf 94568603435036) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1044951121422778380) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187370117) (lf 141304358985967) (lf 801730897383931940) (lf 110511187370117)) (node (lf 26940786663461) (lf 1116999921649516590) (lf 26940786663461) (lf 26940786663461)) (node (lf 102816351084699) (lf 927836091842150430) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 1044951123436044330) (lf 761941) (lf 761941))) (node (node (lf 6420178585566483398790) (lf 3473693) (lf 1071953475719888944) (lf 6420178585566483398790)) (node (lf 130303739125901) (lf 6641539514444890226704) (lf 130303739125901) (lf 130303739125901)) (node (lf 1614019) (lf 954858790057574446) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153049056546455635) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237060) (lf 3408201) (lf 1153052355081388092) (lf 83418980840616371656237060)) (node (lf 1369121227842846736) (lf 774706007527112728) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15772278987) (lf 927847088434823220) (lf 15772278987) (lf 15772278987)) (node (lf 1144045712696983726) (lf 936823494652952584) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4630814725) (lf 66528306077753) (lf 1071934784022216718) (lf 4630814725)) (node (lf 319523) (lf 954852740864573456) (lf 319523) (lf 319523)) (node (lf 93696104730989123407855638) (lf 98967589650460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 1071972719321268238) (lf 729111) (lf 729111))) (node (node (lf 5033517067) (lf 141304358969537) (lf 8707800041680603316260) (lf 5033517067)) (node (lf 31339370061833) (lf 109964048269347) (lf 31339370061833) (lf 31339370061833)) (node (lf 34638576148527) (lf 954868684722700318) (lf 34638576148527) (lf 34638576148527)) (node (lf 827427) (lf 950363986925699122) (lf 827427) (lf 827427))) (node (node (lf 44533509398543) (lf 3260711) (lf 1098976173398360114) (lf 44533509398543)) (node (lf 34637904994343) (lf 819749699845537808) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302198343) (lf 1116994973712973882) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 8559928836122088685576) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3691192343) (lf 3490133) (lf 9445804950002544263272) (lf 3691192343)) (node (lf 1466419) (lf 7379454317788934766616) (lf 1466419) (lf 1466419)) (node (lf 12249124504285399777292) (lf 1116998273187381306) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7315726385) (lf 9002947931467330224136) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 2617368583) (lf 1121531563521933528) (lf 9445525680646158417940) (lf 2617368583)) (node (lf 125905692598437) (lf 11543273500) (lf 125905692598437) (lf 125905692598437)) (node (lf 31339772813353) (lf 1116991671687872540) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004269683425430) (lf 950350791846445092) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 774698310208405636) (lf 3482023) (lf 1153012772662345766) (lf 774698310208405636)) (node (lf 1044931881915957412) (lf 927851487487967304) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 106115691405471) (lf 1116987276863143976) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990891) (lf 130856044576824) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3227955) (lf 140746078781496) (lf 97316510998665)) (node (lf 91277957943850287122169870) (lf 7822230214356251344912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 6715425586424339398702) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 6494001586253917896712) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893641) (lf 3260771) (lf 1677893641) (lf 1677893641)) (node (lf 133602945163411) (lf 864786796167675928) (lf 133602945163411) (lf 133602945163411)) (node (lf 936862535504150670) (lf 1144050657679884408) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986896947) (lf 738667308461096972) (lf 7986896947) (lf 7986896947))))) (node (node (node (node (lf 548871) (lf 136905641320629) (lf 1044912086343712780) (lf 548871)) (node (lf 12550627467) (lf 3342709) (lf 12550627467) (lf 12550627467)) (node (lf 31339638464533) (lf 927847086555775000) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1044951121154342920) (lf 1728595) (lf 1728595))) (node (node (lf 79791760605869319544422404) (lf 140754267570412) (lf 8781695095570539806740) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 107213927809064) (lf 100616656707719) (lf 100616656707719)) (node (lf 33539064422427) (lf 6862945487022662680606) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 1062965521677123622) (lf 680011) (lf 680011))) (node (node (lf 87420906365063) (lf 3178773) (lf 8560090987698906873904) (lf 87420906365063)) (node (lf 102816082649227) (lf 94567663894544) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371810785588751548574) (lf 1144019869743693864) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16443613413) (lf 1044951125180874820) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 3309885) (lf 936856480001851452) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 756688302966538264) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 9150485876150976970798) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735119) (lf 8560090965708674318344) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597587) (lf 17114800375) (lf 7010555459613533536270) (lf 1597587)) (node (lf 105014031999119) (lf 3473791) (lf 105014031999119) (lf 105014031999119)) (node (lf 134152566751380) (lf 1116979577059786780) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974708232082422267924) (lf 1098994316951322636) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 110512261177481) (lf 140204578824383) (lf 9445534696641506197540) (lf 110512261177481)) (node (lf 31339370061863) (lf 105565196410932) (lf 31339370061863) (lf 31339370061863)) (node (lf 1126004372998078618) (lf 6862972508620426952734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1040479) (lf 1153037514493132842) (lf 1040479) (lf 1040479))) (node (node (lf 7600842271574581174406) (lf 3473695) (lf 9445615768031868780592) (lf 7600842271574581174406)) (node (lf 130303739076749) (lf 9150296708473952649232) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704851525) (lf 105565197271092) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 5239505895649074839560) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 3391821) (lf 8781713133058793504830) (lf 99516071190661)) (node (lf 106114751783081) (lf 6862900447727854010392) (lf 106114751783081) (lf 106114751783081)) (node (lf 7315480645) (lf 9150485879449511854132) (lf 7315480645) (lf 7315480645)) (node (lf 7449976937) (lf 1152996279987961864) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221568645) (lf 113643749955258445950812216) (lf 6567779561946705330196) (lf 13221568645)) (node (lf 1368227) (lf 878288798956634136) (lf 1368227) (lf 1368227)) (node (lf 105015642841239) (lf 109962706092060) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 950356288330924052) (lf 974871) (lf 974871))) (node (node (lf 13624254603) (lf 2105537) (lf 8781713118765142343716) (lf 13624254603)) (node (lf 89464347826477860678582280) (lf 113262583201827) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823216705583) (lf 9150485867354883948574) (lf 69823216705583) (lf 69823216705583)) (node (lf 942187) (lf 1062965522482430002) (lf 942187) (lf 942187))) (node (node (lf 5435957261) (lf 3195179) (lf 1153019369732145202) (lf 5435957261)) (node (lf 61027123601455) (lf 954857688666898448) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181895) (lf 116561118855252) (lf 5302181895) (lf 5302181895)) (node (lf 136904835670185) (lf 7674512142180183867400) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893319) (lf 3473751) (lf 10268893319) (lf 10268893319)) (node (lf 92484965266054652776169490) (lf 783720903363379224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 7822347331036307374138) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657903697) (lf 9445777875628221857800) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 11208302727) (lf 8523833459) (lf 9445534687845413175316) (lf 11208302727)) (node (lf 125906229502117) (lf 13087801372) (lf 125906229502117) (lf 125906229502117)) (node (lf 66524279136297) (lf 954863182198259740) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 116009483075620) (lf 5973385241) (lf 5973385241))) (node (node (lf 94567463469188) (lf 3211529) (lf 1071947978161750054) (lf 94567463469188)) (node (lf 1044931881915941000) (lf 1117005970372755534) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 140200686117047) (lf 6862972514117985091624) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 116011630624828) (lf 1990819) (lf 1990819))) (node (node (lf 792713258540826760) (lf 3391797) (lf 1153025966801928248) (lf 792713258540826760)) (node (lf 97318524510351) (lf 9150404794865009737744) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874249) (lf 6863008546213539004462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 7010510420318724866056) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252196339615170568) (lf 3211625) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8929061900174174208146) (lf 9150368770466037219352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1712209) (lf 950336496316022792) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 792710503989641228) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138821) (lf 16712114389) (lf 8560172032700990390284) (lf 1138821)) (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (node (lf 64325524299813) (lf 7822320290746845429784) (lf 64325524299813) (lf 64325524299813)) (node (lf 1745107) (lf 950350790235832332) (lf 1745107) (lf 1745107))) (node (node (lf 92918464454791) (lf 17181868268) (lf 6494001601647080685604) (lf 92918464454791)) (node (lf 127005338427527) (lf 12886311075) (lf 127005338427527) (lf 127005338427527)) (node (lf 67624193450027) (lf 9150341752166807830558) (lf 67624193450027) (lf 67624193450027)) (node (lf 104576584825608356753915930) (lf 950356289807319082) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113811198713999) (lf 3375385) (lf 936845484885475376) (lf 113811198713999)) (node (lf 8633859947400709554314) (lf 837748699420655632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197744817) (lf 9150539916047970631720) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1044951125986181200) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801122323) (lf 3277119) (lf 1062963868517138492) (lf 46732801122323)) (node (lf 8781442908838841073806) (lf 819738698689249304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769540) (lf 9371873826633658515502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110621361574202983892762670) (lf 882780298319167496) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 855761998687174670) (lf 1409359877)) (node (lf 104464276177038) (lf 107212047613968) (lf 104464276177038) (lf 104464276177038)) (node (lf 1499191) (lf 819747494782369820) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 950352989393338382) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454313395251101828) (lf 1153061709118554302) (lf 1071946878650089508) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 107215270101046) (lf 57728185999399) (lf 57728185999399)) (node (lf 33539064504349) (lf 9150395795362336374814) (lf 33539064504349) (lf 33539064504349)) (node (lf 1769680) (lf 950363986791481392) (lf 1769680) (lf 1769680))) (node (node (lf 1140973581) (lf 3195173) (lf 8707908134668730171440) (lf 1140973581)) (node (lf 1062946280693907596) (lf 864783497095872528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 125908377215173) (lf 927841590339813430) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 7010393326728413020168) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 3408207) (lf 9445804930211334963268) (lf 810731505810817156)) (node (lf 97318390276241) (lf 9150296712871999160344) (lf 97318390276241) (lf 97318390276241)) (node (lf 7315529741) (lf 900825490804768822) (lf 7315529741) (lf 7315529741)) (node (lf 8657952873) (lf 8781505937789120135176) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 11074183301) (lf 136905775554793) (lf 9445471637450629873684) (lf 11074183301)) (node (lf 55528894308389) (lf 107215269855256) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015642742935) (lf 139649520484380) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 950363984912433172) (lf 2023641) (lf 2023641))) (node (node (lf 11476885643) (lf 3195139) (lf 792724797909237798) (lf 11476885643)) (node (lf 97318121824393) (lf 116561118781524) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216672799) (lf 783720904437121064) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 14160461880) (lf 1925349) (lf 1925349))) (node (node (lf 5436219409) (lf 3326251) (lf 8707908135768241799218) (lf 5436219409)) (node (lf 61026049810471) (lf 6715398548333900709904) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503843527) (lf 954873083708735560) (lf 15503843527) (lf 15503843527)) (node (lf 9150634525732254580904) (lf 6493992579054663139336) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546503) (lf 3440987) (lf 10671546503) (lf 10671546503)) (node (lf 102816619602099) (lf 105564660236312) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 954873085050912840) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380159482921549904) (lf 639588116658765836) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 13355835527) (lf 2056435) (lf 1098959680723943444) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 116561319460892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 66524279119897) (lf 109964048269340) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777877) (lf 1062965521542905892) (lf 1777877) (lf 1777877))) (node (node (lf 43432789811215) (lf 3178765) (lf 8707800042780114944038) (lf 43432789811215)) (node (lf 58827831861259) (lf 1144050657881211000) (lf 58827831861259) (lf 58827831861259)) (node (lf 105015911309487) (lf 864790095776350248) (lf 105015911309487) (lf 105015911309487)) (node (lf 7852597349) (lf 130849266360380) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248256136) (lf 3408183) (lf 1062963868517138488) (lf 936845489248256136)) (node (lf 131403519221927) (lf 9371783738148436525072) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485861384) (lf 9150404811357684154414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 6494019600652427411464) (lf 15772246187) (lf 15772246187))) (node (node (lf 118757524684948) (lf 3162479) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 950352988990685192) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8560081960708442816524) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138823) (lf 16443547829) (lf 9003056020057410568204) (lf 1138823)) (node (lf 33537050976269) (lf 3539321) (lf 33537050976269) (lf 33537050976269)) (node (lf 93091568025198314593337364) (lf 9150539907251877609496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 116007872430092) (lf 1744981) (lf 1744981))) (node (node (lf 110512261111943) (lf 115457138711704186634616894) (lf 8560036937906308562980) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 105564793757742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911276699) (lf 819749700785061918) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 950363986388828202) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911367) (lf 3522841) (lf 1153018270220484656) (lf 96217938911367)) (node (lf 97318390292621) (lf 1143993478645252112) (lf 97318390292621) (lf 97318390292621)) (node (lf 140750441922736) (lf 837765199745728558) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047274535) (lf 1062977069569114216) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190509573) (lf 3195205) (lf 1153049056546455612) (lf 46731190509573)) (node (lf 26941189333009) (lf 954846689523630104) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443769480) (lf 864793395116589108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773452463) (lf 1071931485487300616) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483134469) (lf 9372063017957968363702) (lf 1098956382189060110) (lf 2483134469)) (node (lf 2080579601) (lf 105562780229648) (lf 2080579601) (lf 2080579601)) (node (lf 34638441930791) (lf 954855485616750620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098995421161226388) (lf 116008006680590) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1138699) (lf 8658083961) (lf 1098968476816998436) (lf 1138699)) (node (lf 57727649128485) (lf 927848738104918074) (lf 57727649128485) (lf 57727649128485)) (node (lf 173726931304476) (lf 864793393640194078) (lf 173726931304476) (lf 173726931304476)) (node (lf 843877) (lf 1071972721602969648) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3326245) (lf 9445804919216218685488) (lf 26939175854089)) (node (lf 26941189349415) (lf 9150341744470226436112) (lf 26941189349415) (lf 26941189349415)) (node (lf 1026930679425286276) (lf 105565599924282) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047028777) (lf 6493893499862860808200) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087049461892) (lf 3375445) (lf 9445777915210640457808) (lf 954862087049461892)) (node (lf 797232803100295312) (lf 6641584554839210524696) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12249124504285802479684) (lf 1144019870683217974) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8657952817) (lf 8781532959386884407304) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 1105927) (lf 141303956185305) (lf 9002776801278559600660) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 1144021517937393688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1107989974220161174) (lf 1116988373152940060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728663) (lf 1062965520469164052) (lf 1728663) (lf 1728663))) (node (node (lf 1946296333) (lf 3285391) (lf 91263492096038) (lf 1946296333)) (node (lf 128104984289445) (lf 139650862661667) (lf 128104984289445) (lf 128104984289445)) (node (lf 11732696719070832541726) (lf 105564660367400) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1925351) (lf 116012436029496) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3244337) (lf 127550328635448) (lf 114908697059469)) (node (lf 34637770711055) (lf 9150368766067990708240) (lf 34637770711055) (lf 34637770711055)) (node (lf 1646665) (lf 1144027566593523790) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 7674584199774221926408) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 133603213615283) (lf 1116987275789402136) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967695) (lf 1117005970171428942) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380158383141290032) (lf 8559955859918876213260) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 1122313) (lf 17114816747) (lf 1071938082557100052) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 105564056305694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11511308765289750364184) (lf 139650862661660) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777865) (lf 950356289538883622) (lf 1777865) (lf 1777865))) (node (node (lf 43433863667727) (lf 3293453) (lf 792726996932493354) (lf 43433863667727)) (node (lf 10994736881380117200906) (lf 6420151563962208682000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 140200551866543) (lf 864791195287994408) (lf 140200551866543) (lf 140200551866543)) (node (lf 7315693605) (lf 950367286265937982) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422740499) (lf 3178809) (lf 1153049056546455608) (lf 3422740499)) (node (lf 105015105904807) (lf 1116998270368808976) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107132035271) (lf 9150422825756193669166) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 7674611221371986198536) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 7822239225953552613400) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436416017) (lf 116007603994632) (lf 5436416017) (lf 5436416017)) (node (lf 66528306044981) (lf 76969840934924) (lf 66528306044981) (lf 66528306044981)))))) (node (node (node (node (node (lf 155653) (lf 13724918087123332661300) (lf 1062926485121597452) (lf 155653)) (node (lf 10671579275) (lf 3195253) (lf 10671579275) (lf 10671579275)) (node (lf 33538930286629) (lf 9150422813661565763608) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448465) (lf 936823494854443016) (lf 14027448465) (lf 14027448465))) (node (node (lf 79790579942186610048679940) (lf 17249034477) (lf 9002893894868871446548) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 1116999920575774750) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638710399019) (lf 1144030862041055260) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 950367284655325222) (lf 16711884953) (lf 16711884953))) (node (node (lf 87420906365067) (lf 3293455) (lf 8560226092389193351210) (lf 87420906365067)) (node (lf 102815948431499) (lf 9150269686876188377104) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551768223) (lf 927847087629516840) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443580645) (lf 1071972722542493758) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403111059) (lf 3178813) (lf 1044939574134423612) (lf 10403111059)) (node (lf 131403384971407) (lf 9150539902853831098384) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 1144019870146347054) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960495) (lf 8560081958509419560968) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1335435) (lf 8121147447) (lf 9445480641351349747726) (lf 1335435)) (node (lf 4228112399) (lf 3383707) (lf 4228112399) (lf 4228112399)) (node (lf 134702322458773) (lf 810734797835190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1062965519932293132) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110512261111941) (lf 141304358953199) (lf 801730897652367396) (lf 110512261111941)) (node (lf 31338833174565) (lf 1144021519413788718) (lf 31338833174565) (lf 31338833174565)) (node (lf 138001260109995) (lf 954857689606422558) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 1062965521945559082) (lf 6241820701) (lf 6241820701))) (node (node (lf 7600770206283894702214) (lf 3522845) (lf 8560145030894435418160) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 6715326490739862650896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630403) (lf 1116988376643207214) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1153049056546455647) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 3424585) (lf 1153055653616320572) (lf 99516071190675)) (node (lf 97318524526761) (lf 6420178589958019465240) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893197963) (lf 954868686199095348) (lf 13893197963) (lf 13893197963)) (node (lf 1076488969238724782) (lf 1044909887320457224) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 9463472261) (lf 70926621024313) (lf 8781505941087655018510) (lf 9463472261)) (node (lf 352291) (lf 954870333050617872) (lf 352291) (lf 352291)) (node (lf 93696104703966975552176150) (lf 100067101294620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680007) (lf 950349691261059092) (lf 680007) (lf 680007))) (node (node (lf 9597722763) (lf 17249067201) (lf 8781587017975575740452) (lf 9597722763)) (node (lf 57728186064937) (lf 109964049014856) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576148511) (lf 1116998271308333086) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 950367285460631602) (lf 876647) (lf 876647))) (node (node (lf 1140957193) (lf 3309863) (lf 1153019369732112434) (lf 1140957193)) (node (lf 26941189316623) (lf 837764098355052560) (lf 26941189316623) (lf 26941189316623)) (node (lf 6912811079) (lf 1144016571477246010) (lf 6912811079) (lf 6912811079)) (node (lf 128108608430249) (lf 6124985639985762959368) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 3539285) (lf 3691241495) (lf 3691241495)) (node (lf 32439284441139) (lf 7822176175558769311768) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124504285802430476) (lf 1144019870951653434) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8657936465) (lf 9445669789237164769288) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 4764852231) (lf 1153058410315186392) (lf 801722101290909716) (lf 4764852231)) (node (lf 99517145063557) (lf 107214061027356) (lf 99517145063557) (lf 99517145063557)) (node (lf 31339772813337) (lf 1144013269854748700) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 950352990869733412) (lf 1777753) (lf 1777753))) (node (node (lf 79174300680324) (lf 3514795) (lf 882796790993616934) (lf 79174300680324)) (node (lf 8560081976655523119240) (lf 1117002671837872200) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200686117051) (lf 1144008874627416104) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925315) (lf 134154579509304) (lf 1925315) (lf 1925315))) (node (node (lf 114908697043081) (lf 3277107) (lf 1044939574134423608) (lf 114908697043081)) (node (lf 91277957943850287122137102) (lf 9150395787665754980368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 6862999539014284247086) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 6567788562548890320904) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410069) (lf 3309923) (lf 3825410069) (lf 3825410069)) (node (lf 6863008549520194945170) (lf 7379481339386699038744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071971074416656526) (lf 9371900865823608832078) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8255332403) (lf 747674507715854348) (lf 8255332403) (lf 8255332403))))) (node (node (node (node (lf 155659) (lf 16443662549) (lf 1062926485121630220) (lf 155659)) (node (lf 837756402512576650) (lf 3252619) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64325255864357) (lf 954868684320047128) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 1062965519663857672) (lf 696403) (lf 696403))) (node (node (lf 79791760605869320014209030) (lf 17181917428) (lf 9445777882225291624468) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 878297596123529256) (lf 127005875314855) (lf 127005875314855)) (node (lf 67624059232299) (lf 864783498035396638) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007699) (lf 1071972720931880998) (lf 1007699) (lf 1007699))) (node (node (lf 96216999387271) (lf 3195157) (lf 8707664940288851722288) (lf 96216999387271)) (node (lf 129205167055019) (lf 783705503086903312) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751483038) (lf 9150485872852442087464) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676933) (lf 1062965523690389572) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3326269) (lf 1044942872669356092) (lf 1220629)) (node (lf 131404458745999) (lf 94568200765464) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668971721) (lf 9371846805035894243374) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735087) (lf 9445534681248343408648) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 7158066364012550996100) (lf 16712130791) (lf 8560081961807954444302) (lf 7158066364012550996100)) (node (lf 87421510402190) (lf 3506559) (lf 87421510402190) (lf 87421510402190)) (node (lf 1098977826827436180) (lf 1144001175226662940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 950340894765252622) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 110512261243017) (lf 140204310388927) (lf 90163980468260) (lf 110512261243017)) (node (lf 26940786663433) (lf 107215270084660) (lf 26940786663433) (lf 26940786663433)) (node (lf 1126004372998013082) (lf 864786796570329118) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778271) (lf 950357389721616432) (lf 778271) (lf 778271))) (node (node (lf 7600842271574514024582) (lf 3490079) (lf 8560226095687728234544) (lf 7600842271574514024582)) (node (lf 792728653582860428) (lf 9371657637358869921808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6778593349) (lf 954862088592457780) (lf 6778593349) (lf 6778593349)) (node (lf 16577781927) (lf 6493884492663606050824) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3440973) (lf 9445804926912800079934) (lf 117108257235077)) (node (lf 97318524493969) (lf 864778000074522648) (lf 97318524493969) (lf 97318524493969)) (node (lf 7315480589) (lf 864793395250806838) (lf 7315480589) (lf 7315480589)) (node (lf 8657952877) (lf 7674701293364533772296) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 10000375941) (lf 113643491687329514818043960) (lf 738671706507608084) (lf 10000375941)) (node (lf 1400995) (lf 878294296514854936) (lf 1400995) (lf 1400995)) (node (lf 135802505322675) (lf 113261241024540) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 950357387842568212) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10403045515) (lf 17249018049) (lf 9003074047650059616292) (lf 10403045515)) (node (lf 97318121824421) (lf 113262583898190) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216705567) (lf 7822347315643144585246) (lf 69823216705567) (lf 69823216705567)) (node (lf 942147) (lf 1071972721737187378) (lf 942147) (lf 942147))) (node (node (lf 44533509398541) (lf 3244331) (lf 8560145031993947045938) (lf 44533509398541)) (node (lf 61026184060943) (lf 1116987275252531216) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893181639) (lf 136352328155256) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129425608) (lf 8559955857719852957704) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282175639) (lf 3490135) (lf 12282175639) (lf 12282175639)) (node (lf 92487031319406406334308386) (lf 810742501127651352) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 9150539925943575281722) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657903665) (lf 9445804897225986129928) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 13355786375) (lf 8523833451) (lf 81367887446036) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 109964249595932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66524279136281) (lf 1116992771199516700) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 950363985986175012) (lf 8120901705) (lf 8120901705))) (node (node (lf 94567664820356) (lf 3227913) (lf 1098969576328626214) (lf 94567664820356)) (node (lf 1400875) (lf 1144027568137027662) (lf 1400875) (lf 1400875)) (node (lf 106115691307167) (lf 864786797241417768) (lf 106115691307167) (lf 106115691307167)) (node (lf 8929278100447367282850) (lf 116012436029500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936828446616682632) (lf 3506485) (lf 936856480001851448) (lf 936828446616682632)) (node (lf 131403519221931) (lf 9371765723749927010320) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 864791195690647598) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 7674593206973476683784) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 3260777) (lf 84122774184073) (lf 84122774184073)) (node (lf 8929061901273685835922) (lf 9371729699350954491928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 950337595827666952) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 792710504258076684) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204357) (lf 16712114357) (lf 8560226075896518934540) (lf 1204357)) (node (lf 4093878285) (lf 3449251) (lf 4093878285) (lf 4093878285)) (node (lf 64325524299797) (lf 9150485864056349065240) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728707) (lf 950352989259120652) (lf 1728707) (lf 1728707))) (node (node (lf 110510650499207) (lf 2089087) (lf 747687701855387684) (lf 110510650499207)) (node (lf 127005875298439) (lf 13087801516) (lf 127005875298439) (lf 127005875298439)) (node (lf 94905178124558541550665754) (lf 9371702681051725103134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 950357389318963242) (lf 1728715) (lf 1728715))) (node (node (lf 96217938911371) (lf 3408153) (lf 1044931877552980016) (lf 96217938911371)) (node (lf 8633913990596238000266) (lf 105562780172304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953567408) (lf 9372062974519473537064) (lf 12953567408) (lf 12953567408)) (node (lf 15369543845) (lf 1062965524495695952) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 3350935) (lf 1071971067906097212) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 837753097467166744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7969930299079227113608) (lf 9150539919346505515054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 936823494652919816) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483101701) (lf 17114783975) (lf 936826793187803150) (lf 2483101701)) (node (lf 855771350710796430) (lf 878288798419763216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638441930803) (lf 837761893560287260) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098997070630109380) (lf 950356287928270862) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 7379454317793297612932) (lf 1153061708850118846) (lf 1098968476816965668) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 927848737836482614) (lf 57727112241161) (lf 57727112241161)) (node (lf 1423171021246464028) (lf 864791194616905758) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 2097368) (lf 950367285326413872) (lf 2097368) (lf 2097368))) (node (node (lf 26939175854093) (lf 3227941) (lf 8781695110963702595632) (lf 26939175854093)) (node (lf 1062944631225090188) (lf 7379454313390888255504) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117111478853765) (lf 954863188104085558) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 7674476113383164837896) (lf 8121032807) (lf 8121032807))) (node (node (lf 954846693886673028) (lf 3440975) (lf 8707908152260916215888) (lf 954846693886673028)) (node (lf 106114751766673) (lf 9371657641756916432920) (lf 106114751766673) (lf 106114751766673)) (node (lf 7315628101) (lf 927847088569040950) (lf 7315628101) (lf 7315628101)) (node (lf 7449944145) (lf 9445588724443871952904) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 13221666949) (lf 141303956300009) (lf 747678906030800916) (lf 13221666949)) (node (lf 10773132748219717271556) (lf 900827138058944536) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 135802505322663) (lf 837765192095219740) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 950367283447365652) (lf 1777815) (lf 1777815))) (node (node (lf 13624500363) (lf 3219847) (lf 7674638259462424887334) (lf 13624500363)) (node (lf 128104984289447) (lf 116561320345684) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216607263) (lf 810742502201393192) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 6375833656) (lf 1990885) (lf 1990885))) (node (node (lf 82209907429028706310520840) (lf 3457327) (lf 8781695112063214223410) (lf 82209907429028706310520840)) (node (lf 34637770743823) (lf 6862972500923845558288) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893165191) (lf 1117002670294368328) (lf 13893165191) (lf 13893165191)) (node (lf 1117020816129196200) (lf 738665109437841416) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12282224791) (lf 3473755) (lf 12282224791) (lf 12282224791)) (node (lf 100617462112403) (lf 900814493675225112) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858300559) (lf 1117002671636545608) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577299093589848621104) (lf 639588116927201292) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 11208417415) (lf 2056427) (lf 1153002877057695764) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 136352529055772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66524279021593) (lf 113262583201820) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 1071972720797663268) (lf 14564368585) (lf 14564368585))) (node (node (lf 43433863553039) (lf 3195149) (lf 8781587019075087368230) (lf 43433863553039)) (node (lf 10994520702000933650442) (lf 684626310076760080) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 105015911309471) (lf 7379508369780556333096) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258149) (lf 130856044576828) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248239752) (lf 3424567) (lf 1062977062656868408) (lf 936845489248239752)) (node (lf 105015240155279) (lf 900825488254631952) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 864793394713935918) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 765686707202113544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 972861642219094152) (lf 3285391) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638579221) (lf 9150395792063801491480) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 950356287525617672) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306159701) (lf 8781442889593360089100) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1204359) (lf 16443416757) (lf 9445777877827245113356) (lf 1204359)) (node (lf 51131384569869) (lf 3187075) (lf 51131384569869) (lf 51131384569869)) (node (lf 93091568025198314593222676) (lf 9371900836136794882072) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 116007872462860) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 84122371432581) (lf 115457138711704186097745982) (lf 792723698129174564) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 107215270035502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 138001528610995) (lf 837764099294576670) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 950367284923760682) (lf 1663131) (lf 1663131))) (node (node (lf 113810124955783) (lf 3375389) (lf 936845484885508144) (lf 113810124955783)) (node (lf 130304007577771) (lf 6198817656675055681552) (lf 130304007577771) (lf 130304007577771)) (node (lf 140750441922736) (lf 105564794617902) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927719) (lf 1071984262045827155) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 3227973) (lf 1071986461069115452) (lf 46732801187861)) (node (lf 3288719401) (lf 1116976278524887064) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 9150422829054728552500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407143362735) (lf 1098953083654176776) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 4630618117) (lf 2039929) (lf 1152999578522812430) (lf 4630618117)) (node (lf 1946361873) (lf 105564056190992) (lf 1946361873) (lf 1946361873)) (node (lf 31339772698647) (lf 1116985074618007580) (lf 31339772698647) (lf 31339772698647)) (node (lf 778329) (lf 950363984509779982) (lf 778329) (lf 778329))) (node (node (lf 1006739467) (lf 2105599) (lf 1153011673150750756) (lf 1006739467)) (node (lf 31338833158153) (lf 954870335869190202) (lf 31338833158153) (lf 31338833158153)) (node (lf 1423171021246464028) (lf 7822257243650597011486) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 876645) (lf 1098994319367241776) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3162407) (lf 97860561862706) (lf 44531361898505)) (node (lf 34637904994347) (lf 9371702673355143708688) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670170696942895236) (lf 900822191598796858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 639585917635510280) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 954862087250813060) (lf 3391829) (lf 8781713142954398154832) (lf 954862087250813060)) (node (lf 864788446912544912) (lf 6715371531134182948888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249052440094292082700) (lf 900825491073204282) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449747505) (lf 8560226073697495678984) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1006706695) (lf 9445854497302812360920) (lf 8560081965106489327636) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 107212987154460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1107986125593821334) (lf 1144009971319816220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 1071972719723921428) (lf 2023623) (lf 2023623))) (node (node (lf 9887580933094851559428) (lf 3293443) (lf 1044926379994841126) (lf 9887580933094851559428)) (node (lf 128104447385737) (lf 139650862964862) (lf 128104447385737) (lf 128104447385737)) (node (lf 11732696719070564040734) (lf 900814494748966952) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1990887) (lf 127550328823864) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3309873) (lf 129749620326456) (lf 97316511015049)) (node (lf 61027123585063) (lf 9371729694952907980816) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259987013) (lf 1117009267364134996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 8560027915313891016712) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910025) (lf 3162467) (lf 1677910025) (lf 1677910025)) (node (lf 133602810945683) (lf 1144008873553674264) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 1144027567935701070) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 8781316788803793485836) (lf 1990771) (lf 1990771)))) (node (node (node (lf 22541666230281) (lf 17114816699) (lf 1098959680723976212) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 107215269904414) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94300641405253634983526424) (lf 954873077803057180) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2040025) (lf 950357389050527782) (lf 2040025) (lf 2040025))) (node (node (lf 81604190059559036492267526) (lf 3326221) (lf 1071950177184972842) (lf 81604190059559036492267526)) (node (lf 90068884532267569981440010) (lf 6641512492847125954576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551866527) (lf 864793394311282728) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852564549) (lf 950373883335802942) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422773267) (lf 3211577) (lf 1071986461069115448) (lf 3422773267)) (node (lf 96218744414351) (lf 1144019868133081104) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 900825490267897902) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 792708304966385672) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080612379) (lf 3457393) (lf 2080612379) (lf 2080612379)) (node (lf 64325524299827) (lf 9150404799263056248856) (lf 64325524299827) (lf 64325524299827)) (node (lf 663569) (lf 74773166489608) (lf 663569) (lf 663569)) (node (lf 66528305913909) (lf 855760899175546892) (lf 66528305913909) (lf 66528305913909)))))) (node (node (node (node (node (lf 90119) (lf 16712114419) (lf 1071933684510556172) (lf 90119)) (node (lf 12550660251) (lf 3228021) (lf 12550660251) (lf 12550660251)) (node (lf 33538930286613) (lf 9371783742546483036184) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027399313) (lf 950373879711924232) (lf 14027399313) (lf 14027399313))) (node (node (lf 79791760533807327459983364) (lf 16846332141) (lf 8560226080294565445652) (lf 79791760533807327459983364)) (node (lf 96218610196615) (lf 1144021518340046878) (lf 96218610196615) (lf 96218610196615)) (node (lf 67624193466427) (lf 774711505487986718) (lf 67624193466427) (lf 67624193466427)) (node (lf 778333) (lf 950373881725190182) (lf 778333) (lf 778333))) (node (node (lf 96216999387275) (lf 3440913) (lf 8781695107665167712298) (lf 96216999387275)) (node (lf 129205167038635) (lf 9371630615761105649680) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 954868685393788968) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638241477) (lf 1098994320306765886) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3244349) (lf 1062953972912341052) (lf 12013723795)) (node (lf 105015105872015) (lf 9371900831738748370960) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 7600959373956556062766) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 801715504221143048) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1597579) (lf 8523800631) (lf 765690006005432334) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 3408255) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99517749035156) (lf 105563719712796) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762089264516544363790356) (lf 1071933684510777356) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 92919001391241) (lf 141304358953151) (lf 8781451909986754379812) (lf 92919001391241)) (node (lf 22542605918217) (lf 105565196288035) (lf 22542605918217) (lf 22542605918217)) (node (lf 855786745484361882) (lf 1116987276192055326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761885) (lf 1071972721200316458) (lf 761885) (lf 761885))) (node (node (lf 7600842263877932630150) (lf 3359007) (lf 8707718983484380266544) (lf 7600842263877932630150)) (node (lf 130304007577765) (lf 864777999537651728) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663171) (lf 1144009974407479342) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1071986467847127148) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 3457353) (lf 8707908142365311565886) (lf 117108257235091)) (node (lf 106114751783085) (lf 6641539518842936737816) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 1116998272784728116) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696787118) (lf 1062924286098374664) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 10000343173) (lf 113643749955258445950943320) (lf 9445588727742406836238) (lf 10000343173)) (node (lf 417827) (lf 1116999919636250640) (lf 417827) (lf 417827)) (node (lf 93696104730989123407757334) (lf 102266124582940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 950350790772703252) (lf 974919) (lf 974919))) (node (node (lf 10403029131) (lf 2105593) (lf 8781695104366632828964) (lf 10403029131)) (node (lf 57727649128457) (lf 109964048269379) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705591) (lf 1144019869072605214) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 950373882530496562) (lf 942183) (lf 942183))) (node (node (lf 26939175837705) (lf 3457321) (lf 1062947375842558002) (lf 26939175837705)) (node (lf 61026184060967) (lf 105564660170768) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528711) (lf 109964049088584) (lf 4899528711) (lf 4899528711)) (node (lf 136904835899593) (lf 666607515399782408) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (node (lf 63225610018867) (lf 9150341748868272947224) (lf 63225610018867) (lf 63225610018867)) (node (lf 1695823) (lf 7822320309438543102010) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 8781695088973470040072) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 9597689991) (lf 1153058410180968664) (lf 801722101559345172) (lf 9597689991)) (node (lf 125906229469349) (lf 107214866432028) (lf 125906229469349) (lf 125906229469349)) (node (lf 66524279136309) (lf 105565330522140) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 950357388916310052) (lf 5973385289) (lf 5973385289))) (node (node (lf 774698310208405636) (lf 3547567) (lf 1044926379994873894) (lf 774698310208405636)) (node (lf 1044928033423917192) (lf 1144024269602144328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691372719) (lf 6641611585233067819048) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925283) (lf 140751649374264) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559501) (lf 3309875) (lf 1062953972912341048) (lf 114910844559501)) (node (lf 97318524510375) (lf 864791193677381648) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 864790096179003438) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 747672308692598792) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 3342691) (lf 31337759285257) (lf 31337759285257)) (node (lf 8929061901273753084066) (lf 7600842268271616311320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071971074416623758) (lf 116010288668720) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 8560036924712169029644) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443662517) (lf 8560145011103226118156) (lf 77978150488493595035746308)) (node (lf 33537051025429) (lf 3375481) (lf 33537051025429) (lf 33537051025429)) (node (lf 64325255864341) (lf 1116998270905679896) (lf 64325255864341) (lf 64325255864341)) (node (lf 942163) (lf 1071972718918615048) (lf 942163) (lf 942163))) (node (node (lf 79791760605869320014209028) (lf 17181917420) (lf 8781713109969049321492) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 105564391890984) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576115755) (lf 7379454321087469649950) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 1098994318696153126) (lf 1007691) (lf 1007691))) (node (node (lf 96217938927759) (lf 3227925) (lf 8781451916583824146480) (lf 96217938927759)) (node (lf 6862972516324592599178) (lf 810727101253779472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9371810785588483047582) (lf 9150512894450206359592) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676901) (lf 1071972722945146948) (lf 15906676901) (lf 15906676901))) (node (node (lf 46730922074131) (lf 3162431) (lf 1062957271447273532) (lf 46730922074131)) (node (lf 7010555477762724118670) (lf 783709901133414424) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 7822347324439237607470) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 74770817679368) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 8781442890692871716878) (lf 1089541)) (node (lf 104464276209814) (lf 3539327) (lf 104464276209814) (lf 104464276209814)) (node (lf 1098977826827436180) (lf 94569274605596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 950349690858405902) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 6198790635083801870468) (lf 1153061709118619886) (lf 1044925280483213348) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 927848737702264884) (lf 57727649128487) (lf 57727649128487)) (node (lf 1126002723126591642) (lf 7600842271570151194654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17248755921) (lf 116010288349232) (lf 17248755921) (lf 17248755921))) (node (node (lf 1187857) (lf 3277089) (lf 8707800048277673082928) (lf 1187857)) (node (lf 1062946280693907620) (lf 774711504548462608) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4899512325) (lf 837769597792239670) (lf 4899512325) (lf 4899512325)) (node (lf 15503777959) (lf 630578718380752904) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3457357) (lf 8560226106682844512324) (lf 117110136316053)) (node (lf 106114751783057) (lf 7379409281792660979736) (lf 106114751783057) (lf 106114751783057)) (node (lf 7315529797) (lf 7379535399074901999670) (lf 7315529797) (lf 7315529797)) (node (lf 7449976913) (lf 8560145008904202862600) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11074117765) (lf 113643749955258445145505848) (lf 738671706776043540) (lf 11074117765)) (node (lf 1466531) (lf 878297595049787416) (lf 1466531) (lf 1466531)) (node (lf 100617327796375) (lf 116559775957020) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 116008409301012) (lf 1777875) (lf 1777875))) (node (node (lf 11476787339) (lf 3162371) (lf 765703200144965670) (lf 11476787339)) (node (lf 92919941079177) (lf 113262583201859) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638307647519) (lf 9150539910550412492830) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 1153037515030003762) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473609) (lf 3260715) (lf 8781505960878864318514) (lf 3288473609)) (node (lf 34637770743847) (lf 1144008873016803344) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503794375) (lf 139650863038590) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425576) (lf 9445399573259522048008) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3359067) (lf 10671546515) (lf 10671546515)) (node (lf 92487031301390908245950482) (lf 819749700382408728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 9371900854828492554298) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047094321) (lf 9445831918823750402056) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 10134610055) (lf 8523833403) (lf 1044916484390191124) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 113262784528412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 31339638497305) (lf 105565598990364) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 950373881590972452) (lf 5973286937) (lf 5973286937))) (node (node (lf 1171471) (lf 3260681) (lf 8560145025396877279270) (lf 1171471)) (node (lf 32438747488267) (lf 1117009268907638868) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200686117039) (lf 7379481348182792060968) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 127557509644348) (lf 1876069) (lf 1876069))) (node (node (lf 7674638247921714299016) (lf 3522869) (lf 1062957271447273528) (lf 7674638247921714299016)) (node (lf 105015240155303) (lf 864793392700669968) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135164195684672269221896) (lf 7379517380278345973806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122707067016) (lf 3309929) (lf 84122707067016) (lf 84122707067016)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 663631) (lf 950340894362599432) (lf 663631) (lf 663631)) (node (lf 16846315699) (lf 7010555458514021908492) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1335429) (lf 136905641205941) (lf 8707908114877520871436) (lf 1335429)) (node (lf 6241361933) (lf 3473785) (lf 6241361933) (lf 6241361933)) (node (lf 64324987297813) (lf 9371846792941266337816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 950356287794053132) (lf 1990867) (lf 1990867))) (node (node (lf 92919001325703) (lf 70927023726655) (lf 747687702123823140) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 878300895061114926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 94905178124558541550600218) (lf 783720903766032414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 116009885696042) (lf 2056403) (lf 2056403))) (node (node (lf 113810124955787) (lf 3424537) (lf 1062946276330897456) (lf 113810124955787)) (node (lf 8633913991695749628042) (lf 954842291477118992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140750441922736) (lf 810743601981456430) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 1071972723750453328) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3547567) (lf 1062977062656868412) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 105563317043224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9371900848231422787630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 1044909887320424456) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630585349) (lf 17114783927) (lf 1044913185855307790) (lf 4630585349)) (node (lf 2080612377) (lf 878297594512916496) (lf 2080612377) (lf 2080612377)) (node (lf 31339772796967) (lf 105564390883356) (lf 31339772796967) (lf 31339772796967)) (node (lf 972894631594852500) (lf 950357387439915022) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 7379454317793767399558) (lf 1148555360443678910) (lf 1044925280483246116) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 105565599850554) (lf 31339370061861) (lf 31339370061861)) (node (lf 173726931304500) (lf 7822239229252087496734) (lf 173726931304500) (lf 173726931304500)) (node (lf 2097360) (lf 950373882396278832) (lf 2097360) (lf 2097360))) (node (node (lf 44531361898509) (lf 3260709) (lf 9445777897618454413360) (lf 44531361898509)) (node (lf 1062946280693858444) (lf 7600815242275805528080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1026937276696404162) (lf 1116992774689718326) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121032777) (lf 8559919828922833928200) (lf 8121032777) (lf 8121032777))) (node (node (lf 954862087250813074) (lf 3457359) (lf 8781695128555888640080) (lf 954862087250813074)) (node (lf 106114751733905) (lf 774711505085333528) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241689613) (lf 954868686333313078) (lf 6241689613) (lf 6241689613)) (node (lf 7449944113) (lf 7674728314962298044424) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221798021) (lf 141303956283625) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 10773348927599102173218) (lf 927848735823216664) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 855784546461073558) (lf 105564793585692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728711) (lf 950373880517230612) (lf 1728711) (lf 1728711))) (node (node (lf 7453250302387237781643) (lf 3227907) (lf 8560081975002093977638) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 136352328081528) (lf 128104447402121) (lf 128104447402121)) (node (lf 11732412989545260630046) (lf 819749701456150568) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876163) (lf 116011227922488) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3178801) (lf 8781713126461723738162) (lf 79724190736521)) (node (lf 61027123585067) (lf 864786795630805008) (lf 61027123585067) (lf 61027123585067)) (node (lf 15503777927) (lf 1144024268058640456) (lf 15503777927) (lf 15503777927)) (node (lf 1117020815994978472) (lf 738665109706276872) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12282159239) (lf 3490139) (lf 12282159239) (lf 12282159239)) (node (lf 133602945179827) (lf 927836091439497240) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967751) (lf 1144024269400817736) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380159482921353264) (lf 8559928838321111941132) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 13356032135) (lf 2056379) (lf 1044916484390223892) (lf 13356032135)) (node (lf 1368103) (lf 139651063988252) (lf 1368103) (lf 1368103)) (node (lf 11511025036863824265240) (lf 116561118134300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711885013) (lf 1153037514090479652) (lf 16711885013) (lf 16711885013))) (node (node (lf 43432789794827) (lf 3244301) (lf 8781695105466144456742) (lf 43432789794827)) (node (lf 10994736881380318601250) (lf 6198790635077291409424) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 140200551866551) (lf 9150395800859894513704) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852630117) (lf 134154579509308) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3506487) (lf 1071984262045827128) (lf 1204243)) (node (lf 131404458762415) (lf 927847086018904080) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 7379535394676855488558) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 7010528434717234380808) (lf 1941613) (lf 1941613))) (node (node (lf 118757524684936) (lf 3375473) (lf 118757524684936) (lf 118757524684936)) (node (lf 64325255864371) (lf 9371756720948718764056) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 950357387037261832) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159669) (lf 801717703244398604) (lf 66528306159669) (lf 66528306159669))))) (node (node (node (node (lf 1335431) (lf 9150688575524852891828) (lf 738668407972724750) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 3219847) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99517816152213) (lf 9372062965723380514840) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 950363984375562252) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 92918464454789) (lf 115457138711701987074490430) (lf 792723698397610020) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 900827139535339566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911211163) (lf 105564660285470) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 950373881993625642) (lf 2056347) (lf 2056347))) (node (node (lf 113811198697607) (lf 3391773) (lf 1044931877553012784) (lf 113811198697607)) (node (lf 95119232770189) (lf 774706006990241808) (lf 95119232770189) (lf 95119232770189)) (node (lf 17181450416) (lf 900815594529030190) (lf 17181450416) (lf 17181450416)) (node (lf 16040927463) (lf 1071984268823871592) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 1099008059235991612) (lf 83417800140907063963435012)) (node (lf 3288719377) (lf 1143997876691763224) (lf 3288719377) (lf 3288719377)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 140203773255855) (lf 1152996279987929096) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 2483200005) (lf 70926621122665) (lf 1044913185855340558) (lf 2483200005)) (node (lf 158331687862288) (lf 105562780491792) (lf 158331687862288) (lf 158331687862288)) (node (lf 65424767508519) (lf 1144006672784883740) (lf 65424767508519) (lf 65424767508519)) (node (lf 729159) (lf 1044913185855528974) (lf 729159) (lf 729159))) (node (node (lf 2885787659) (lf 17249067201) (lf 8560145024297365651492) (lf 2885787659)) (node (lf 57728185999397) (lf 1116999922454822970) (lf 57728185999397) (lf 57728185999397)) (node (lf 173726931255324) (lf 900825489194156062) (lf 173726931255324) (lf 173726931255324)) (node (lf 942181) (lf 116010422566962) (lf 942181) (lf 942181))) (node (node (lf 3288473615) (lf 3211559) (lf 1044932977064607794) (lf 3288473615)) (node (lf 26941189349391) (lf 783720902826508304) (lf 26941189349391) (lf 26941189349391)) (node (lf 1026937276495052932) (lf 927843789363068986) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 639585917903945736) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 3424597) (lf 8781713156148537688168) (lf 1237015)) (node (lf 864788446912512144) (lf 6862945483724127797272) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12249124497688330010636) (lf 927847088837476410) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8657936489) (lf 8707800026287440527368) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 2617319431) (lf 1153058410315284712) (lf 8707655917696434176020) (lf 2617319431)) (node (lf 99517413531813) (lf 107213658325020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1107989974220062870) (lf 819754091852234780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 1098994317488193556) (lf 1630359) (lf 1630359))) (node (node (lf 95117487743115) (lf 3350935) (lf 1071947978161717286) (lf 95117487743115)) (node (lf 128104984289417) (lf 139650862661699) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691405495) (lf 927836092513239080) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 127557509644344) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3162419) (lf 130849266171960) (lf 114908697059465)) (node (lf 61026049777679) (lf 6715425569931664982032) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 1144030865128407124) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 8781388844198808289288) (lf 8255266859) (lf 8255266859))) (node (node (lf 3825410071) (lf 3195235) (lf 3825410071) (lf 3825410071)) (node (lf 102816619585683) (lf 6715398552731947221016) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 1117009268706312276) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255348851) (lf 9002677717688710758412) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 40133852274697) (lf 16846315707) (lf 1153002877057728532) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 900827138461597726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11511308765289616048152) (lf 1117002666804314140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777817) (lf 116009617260582) (lf 1777817) (lf 1777817))) (node (node (lf 81605370651179753903570950) (lf 3162383) (lf 1044928579018129450) (lf 81605370651179753903570950)) (node (lf 102816082665643) (lf 6862873421732043227152) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015642808479) (lf 7379535391378320605224) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852564517) (lf 1044939574134595646) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3227961) (lf 1099008059235991608) (lf 10134659219)) (node (lf 131403384971431) (lf 9150485859658302554128) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 927847088032170030) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 792708305234821128) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959660571) (lf 3482023) (lf 3959660571) (lf 3959660571)) (node (lf 29140480991253) (lf 9371765728147973521432) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 116007604027400) (lf 5436416017) (lf 5436416017)) (node (lf 13724918087124272316468) (lf 882782497342423052) (lf 13724918087124272316468) (lf 13724918087124272316468)))))))
set_option maxRecDepth 524288 in
private def p43730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6847ca82b310861fcc7048e051c0e148429485670aba19344e488e1136a28a431d927f0f263efc3df88c71f891e4e4f989dd0e361bcc1218e090e1e1dfc3ac87630ed21b3c7e08f7b1ef21f7c3d9922911361e4c2d085cca4ff06846ae527d8c36188c7db927b8a46015c38a853ca4db3e5442186f30de23d2c4f588d5140a201430d86231f6e499e29180570e2a14fa4f6cf6d0de23d2c7ca926d05420b6c7de86f310861c6c93d861b0c463edc29180570e2a14f42ad873f13da236c4c09266a4f73db4378926d05b63ef47ca88430de60a84933897d11aa28144025267a4ce3e52936c6f11e9606847ca924b1f6e1bf4311926d1f7a210c40282b3140a23544be8478a4db068492582490e1209c4027926d24ef3cd49268fb6a4db06849258fb70de23d2c311870924da3e24124826f04e2013c79a8fa30436004c37e87f30486381c93b8f7b017e1dfc36d87590ec61d3c7e0883d06a6201417c8a0324f328744a452778ed20c541e9863b18d549d67d186fd1f2a3f144208805140e49ce46c8987097d49c63b4877ea4db090c3788f4b03423e540bc87e1086e0f3c4af88d11332280c936924b1f6e148437e80410c462004298926f907a210c2ad87551f7949b67ca843704861f843788f4b02f20f3c4af88d112f60a8416d8fbd1086499e8e9847c8de3068412480530de23efc387827104ea0b6c1f7841f084a3ef47c48fc30de6499a932c93f239b287c4b046f180a606847ca82490de23cd48e683ef083e10947d18f891f86091c3f086f724ce09c436886d30e123ef442187ff1406234449e895f24ca3db493683cd090212247bd80c9062949b6219843505320dbc7d6526b848e002402d83cf08660a72932c247056610dc93252678fc2091c9338f94a39b1bc479a805303423e54124827504da1b5437787090e260b347de8fc31eda47347bd926b07ee3e240c191c9037606cc0e6867903ed49ae7e18843054249ac93680e3076e05647a083511acd49b638d8023018a3d04914893d11a2280c0dd861b100949ae1d680eca39b0684124805304ea1c247de91cd0de23cd4064831306da49a63d58fc08de31bc40d08f9507de107c2128f891f86091c3f086f724ae492c933c2a1059a0b6c7b68fbd086e210c3ff8a0311a224f44af92658b3a498e00483cea4bb0a6c92cc01b06251bc602981a1049209d438a925683430924193832506323efc7d18f351ef61d6c05f925924ba3edc38a81a104e60a8416682db1eda3e547de871b24c63d2c93281bb0de2148c30d86331f8610244218805140a23544f5873f0ab614ea932c24502ee060c7c48489086e0bec4a68a0d07e2258c1e552639f2a148c79a8fa3031a086c203853b0a7e19d42cd865f2402474c5c841a1a4ba3edc38a83271f7e3e8c1928f3506323dec92c80bf0eb60fbc9318f4b03423e242108e0724c923ee4ec88faa4cb148c29d853f121719d431c41a18072086c29180bf048a12240bc82fb1292234448581a10c3614fa931c3ef0eb6091420f8f890912498617d925f929223444c284b6a4bb0c9479a83272499496e506899ca4b3015c92bc5b91f6d49563f583eaa4a70da41875251809e493e79a870f249b16e47df524b8492015c38a8270a49303047a080bf1e6a056405d9247864a013c07152458c462f62921c4371f2949065068934a47f3d2c91ecf952477101c7d152398fd60fac00a8274a46f3e5491acfc308123e8a919c7c31f7d278646c89e10d9d48c61a28347245f3d047e080cf0ede0c4a916c3e507ce005436a8274a45719cc3595229848a018c1a8827ea44f1c7c8ef8fc310823e52493ca25124d04ae386888a825304a400d812aa44b1fac210881e9eef11ac23a8bf89ee71efc7df4f61a44a3d847b983431eed48969128f6b067a3d8a912c34f06763e02911c2e905c21c243a6522181aa1a827e7cfcf1f3e20fc7ce4fcf908a210c7e749a781a21a8248cc0cf0ed20c5a472c4891a351d5e3ab8c8f0e72332a471ca171432238c47289a7123215c432481eaa43f27fc4d3521d9eda3e0c19d8f7aa43719ec30386b29f772ebc39b8bb29ef33de41a98fc10ac63eea7bccf7b0ac63de23abc73b0e6e324a3aac7570da21d5290cc6130ce6198a90bc0c90636038a90ac37f2425161e2c385770cc5484e3b787a49c3f387c331521189320fb43718316a41f483c3e787c922e9483e88a87c1222d483690187a0a41712bc440c88110fe1bb2904d1e3046a481e102802c8b3b1c6c14045978b3a19442cb52058a4618cc388853ea4071db43b586a0a4031a0c0fa51ff8d0607da8feca21137947ee2d085bca3f316942f451f78f1628b42e589b991ca26e28fac67b0c0215348f591ef0b36168c8f9c71f0f4547c643b82ff095947be30091ed8a9a179a8f5c54d0c02178a8f4c87d1165479e43b8890a3cb3d8c7be82b31f091ea63b783168f4f1ea436d87a689531a140fb41f983fe12cc24a41ef83f219540f744a789521a7c25351e3839e080c11a51e187160a7a8efc7050e9947763bd877d0dd9476e103822ea3b30f1422151d78ce211b442546878f6a1ebc8cb463d8c1a18f43438628a3ab303c6dc84651b4d474e7a581e51f2947467e08fbf0f623e0a8e7c0c701961a828e6c6e70da6014c13a51cb848a0d5c24282f6a393060c1f451c7848209628e2c04d01c9) (q (ReplayFast.packedGroup 6 0x4a5400581832501002e91a800b09020fbc1249288a46f287449e523587de092412282471ef63e2491b8f95246a098c7d1840708123d2c7e1818324aa1fac1828307093212942519282a46b3e541f78249247a3d2c02982750e2648d291bc2451ef60fbc12492370e1e0c841375237a54648da005c3ef0016092494c870f04e6014c91f5281a5023d2a94cc3ef00164a947db82491f7e48ec94c8272a4773efc0d08f830e1248ea952c24900ae1c541395299809e4a62951c1a10e264a867df8f830f861f1c8e88fbd1f8a4a7e38f88570e9d4a7613f80631e814a6e46c8940a49f092413a8715249e3eda94cc5b91e694a5e4a989e78d9e237c4f3400b80164a567c49293a5263e52497c9f5125d4a4e1f88fa28e53149403985df0e521562005c3ef03423e0c124923d1e96014c005827524671c2438792331f794a1e9438fa2a51f1d6c17b400b80163e52945c7cd0f4622a47e2400ba47a3d2c1f78249001647243f5923480174a2c7bd82a103423e0c9479275129223444ab898500160cac7d18f3525260e8a3b2c7650ece1a82949c0db0975002e9458f7b03424a3c93a894b11aa24fc4a488d1133210cc91e8f4b1f463efc13182a103423e0c2048fc30f861f1c8e88fbd1f8a1c7c16888571eda477c912827b04fa156c30d86330002002c35d92918a623eda947cf7b1f06487419e84491f594a2e91e8f4b03060fbc1248fa325164a2692a9288a5173e8c1318499094a128c182830725161fac944528d927a28744ab528b87de4a0a944cfc3250f10247ca5283849247240c180531c0e4a0c942c5270d414a0e376802d052a1bb4016883903ae117a940c4071f2949f612487130fd609d400a83e8a4eb200417b8f350eb60cac7df526d85a248ee3e18fbc979b1f1c7e24801817e0bd2378c7631f7d06867ca86f11e9648ec0d044b9927e10f650f894a83430684124843d059a49747bd84b91f5a0dbc400827100220a5c2248f89179a49462448fa2979b068421e925d1ef60b3425c8fad06de0924400827100220a6c3958fc10eba0a5c2248f89009e3cd405f8433179a1bc47a589ed12c623644a682fa897310f45e69251097120063788f4b0e263f0c0d0843d059a492c384859724fa3e547de88430dde1b4492e8f7b179a3edc020852104920a6414d805b00e23d04060927524923eb42248f8902f21f84007880124da233a93ac4330de23d2c3898fc3034210f4166924b0e12165c93e8f951f7a210c3778bcd09723eb42249274a4bb0b34124836724fe09c436886d324b92f361668bcd0342092412282471ef63e241b3927f04e21b44369829907a648e293fc01100260a6c36d8312a4a30b340d08249090249247bd836724720c3c369801304e149262428fa2a4730d9c1884bcd8342492c7db824904de494413644b98de2068421e82cd24963edc5e68fc31f2a092425c804f04e21c247de88432472492293acf890fc227b4400895f24db287450152499e96188c37e8f95100a281446a897d23a611ea91cc6d1087a0b341248433053a0a64038833906ce3d047bd8fa301821f7e3ef84b689733cd43788f4b034210f4166924b1f6e2f347e186230dfa3e547d1927704361c3c25c898711b2281c402883d10863ef47bcc7250e9d2f3621e82cd0de23d2c0d08f9504921c4c138826f009e108479a8f891f46086c0bc8483086a0f2c936895e887b10f47d149ed82f20f2a2cec34f1ef23dea21ec59d1f5a10f47e18713034209244f6848109063e24210923893db09240d08f6d0b3a3eb44f68f7b1ef23e5421d82430de23d2c5e68f35043649241b6836b1f823d0438e8063050624f4936c8d1130a12e246dc8db12c949261248fad18823de619c835d06b648ba5e6cf6d03423e542ce8fad087610f47e1871304861bc47a58249009e0324138827505420b6c2108fbd1f121c6c0bc83cb12c2235449f827d06720d744f9c3130ede3f024f6c1a11f2a16747d68f6d087610f47e1871304861bc47a58249069e12144698f35009e09c413a82a105b610847de8f890e3605e413e92650795234e10d80bf096a1f7e17a9279130916763ef8fbf13da10f47e187df1f463efc2ce8f7b0eb61c4c7b682430de23d2c0d08f95049209d42108f8902f210dc24483cb12c623644a6924905f5167621e8fc30fbe1c4c7b682430de23d2c0d08f9504920da44f9827104ea0a8416d84211f7a3e240bc8437179a02ec06780c91e823cd403180390b3a24fc46a88d312c2003c36683ce979b3d2c7c481790e36090c7038313061e1b943b9876f0902127c7e083cb12c2235449f827d0b3a0d7c02d8f41005a062c32f822b0bc204b24f9cfbf13db013c02b88e1a4ae3cd23efcfa3034210f47e182491c0e1f7c7bd876906d20c441898887093e48823efc43d1f863db437881a11f2a1f7c8e981ef179a10847c4843709122f3c26f8bd08fbf1bc40d0843e887b3db412186f11e9606847ca824913da10ec7d68fa3087a3ef416d8709249609c47db802f009e188c79a821b24ea144c1e083b9025e0ce41b483771ef63f043ae80bf01ba0be42b3d27911e510fe8e981ef17a510f67ca82b30e36210c37986f11e9649b439f855b24fa201450188d1127a3e5442186f305661c6c936873f0ab610fc21e843b0f26159c7db47938a46015c38a853a8acf1bc47a5855b24fa) (ReplayFast.packedGroup 6 0x12645a8830f062a0e0c5e6c76923a12d464ce8fad1f2a2d0c21b8f8909324a5421982431472114c15081a11f06092401180c9019e0fb479a8f410dc604d418883a3251a4a825a1c99d1f5a28e40d08f8316a203240678f3502de3d0409a8345167e2d1c2738b4296a3090c4ce8fad1f2a114c15081a116a20e0c1c08f41254224f44688985179a47425a8c99d1f5a28e40d08f8304920c3c189876f1f820d1c68e84df1a31267651c8f9508a60a840d08f8304922674468893d16a23db41218343087649dc13e827b0e3a018c9174b51a50603240678b50a507114c1688fbd147206847c182490f861edc7df8fc10ed20dfc1894b519e6a114c1688fbd147206847c18f4102de0d2409a8b51167d26764ab899d08a60a840d08f830192033c79a8f4106922a5e09a83a2933b26140d08bcd133a255c2298a9704ca28e415081a11f060924189833907464744097838501c63d0409a8f34979b28e4124876924da0c5254bca391f2a114c15081a104922a5c5e682d10e123db413a804f24620e141c08fad24ee24f48e888d10ed2261495e926d80161204927c4b71f4548c679a800b03423e0c7a0816f026a2d025e6ca9708a606847c18fbd05d22d461bf923e952f28e40d08249152e0c4c3b4899c952f493c51cc453001606847c1831f04be3cd451c8a97060a0c240678f41246205bc09a8f6d16a20b441a4834d25063ef47d6928b1f812a5e0d08f8306423efc2298a9724da3db254bca3903423e0c1908fbf08a6092413b82e925861dbc3d48a9706863eb45e692c78e3e4aea54bcf9508a6098c190825f1472068413b82e925861dbc38f800b04922a5c6b386ed258e3e2421b8d6309be20cc22c52c789320f847d6843b1ac54b16121843707994b0e0d091d0947306841908a39070a474251cc33903423e0c7ca831f1e6a114c12f83210542002c7a0816f026a28e41d1895711a224f49508f6d06fe4742950c33924ee018c7d692a104fd4b0649e8a1d257f255c1d1524f8026032492752bd80260c52918d231063e4ae679a800b03423e0c7a0816f026a0d145a852ad941a261a918c00b03423e0c12492311a2d4aae121833904fa09fc22080631f5a0e047a052a18e3a0e0c7e052778672090c21d827d04f61c740318fc1070a3d0291fc7b71f8148f602780ea8ee31dc4350499d8ede47424afc0c5123704fc7a048e7943a257a470c48509691b0e473891a88a73e5491f8fc325423cd4229899d0d7a1b0c37e8fb724964a941908f7b247a02fc17c894911a223cc9378f4b083e2382937cf35017e3e8c0d08f83043600e4919523b842a12d2919c14901b92676229870f25423cd47d1923f1f86002c12488e1133a48cc1398321083e3dec91e8f4b048a02fc10d84bf130a261c46888d91292281c17c86cb140b4aac401499da5423cd47d1923f1f86002c017805700a63edc7a585210436188c25f898711b22674503853124de2012470c4530e1e48fc1248f8911c248cc13780530855238612384531f46002c1908f7b247a4ab2229d2a103423e8c91f8fc3001609247038fbf0dee49dc91d88e10a46015c9528a0506660ce429f87930c3619d495c841f1f121f844018a0711b2261c25b848109064a547d68f6d25064a0414d845508a64abe03b8662940b238495280570a4606847c18fa3247e3f0c7df923b0dee4a8479a800b255e3dec29f87930c3619d495c841f1f121f844018a05140e235446c8959130e12dc25f848301b63eb41d182c50f8e47447de8fc50ede1c7c1c192bb91521e8a95cce070c7123867df92a111c14ade38f8750a56b085425f52b38e3e1d3a958c9f5141149de9509276a55f4a840d082ed066649de9259276a5433e8c0058249009e48cc18f832b1ef648f4122923b04e64a847a5841f1f124ab6244925f24e94a860279233065648fc7e1923b25424aae30d86231f6e4aa6291853ea54306847c1804f24660cac91d831f1ef648f495082c505563ef47b68725247e3f0c7d18fbf0dee1d6c122800b034209248e8874f107a201450188d1129249d417c848501823eb47a08389254d4a8691f8fc31f7e1bdc3ad8245009e002c0d08f830f8647447de871f0e9e20f44028a03140a234446a894912b20be41d180bb249b04bc072523383423e0c124923304e148fe7d1923f0e260684926832125414a9e038829aa54723d494cca1f12b14a5619c81a11f0609241a3834525133f047a080cf0f514a0e19c81a11f06092436d872b062e3f04067834d1e814a0614b829900361b6c18b527f8e4a3ef2926d23f0e26002c124924b04de09c42128421002600bc0278f4b1f2a3e2479a821b048e493425a9281130a0ce4468927f12be3db421b89eca49b3cd47db824909020c543b4924ca503091c0bc84b5130a261c46888d912be243c4f6819f086a11a47d68cd319b2138466d523f8e26002c1248f7b048a48f491f826f04e21094210804f1e963e247d18f350912234a91fc71303424a847bd871304923e8c91f848109123e242109255002a09ca91fc32b1e6a3e8c91e8f7b048a002c91f842511a63d2a91ecf7b03423e0c90e833f247a01c47a0523f86563cd47d18f7b048a1c4c005824904e600440298f4b11a648f67bd81a11f06092419c921d06820a6c3958fc093bf1b3c49f8a1f13bd48b6124922ca46b49447bd400b9f46))) (q (ReplayFast.packedGroup 6 0x1d6c7df832b1f463cd401c821b14720e8c95180dc91eb287c47a4a3991c226740d0921d00163e0c124812f026a28e47a04a0588a60684174871f04be1b24470899d243a3db47bd82a100163e0c12489491296234446a8957127e48a47a083a3025e28e2364c45303420ba47ca899d243a3db4362871d1f8228143648433086e10ec7c48fad1aca2524468895716a13596229825f133a3dec122824924ea0be424080bf01820f9c79a8f410dc61fac195838d258e224a5a8cf951eda1b2421d8fad086e3e242198453140a097c38e8fc10e2e23844ce81a1243a0a840058f8304920e8c097891b14730e346b38a39003a048c27884e30f461b8c1f34a3996a20f92364c453140a097c7b6871d1f821b1c0d082e9133a48747bd82450542002c7c182490d92001c00680bf018209ec79a8f41127a24fc19588d111aa3e8c7df89571296258493a83cf090212147c487c71f5a3f141c68d63258e007437183ea8d93114c502825f04c23db438b86c90d8a1aec7ca88e1133a068490e8f7b048a0a8400582491aca0be47c489491296234446a897b133224fc13d800100b628e423c84771e9620f40ed81830372488c016861b0ab6148c9484d6391c226740d0921d08a60a840058f83071a358c1d18d67025e13a40914a39831a26740d0921d1ef6091422982a10d8a0be44a488d112f63e540059282940b3db438e8fc10e2e1b2436286bb08a6068417487091f2a267490e8f7b048a0a840058a05005e013c02b805304ca3cd49188fb71e96345c05f838d1aca0be47d68f89129210ec468897b133211e441e92230ab614c430d8623244a3f0a502ca0508a606847b6871d1f821b147ca899d243a3dec12282a100163e0c51c82f705f2492400380c11f5a09ec7a0838d127a347468c88d109d2255c4bd8c970746490e11d8476947306847ca8a050492114c174870904ea3db44ce921d1ef60914150800b1292252c46888d512f624fc23b827b000e35947c4841f23a52816124845303420ba438482751eda1c747e087171f2a381c21b8f89140a00ac1ee818924061bb2502c99d034248747ca845305d21b147b6871d1f82092421b8f891f462394240843b1f5a10cc7bd824507da1b8c50288d112920be40608f41071a4b1c28f8d1c940b06847c1824908a60ba438482751eda3e8c51c8f4b11c2267490e82a112ae26141d1926d12bf04bc10d80e31e6923964ce8f7b048a002c92f82f691c3490c7c4895f11ca004c4ce81a1243a3db422982a11f060924174870904ea107c7a58fa324c625244688957130a0e8c0978a050e3a3f044708f41026a03b479a526d801612fa470c99d1ef6002c062838d1e6a3eb410d88e0940b06849218f89002609244af845305d21c2413a899d0542498c4a488d111e6107c7a58a051eda3dec9148f41018a49ba931ca0511ca02ec4ce81a1243a3db47bd824508a60a8417a82f924921b143ae8fad245249467e0838d1e8128169218f8912be02ec009899d034248747bd82450016092449e893f11a22354501894b05f21af4365875b1f7e1c3c13a841f08423d2c5028fc2a48702ec4ce81a1243a3dec1229243127e23544a5925105e9490e05d8d65133a068490e92429acb26740d0921d1eda3dec12284530542002c36286c705f2252c4a688d511b23e5449f896324c5257e4ce81a1243a3db47bd824508a60a84005895f1f1235944a5894d11aa236449f896324da1b1c7ca9263886e498c13d526d933a068490e895f1f1235944a588d5127e490e7b68f7b048a114c150924304f935964ce8f7b048a494493a495f817626740d0921d1eda3dec12284530542257c6b28fbf06661d6c06282f91e8248be4a6929b245135964af8fa308a6097c47280bb004626740d0921d1eda3dec12282a10492381c1958f351aca09f491484331e820f941f480d1019a21fc3504d6588a626747bd8245054206847c1893d127e234446a8957129649d417c84850eba3eb47e0838d152e3d024afcfa311ca02ec4ce81a1243a3db47bd824508a60a847c186c50e2e1c7417c8fc11292252c46888d51f2a255c4c883a312be3efc19587631e6a04d47a08119071a1e847d68895090a10ec26c495f88a60a844ce81a1243a3dec12280bb0d8a0be44a488d112ae3e0c1d1877712be0cca472cf9508a6239412f899d034248747b68f7b001648bc7c484371ac63e8c2448d651ace137c253522f88a6239412f82630176008c4ce81a1243a3db47bd8245054209249468fa324da0f941f584330dba09f449f88d5129648bc17c92958eba3f02936c0bb133a068490e8f7b048a120417a894911a22614936528d88a6239412f8263133a068490e8f6d0e2e1c747e0922f1f454a0e8e98476a45f008c4ce8f7b001609246b3922f1aca0f941f584850dc63eb427587a2a45f009c011820b110212b426f8b5189ca0fa45a1c6e30f45239605d899d034248747bd82450016239424082f5129223444c2924e9473107c9218f8891cb06844ce921d11ca3d040d08f83027e05cc59f48cf919e003a472c99d1ef6002c68b80c51e6a3e8c4728f89083e3d2c10d8c40933b28e40d08f83049226747d68b431eda0dec5a8801b0192033c79a816f1e8204d459f8b47069a3f043b7872b0622137c14f4b5196864a0c7b64b43933a3eb451c8f95034209245a184371f12) (q (ReplayFast.packedGroup 6 0x2c06c87770669087610e831b1e6a3e8c7a5821b063a3efc0058f5b04821bec01d8f951f46101412e8309a4e624d210ecf9500163d6c120831d1f7e1bec18d8f3500763e8c202825d1262287449e92d3259e24dc4fa8a090732093c0c192d108463f0c92b821d1f5a121c7b682a50aee10cc1eb8309062e1ea43728fc1005a1c7402d828086133e540058f5b054a090418e8fbf0df60c6c79a803b1f46101412e8931143a24f41278027061249b438b871b0dda3ef42dc87071f6d15de0c18f9500163d6c202824f07da1f74401861b0369121e127844907da484436e801b053d08760c1800b1eb6090437d803b1f2a101412e893713ea282449a8a0d130e24c450e893d049e38247038e05096e12fc24381ff043a06d430d85b9100a200c7db884110861f7436385230c5e3ef41f68707086616b429d86930aee274451089f90fb24b547b6844f08a2198a96ac241054a0d7413e52d380163d6c1b383691eda3eb41529276a5a3060c7d1831d1f7e0c6c79a92cf00163d6c12086fb00763e54202825d126e27d4504824f07d6495436a86dd0dc61f747e188030ffe186c41e884303723ef40098317074a1d3a967c00b1eb6090437d803b1f2a101412e8935141a261c24084b6a4af015492b52cd927a252493a52cb80163d6c12091cb05ea3f0406083791e814b263628282a587089426b52bda4f224c295cc6ff1f854a8e91b8930a53b085406e529380163d6c120833906ee4a5417b52918a9e166a946c213033d4a2e0c19287809a06ca941c063050549d61a7848505ee0bd43628007050549be39086eca4db093c0058f5b048249b418b8023019e0fb47a0843300c60a02936c00b1eb6090419c836b2539498e2a8802ca49314843118530a47f1e9411085c7020548c612786db0dc60a7c00e83eca45b3f047d691cb8eba472a911c21b13192356127833911aa481600d8023053e1b741f648d58672093c902829f003a01c41f68f410dc60cfc46a520586721b6c39583171f820d047bd4d6380163d6c0178043007e3edc7a58633030606ea29fc70b00163d6c0178043007e3edc7a585230c6614fa4cec2410dfe104c12b498d817a04d406e48d9929224f417b82f50d8a001c13f48d5862e3dea378c0bf00163d6c7d682410de2492417a46f1929a23644b186f11eda252c46a893f1262002c7ad803b1f5a002c7ad8241131a471c35d827d08763e524c6c00b1eb623961528f9490b319d433146f19262002c7ad803b1f5a092c3788fbd0e4a23947c48853131a471c6b18fb70b723efc4ce82a10fd621626b2cf83056e3e5242cc7030e9e1d4442c85950a4a47726b1c3ef00163d6c9438fc31f2a102c7a58a0b8306281602a8633037526767e1840d1f2926360058f5b0df61bfc3808fbf1f863edc3f5852323b9214e392824b00163d6c1208e0704ba095437786ff0e020a847e18fb70e9e1d444298587089e01d414e48e59262002c7ad803b0482123c949825d0d7e23861e688df886a3e52433c3f31f291bc6498800b1eb600ec37a91c7057e3e52229c07705390bce02a920483431fac8e4400b9f4626747bd86f10eb63efc36586bd08a60bcc1688fbd1f2a002c0d08f8310ce3eb424287cd1f8a222425b8fc3131a210c3ff88df1415219e179899d1ef61bc43ae8fc10e561d6422982d11f7a06847c183892515217e42f865310cd1bc67d1845305e60b447de81a11f061bc45028fad089223844728481247e0bcc224845305a23ef40d08f8304920e24395829f003a0fb4371928a91c30bcc4ce8f7b03423e0c12488e0940b26747bd81a11f060cf492488e48de306847c1899d1ef63e2424488e5067a3eb4179899d1ef606847c183411f821cac19c845305a23ef43e186f12515257e1058209005923861a0833f1f823d04395807123c12346122848511a51b2602d802c85e726740d0921d1eda3dec12284530542002c7ca86c905e63e2421b827d127e23544a589611f46122496286cb05ed0bce22982a1133a3dec1228f6d034248743648f9505e63eb421d827d127a23444c2800b2492493a179c2f30d9223844ce81a1243a3db47bd84530542002c7c18fa3140a099420f8f4b1ac63efc3ad8b5111a2255c4c283a312be12fa502ca051a55358e22981a105d21c246b1876305e61dfa6b1c2f30d92114c0d088e1133a48747b68f7b0542002c7c18fc10eba2d4446888f312ae0e8c0978d651ac634aa6b2cfc103423e0c4ce921d08a60bcc1508f7b1eda1b243ae8b5111a2255c1d1812f11e6002c4708a051ac7099420f8f4b01c649ba5a8c245127a252413f8a39800e0be2502cd1709ce138491642f38d9226740d0921d1eda3dec122845305420bcc7e0875d140a09fc00382f9129223444ab899d08a6068490e82a11f060e8c8e8832b02923cd2502c99d1ef63f043ae8245034224fc46a894b05f202fc79a832b23a10bce229825f0d920684174899d243a3db47bd82450542002c7c1871f05e610cc13e893d127e234446a8957129649d42408a051e82030417c875b1f7e0cac79a92b902de04d42738b60940b10cc229825f133a068490e800b04920e346b18d67003a13ac5a183ea85e7114c0d082e9133a48747bd8245140a49d451c82f31ac928e6124845304be26740d0921d1ef60914502927509020f940c18f4b05d21c7c1508f8305f2) (ReplayFast.packedGroup 6 0x3f144228fbc89b73e8c7ca800b1eb610146738935141a261c67683b509e22cc46448239097d08ae7ca800b1eb63e8c202824f0482136c11582bf1f7a1c9493f88531e823eb406083550fbd08ae7ca800b1eb6101408181db19ce24c44998a1d143e25244be822b247e0dbc1b9922ca47f093c0058f5b04824b8c14c801d00e21b7439583ed1e823f0424080c10eba0d6417e44db9f2a002c7ad8fa3080a090415083a519ce24c450e894909b61cac93a8fcf9f823d04378c75d06b2030417c44db8206076c7d182a11f2a002c7ad840519ce24cc50f897d045624c450e88ff12920b547de83a50762093c120829f003a016c0388f410182136c7d686f106b23f047e7848105f61d643ad87a31f7e22a47e2884525c13f3e7ca800b1eb63e8c202824f07da14241f287eb115210c47e785de8de303040058f5b04820bd417c84810eb21d74283923f1f81136e06084c106aa1bc2115cf9500163d6c202821d886611da081c24f043a3dec1158f6d020601c41b88fa325c60ec426d8577a4ea0a7a26dc4db04563db40818371043a3dec7ca800b1eb611247d68fa3080a12146b383d31ae9136e127822b1eda040c03883711ee615dc10e8f7b1f2a002c7ad8fa3080a339c4988933126a287450f8a0d131e25f44c39275053e10cc2248fad090a0d5c23b84b51f821e8c44a823709b549d603892e31ee63e540058f5b080a339c49b89f5122224c450e89490dba1b7c146872b1f821d7493a824f00163d6c12083ed09020bec05d800d017e00b479a804d24e54b8e7b98f9500163d6c2028ce7126228744a4824f05360a5c3958449245949fe1b8872505aa4a9a7b9cf95049e002c7ad82a1057e49fc14d410384563db42bb821d1ef63d04081833906aa0d647d68fc108921cac42982a105aa1e8c7de88a91f463e547e288451ee64b867ca800b1eb610146738935141a261c1948f35097e12dc10d84810bbe3d2a081c21d1ef603041158f6d0aee3e54127800b1eb609047d1840525c21bc41b7844919ce24c450e894911fe0be417a875d09023f0439587a510a60a7c2e383b100b6040c110850699cf002c7ad824119cd1bc60058f5b04823eb424282f5129a25245068a1d126a1bc412b8f350df60ca47df52e19f2a002c7ad8fa3080a08ac7b6821d1ef6090415082bf1f7a1c944298fad0fbf12143ef422b843a3dec7ca800b1eb60a9496b822b1e824b7c96ec06306a2090496e827f0d761b1412b92bd25a14b76120893d127e287450f89311296095c35e92d0a5af002c7ad82a504823eb421d8fa3080a4b3450e893119cf095c4ce82550df63f0c29f8fbe8b5b33a467383d319d508ae7ca800b1eb60a9413b8577043a3dec70392d704564b847e0849d0b59200e11b8c8c8b5b3f141ba85771f2a002c7ad82411f4610144018fbd0e3e1e8c2d683291f7e1bec12b8933126a287c506897d130e12dc24092ce8b5b002c7ad8f951f4610144018fbd06ea15dc10e824f1e6a0cd401d87030b5a24cc50f897d08f220f4420874f1f860ecc3f586ed0042009c5598503024512761ba88a925ba1e9c28685dd093a126c35052e19f2a002c7ad82a504821d741a9871d16a209f450e893f1262287c4a582f9000616b496fc4051f454b761ba92e084570dd496b82770aee002c219822b25ba4b7c7e092e1a58e22a417387a70222495a96fcf9500163d6c152821d1ef61d741a98b51143a24c45f18f9500163d6c120846523a6095c6b392b988464ae296ed2d71f2a002c7ad82a5043a3dec28788a91f820d4c5f18cad19da08ec1d98b5684573f1496b84331f2a002c7ad82a50aee08747bd824f0456119423691d30bbe12047d192dd1f861fac21191c8a5bb49844ce5227896e26264fa89888bbf060c127800b1eb60fb43ee87eb1f863e8c37f899d126e4ac43ff422b9f2a0dd40058f5b054a09dc7038be317820d4c1d982e71f822c0438f87a30f4a22b42ef92db175a08ac331867d0cf6489c60752db84722e5a96cc49b0452141a96bc5130d6d2cee61e823d16754b3e7ca824f08f211dc42091d31f8649b60c1842324a9200e12086f5108a095c23c8933143e25f22bbcf9500163d6c2bb8f3506523efc7d188031eda0a949368433259d4b46060835105f14b3e0058f5b04821bec7ca840504ae24cc50f897d08ee474c0c1804d245606d2936c8031eda15dc79a832924da3efa946cf9500163d6c20284b696a30d4c5a8526d80163d6c1208f951f461bec20282a504ae24dc4fa89110dc6093c936848107da49d60bb818324e52d4638e8b50a4e7002c7ad8f4b007e3e5420291d3251949b60058f5b04823e547d186fb080a0a9412b9261926a28344c384b6a4af144c1df49f9887649d2401cf9500163d6c2bb8f351f4610141948fbf0df61d6436d821d1ef60904401825d04ae000c15088531f5a12149304853849e0dbc224829890073e8c3ac800b1eb609044988a1d1292200c17d84810c5d200e49a8a0d130e3e540058f5b1f46101436d824f01823d040388371053e11247d68485096d18be3ac800b1eb6090417d82f9090a0ce43178fac8aef1d6410e8f7b1f2a002c7ad8241007602fc2bb8fbf0ec63e8c7e084050b5a24c450e894905f60be48e5848106720d4c7d68f6d0c5f112491845ad9f2a002c7ad824104ba095437a82a51f7a214c7b64577843a)))) (q (q (ReplayFast.packedGroup 6 0x253a1b0cf9500163d6c1528f6d049e3dcc68b801b06aa0d844f98f7a8fdb0ce41b392cb1ef5068610e80e307a6040c62140e3843a120408187ed0542038c0d083ef1f46339c25a8d63a55a24d20d0c1a11885038e07192591e6906867ca824f001606847ad40e39ac616743f683b707560a8410e84811f5a040c7ca824f00163d6c120921701c63dec00d8023017603147a083551a320bd421d894d1eda283416a829f126a3ef436e86f507d20fbc12b4d638b3a1fb41db83ab054208742408fad0206002c7ad8241005e4a341f782551f4624d45068987096a49646b18f34a51b00540088f95049e002c7ad83e90dba1fac14f8fc31eda103421d8d28a4b308547d14d63802603a23f6c59d043a120408187ed1ac60fbc7d1926119cd358e7ca824f00163d6c0d08cd48fdb12040818f95049e002c7ad8e07054a0afc7b68fbd0e4a0a6414e8367075e004400d801d00ee01d47bd9259129a25245068a1d126a26146b183e90daa1fb43a8874f24d31a043314d638902002c7ad824107de3e8c25a80e31e6a00ec10d825d25723d2a2cecfad02063e54127800b1eb6381c2ce8d631a62336c234843b08d60afc5e98f6d1a9a3ef4342872505320a741b9807700ea3f04331885510563f1444b8d4ea4b33e54127800b1eb6090415282bf1eda3ef4392927f05323d0419c80c105e9358e10e810307a634ac46ccf9500164b7c7ad459d843a12047d681031f2a093c0058f5b04820a8492c8f7b24d23db421d859d11b228744988d3107a649d4205840d1e963f0c6b182590e020bcc7db527580163d6c120825704aa1bfc6b18fc2a4d30a8492c8f7b043a12047ca824f00163d6c12082d51f7a1bd49348339050a0dcc7e0875d05ee2534506893504ae0fbc0d0c40b081a3d2c0d08fc2a4d3002c7ad92591ef608740818f9524d20f4c96f8d2aa4d33eb41279269053e1cac7e083571a3949a67d680711e820d5468e5259843a3eb40818f95049e002c7ad84a51f4610146738d2b12620f4c50e8d31127a10ec9698f6d1a3a13446a792391f8222dc1b0872d25c948e6395876f24b20a7a10ecfad02063e54127800b24da087493a82a1259a0b9c7d18ce71262287449e92691a762a542428f7b25a648e41878d1d2462006c00980cf0992113c9048c9ea4d349b4150824f19ce24d4506898700164b341738103076e49a47df92d91ef612145e884b5047a2d12934d26d0542339c49a8a0d130e49a47bd8485251949a600592cd05ce3ef4081824f24721dbc93452d98ed248e2966c2a105aa3db47d1824f020616747ca843b24da002c7ad824119ce24c450e893d259a09f47bd871d24ee3f043b78310a4eb08747d681031f2a093c0058f5b04824b6415282bf24ea3db47de8f7b24fe3d041aa80c11f4612145e882f508d2252c50f899125854b667d6810325b23dec7d1848519b14b667d6926d02063e5412792d925a624f450e893125c3339c7d152d999a60c3c188859d00361b6c14d8f6c843b49b47d68fa3043a4b647bd92e124eb040c7ca824f00163d6c15282bf1eda3ef43929274a5b3093c7ca810300163d6c1208e07090a336415282bf1eda3ef4392927f1e820d5406082f51296287c4c892d908664b0a96cccd9049e34bc14e846b003a01dc03a8d4307da1a143f68662843b4b641278fa31f2a3eb40ed926d02060a841d58ce7126224cc50e8a1f127a25244be8477043a10cc21d8f7b1eda12148e58d1b1f820d5439592e59e824b8e038829ea5b33e8c7d6926d020634ec2428f7b25b20a84970cce7126224cc50e8a1f127a25f410e52d99f2a040c1278d3b090a3dec0058f5b19b64b6415283111eda1b6c93a52d980163d6c66d8d3b054a12147b683671ef54b5e38192b58e4a0b543a7527586ce0c3c00d829a843b076c93681031f2a093c969830f0622008c371821d07d949b67ca800b1eb6102c2068f4b09b63f0a455c24f08921c9416a836f0531040e7ca800b1eb609047d1840502063dec18e831b1f7e3cd437d803b04ba24d450689872569136e127926c893b120491d422b90821ffa081cf9500163d6c7d184050206076c703822b1eda0a9496b92dd19ce3d04498893306ea287450f897d09b60ec417387df1f821c7c23b843325b212743ac87a30f4a22ac2ee86a0893b08ac00584db05ce3db47ca8f5b054a3e8c2028ce7126228743ef8fc1093a3f1408181db1266287c4be847f10823f0c38287eb08ee10cc38f83b3126a28344c3894925ba3d04176824f048249d479a8335017e1d8c17d86ed090200ac1f652759f2a002c7ad8405049e031425b848101ca00541f647df8eba2d4224ec4db07623e8c7ca800b1eb610141158f6d054a339c4998a1f12fa4b5c96e8f4106ea040c0ed8e07093a11dc21992d92405136e7d18f9500163d6c202822b1eda0a946738933143e25f496b92dd1e820dd4176810303b6381c26d83531f821f7c7e2851324ae12740ac922d8ec60cd23efc00b1eb6101423f883d108221147e18fbd0e0a4aca26dcfa31f2a002c7ad8405054a339c4998a1f12fa24c450e894925ae4b747a0837504821f7c17c80bf1e6a056492b8fc509b611fc45d8cf08fbf002c7ad82411f2a0a947d1840519ce24c450e88d9090224cc50f897d127a4b5c96e8f4106ea1d64362875d04fa3f0421984db0a121e8c289871f08fe) (q (ReplayFast.packedGroup 6 0x3e8c0718f8900163d6c1fc80eb1ef6002c7ad92e125ba24c47a08a1d071a1f7c7e040eb81c63e241c18fc10e3a4aac49e8a1d1262038c7c4800b1eb6039e43392e081c7002c7ad82411f2a038c7c182b701d624c450e893d04563db418a834b1f5a039c7bd838125423d02073c34b1f5a0c541158f6d01ce49b40758931143a3e540058f5b01c63e0c15b87df25ba49421a5c315067208ac7b680eb126228744a4893d1f2a002c7ad80e31f060adc120843b24ee09f413d8f7b0d8a28e218ac00b04563db40758931143a252449e8f951eb609041a58f7b062a3eb44fc8fa2862b08ac7b680eb126228747ca800b1eb6038c7c182b706963dec3ef8fc105c248745468cd3127a093c120832f0ec60c5413f87170e361e8c7de88a9115a1c0c376874f0ea21fac3408860862b0c547a08f9500163d6c0718f83056e08ac170834b243a334c075832d018a3e8c546893713ea2444127805b001249cc0c1804d00590d2e18a83bb1e810c561158f6d01ce49b40758931143a24f47ca800b1eb6038c7c182b7049e09041a292dd00c63dec13f871d1f821ea406484871e6908ae073926d01d624dc4fa8a09126228744a480e31f063e54127800b1eb6090418a8fad0892235421f9231043a0d2c18b8f411ef6030437882f91f821af4365872b053e0a6400e82eb07da4b1c3f58fc504563f0a21fc3151f5a03ac4988a1d1292002c7ad824106f60e241c38fcf1ef50c5607380eb1266287c4ac8931143a25247ca800b1eb6038c7c182b7049e090421f843311aa0e8c18a8f35026a3d041a5838b06fa3f047bd875d017e0be21a5c07101da0bac14b4315862a3e8c1a58f7b01c63e0c073843f086623540758931143a2524127800b1eb60904242923f05ea0bac06080ed1e810c560718f8301ce10fc21988d51f2a002c7ad82b701d624c44998a1d143e25244ac83a3062a3dec2488f410716113a248c0e3027e3e0a18ac0e701c6093c1bf8314887f038c073824f087e0ce42488f7b06fa0dfc7a084871e6a0c5618a91d0890f3e540058f5b01c63e0c15b8486862b1da406483230629124621f83391f2a038c7c1800b1eb60adc07589311266287450f894912b20e8c227838b123510fe1a58f7b01d624c450e8949087e113e7e091cb1f4510fe2bb8f9500163d6c0718f83056e0d2c7bd833d01ce49b40758933143e25641d1812f12fa11e441e8931143a263c4a4824f048238247038e050f021cac21f8fbf0f861d6c94787c71f7a0be42488493018603047a0807101da048c22784510442137444a88230f4622643698a270e9a28842c389d11f6e16d4349443f8e56038c7c1834b1ef60cf47ca800b1eb60adc073926d01d624cc50f895912fa0e8c23b8931143a263c3b1843e8aef038c7c1834b1ef60cf47ca800b1eb60adc073926d01d624cc50f8959074625f423b8931143a263c4a4824101760be43ac875d1f821cac21fc7a3112a08ec26e434b9f2a038c7c1800b1eb60adc1a583bb1e8210fc0648f35090f04d40758361074510fe07380e3049e1ea45e683168777039c071824f019e24643d491d086c34a64499434b81ce038c7c1824f06960d2494440e780163d6c7d180e71f2a12042029260820710ec38e92d481db1c9497140eb9f46039e7ca800b1eb6038c7c182b7080a339a071cf9500163d6c96f800b1eb6039c79a803b06c20904071848104aa24d45068987249d038e1b08fa319ce24c44998a1d143e24f44be80e31ef603ac7e280ed08664b3a076c361049e3e8c6738931143a24f40718f7b01d63f1449b89f512223e5407688411f861fac26d83ed02ee49ca076cfa306c2339c4998a1f12fa177c07640e386c2038c081824f00163d6c1208369061e0c4401180cf0dc61dbc1f684871e823f042198f6d06be018c13d40eb81c60d847d18ce7126228744a480eb01ce3cd405f80e30a260d847d18ce7126a283447b800b1eb600ec08183bd025e4a720d0c0d30d4103b67ca91d308fd039e127810301c603b40d08f7b01ce3e8a0d0c0c924a5039e1b080ed24da339c4988a1d1292038c07380eb86ee4a540d040e781d63efc1b080ed24da339c4988a1d01c6093c21f80e71f821d745a88f6d089201c42bb40e7818a0564071810300161d8c1dd83bd01ce048c27887a30e56167638f82e681cf0044073443f81d63efc1b080ed24da339c4988a1d1292038c081824f00163d6c1208f4101824b747b684490c5e1bc47e0872b053e00741f686d50efd0876127920481d70d84076926d19ce24c450e894901c6093c0058f5b04821d6c0d080eb003602ec062821d05f106860058f5b04820ce41ba82f901823d02075c10301d503b607184991ef6002c7ad8fa309023e54202836119ce24c450e89492526040c12081a105ea02ec06080ed1e810d860718f9500163d6c15282bf1eda22ac7de41a181c612647bd8103049e0ce40d0801b018a08767a0835906a23f047b6872b08920a7a0d0c0eb1f4503b60ac80e70022013409184e3087d03ae075804d1e96474c0f78213171903a6074801301d9038e7ca800b1eb64b7c10e80e307a610cc2ce81031f2a06841b08cd524ea0edc4998b41143e25f44c9c23d08ed0d8610e80e307a610cc2408fad02063e54127800b1eb6090415282bf1eda3ef493f8f4106c20ce41b38f7b01824b0c17a899313ea) (ReplayFast.packedGroup 6 0x73433c81f2976f22fc7de4b2f8c26207431c436189ee0d82546c5db02512a2e05491fe951347f450849f9813a0244016451b985e321c6178cd703aa27e466c84d719c62a245db823d19b62cbc274921b04663374087811119a6337c28d88c519ca1d543d384cb0f161cdc8d4451b8d6e058428d4a8999ae07545448a8b0cfe336c0fb81f3008e2a3290ec68303e525ce4b992179442260a902c60d0a5618928fbca2512e11e5e3cb91d0a3b3237c50751d38a86271e51289c70c99474641888350dd93f3e1e184429f8b19e431c4fc38cf61ac27e0ca2b1f7f27fc4db4fbd90e222c27dbc81d11193eb63f9842a9ef70f0c0e1844299af30bc66b8c879ef6321a7c1c82508ce47627bdc23719b62edc670c67f1ee5335e6178cd71ef6199432a865319b628e466c867b0cfe19cc66e8bb719c218340cb8f8319ca23144c74f8389ae338c23681c3104a1aac43784c71f06226c5118a29144a285450789131392213c0f585610c993e0e26b88bb19c53dee66d8f7391961ad27b6c3c503f13d068c98f358f7a4482704c4fd23b5381645e86b49acb06bc31c4d178cda1cdc4274ce787a610aa66ac6170d412f36392875096a3473c0164b4190e62232546c4e9151a019c1194a8d89d2246c2298203005928e627191da941300b4503c205045927e627a91da92eb28544ba4917942a245a4f9c82d10521bb24dfc877111926f62a185a123ed26465068a06931f13c4458869f045d25e643d88790dd9259630b88790fe1258630986389293184c31a40b983060f9205bc0b7002202e24a0c7030ea124f63cb879b0dd924d61e984a6925b0f4c25546858d0a07ca48fc4650885246e274891583aa08ba472c205020a08b2470c99712f1237e5128a2291b30f4c22d48d58d56209c269889a915715342cd48978ae6219e4de88419442268a408c6850c5d1fb650a89be8fbf13d40ea91da8f8f2884513472f937a288448a44d78cfa135a317c1c903e5177e38f88ae8aef07340f9453f900e204437644dd93b624b226cca21123d135e46386b4892707248ed44918416169c35044878cee2182229c205045d09660218258889f16948f5443f927a287447443bb8e5e1cb433143978ede1e8a1b0c87d062b20dc458425384961cbc22940eb8dc61b9c0c483ea81cf0c0c376400591b2094c07580051f06039c7d6833901c63e240058f5b1f2a10d415b92e1126224cc50e8a1f131e25f492184d684a7094c7ca42fd8e061d3a129c0051f060ce40718f8900163d6c1f982b707460d84970422b8e0a1d3a075c0e31f12039c2278fac800b039c7d6833901c63e240058f5b048208ac7e184010dfe1f84075848f1ef60dac1b3836d1e823db47e0806308821c74141893d127e287450f893112c20f3c00288e504b503ae0718f8904563f0c3f0800b1eb610040738fad067209041298f7b01d63db41b883bb1e82030417e894d141a258c47040eb84a63dec0718f8904563f0c3f0800b1eb610040738fad0672090422083cd12ca27d44a1894f062a3d041bc8fc10eba1c7407543158182018c96482fc84a7038c7c4822b1f861f840058f5b0802039c7d6833904820dac1b3836d1e823db47e0844100c61c741e69265050508ae0058f5b062a08ac37786fb1f7e094c1a5c31d24e1094e18a822b01ce3eb419c80e31f12002c7ad8f7b091e0d2c7a083711eda0e5c220894d141a094a1cbc0e71f5a038c7c4848f067210fa129c6bf0d7609044a0896304fa094c1e6434b81ce3eb40718f891ef6123c2438fc100163d6c18a822b0dea3ef437d8fbf0672090407780c1072e0bf496b894d1296215c5068a1f1f2a3f144a08991112e0d2a243c31504561aec0738fad0672038c7c4800b1eb609041b6837306f23dec7b68f41091e110403180c1050612e417e431581ce3eb419c80e31f12002c7ad82410d8a0eec7b68441062a3f041b683791ef63d042478063050624fc50f894b087f4b2c7d1431581c63e240738fad089e0ce40058f5b04820eec7b686c501c63e240738fad08821d747bd836b1e82018c141893f143e2584365831487770d9c1b992951ef508ae0738fad01c63e2411588df01ce3eb419c80e31f12002c7ad824107763f041b6837306f23dec7b68f41091e018c06082fd129a28344a088e504f50eee36380e71f5a0ce40718f8900163d6c120871d1eda0d9c1b88f7b1e82123c06082fd129a28344b1831590ce0f32115c22b1f7e0eec18a8fc08777039c7d6833901c63e240058f5b04820db41b983791ef63db47a083bb0882018c4a6929b05050c561158fbf01ce3eb419c80e31f12002c7ad8315143e24cc4a583bb087e3dea227c4831f4510fe1b38f6d1f2a038c7c4800b1eb60fcc15292e087770904247928e8697039c7d6833901c63e2421a92d31ef6123c26c431584563efc18a87ad1f890c5649f80e71f5a002c7ad83151f7a1c1442b8f9502064ad47b64315927e08ac7df8f9501ce3eb419c80e31f12002c7ad824107e64b4c15f8f7b091e4a3c95e8256845714fc7d180e31f12002c7ad83f901ce3eb42418339048209744988a1d127a252417b87ed1ef63db41b5844125063d02075c283000e0bf2073c0e700163d6c6b280e700163d6c1b788e51ed9039e0718f8900163d6c12080eb1eda0dec1c483871ef63f047a086f1129a283449a80e681d7))) (q (ReplayFast.packedGroup 6 0x92c8f043cf848e0f3a1e6c24707990f4612383d08797091c1e5427f848609fa141c243050509f6121827c85f3091417c42f5848a0bd217dc24505f50bde12282f68a631484298462b8c1a18aa12bc24104ad0976120825c8b9b1aa42e646298c1a18a2312c60d0c49226e355889a844f1ab4113489d8d56227244cc6ab1131228635588a08ba31aa42e845cb8d52172a2e7c6a90b9d096e120825a84ab090412a496f932e25ba4e7c9db139d235e4ed88d6801f2834007490f941a243a476ca0d11d925fe506897e9337287c4cd490d943e2432499ca1f126526be4ff89ae921327fc484494793fe251a4e4ca151391275e50a8a12939728844e549ab944226aa4b5ca2112d5273651289cc932b26544f8499f932a267a482c9d9120923c64ec88f0930327d44c0491193ea24424eaca1d13a9233e50e88ce91ff287447f46cf93c61b3a4eac9dd0d9d274e4f286ce8d27275434949d193a61a4a4e7c9d70d2527364e7869293972744349464d939619324e4c9c90c99235e4e6864c801f235c00753098e360a061218280a60f0724117489f8d56227a8ebc82523ad02e612780b881db092c07646f1848a1bc2953c24b254d24661268918a44b1c4c9125255849e495293ec42124f9485639592148f5309343d44275849209d2139c24904e514de29185368a7b148c29e47f18c2e1fc20c5c619031509be124826e84e30924138426d849209b214ec24b05390a7e125829e861f0934187429b84960a6a14cc24b05310a5e12582968c77184c31d46378c2618da2d4c5270b5114e62918538a60b031c8e2453b8a4614ea2acc5250ab10c5e1268316862309341884313849a0c4a7adc00b1eb53e260718f8887d7093c1f543ed849e0fb21f4c24f07d10f9612783e487cf093c1f351c9849e472266bc1cd0951321e27a8cd692cb13ac64348319062259293fc24b24fd497618c925ca607071c0f84d658bf63592980c67b0d694bfe33e86b4a5fb012c05752fb8a9e198a97cc10f25ef081c27c8230a5eb011405752f38dba1d3a978c1c3088d490e30988192485177e41a85de862b21c418a52ef8cc207ca976c54d0cc54bae207841721594ba62bf8662a5cf188c75e52e587421f62902c66724094b8e2a191fb0ade210642089aaa5c31c243a852df839a07d296cc8670ad94b5e544884ca5ab0414085802ca5a7033410652cf8cbe166a966c1af185d4b2e39c915aa56b21d443986eca5331a7c44849a5942a26927b6c6350ad924964cb89249447213c5078a250d56288c44d4963941a258a1e0c4d7078126f6417881510c1260e43786ab098e209c44d47c78f8e260a4b8c86f098e3db21e0c9711a76146c6a683c117a619c423a8739137a353c43888bd256a327c94c851b1a9a11d435a86b72436194c6a387551162020c7cb850502d234741ce9114937b3534355886f104622ec4278a0f144a288c44d84c7099a34c464f81d5137926de11e8b46878335344b88d3b0782327c3569275117222f46a7886f099a208c44d8a2b13fe26dc950867f24361acc6a385eb0c0a35243c585430b42172a1e0c3c11a9e4b2645e9274a58711ac95cc825109d359639e80810a5615ca66ec6791ac90c5628183148c6b49c44d043c1839235344b88d3b0a36208c93a88b90e7219fc35985eb0c6a2d1c1e083a1137a288c51289f70fb21e343c58d1d1a9218040908755205a03a40998ff2937b21bc355889b11321304265878b0466337468e46358cfe1acc2f5886f0d56486c31a86051a8e226c4de8d488c4f18343134635839213042658233021e3472299c6350a661dfa4d8c52b236125c64b889b1256b08dc5e952ad8a8615c24d8c4d712e235344d8866d1a8e4aae90d92a184722d1a4d8c51b1a9a19fc4d88970a533146c5a383a1078203a406d8feaa52b1f6c5098a1513f526c639c86ad04721ad43598e05168e22e42f586050c0e353c6a48d4710461e2c2a185a10b9626c45128a0f134227dc427857105861f6231cc6770c714a4e1248428905720ac430528d8a5615b2944c975088d237600789d911b9359640e8d64a5071c0c3764fc58c263f1293bc60d031a18a24b8c971193d4946427878b24a2285a4e1c9db138549d633f86b49ee301cc0934f5f9f8e3d7c1548f70a4e328944d8526d8e3e1e82496c87712593d86355882324d925c64b884d71a9925c643b851b24e22f4c4b88a93040e146c11e92750fbe476c1188b470caa074c90d810f0d660a5c6a38d1d02c2057c0418f60a4eb2a4c103823d23b608c45a3865b021e04143508773062525c69388bd308ea19c443b84c109fa13d427c8d4f1a62347441181c304f2111c4b88a25141e08f45a3921b1a8e1cf4427884d117249ce3f9888ca4e319fc3ef84931c0a1acc35a8d31098213e46a785eb1172209468e86ab073a1ce4936c78d0fb2227c932c8df13ed18e63098638a4b3190c3208446a4a71834334819d0ffa1a9431452518fb227f64ff89fca49f1ce442752438a6618d2485c613103a242a91fc4fd092518e640986389acb184c6b24ce5839208b40fb81f3020a33928f2d0d705924792672c1a513f1338e13c844699bf28ac4aac9ff12a933760908d4899b72a244254cd9836206a40164cd783aa081c11a4cd38e6e15c222cc1a70059115e22b866108b1321e41b8bb69297252c94c83a2985f) (q (ReplayFast.packedGroup 6 0x1636306863d0c5616340f589130d86271c50d88c28b1b157c2b489c7141e21322bdc58d0af6198a9d9c7230e42198a9d8c7a107254ebe2fc889697ef22ec5fb53ad8d4617047c48628a7171c149c54d9f9b3a22ec6cf53ab8612095a9d4c70f065609d25b6c823104a2db29d3c7fd0d46336a9d2c52b0c4d32e60e08cb8945f030419f82f493870c1c37648e191c228ba4b6c9c312d94e8e2638f82a743475c9cfd1d9130525ce0e183c5098e209c4b8897308854e7621e8958a73702b40e691fe9a9f353c2c95399a4f20be20dec07d1e5d06de0de8015036d4e5e392829ea72b004c058451789ce145a9c9c66724694e463c6889ea71f0e7c3c687d8a71b033c016538b8e06224a9c4c92b0ba14cee43784cb11354aae0648312a54301ac97a4d4f80964aa2461c55d109920ae270851689d720bc461882b09d6219445888b5102e1c7c4bc4d4d8e3e1c143764d4b89964cea46cc6550ca6137c46c4d49840e24b26a3c82310951d2614282e28e8b1d143a486ec993f1c2c624c7630dd92d1e27788b09057230c4154a958e4a004414e43c1933e24ea002c3c1117249d400247958f321e543764a938e1a14ea1e0c0050cfe2a4c54a8b47245617ac6a581a7035a312426b8e05078235346a792ab1a8e4d6c6a492a1193e07240fb8097270300b49bec205022e08b2950c005168e3124915867f0bd6135c6a68e051a9e4aac6a392a126b71cdc33688230d5616842a1878b0b9626d47df937514561a3444c52ab800a31241e080ad0cfe4aac9ad4d4b800a19fc5a3863712c21c446a580050cfe2d1c31b922b0b0a07ba6a5c53b1aca07ba698c5590cc534ae0ce907e968f352c002867f09ae38146a68d4f0cd2208c62483c126fa2d1c69587fd24a647f4508884710961cdc2338d30968f06346a58669000a19fc35985eb168e327c9558d470e6e3d842a192a19a921814950537d800a19fc9c0937c9a63351c69880ad26e54dfe05681f6968f0f0400281c91a961a8c33f937f03ee2394102807b015a2d1c1168d4701b617ec08b86670a564b8c6a453878cfe07ca9c2c6251f1217129c1c62515132a244235381800a31241e081ef014e4a829bac9a5139215c40df9374a6ff001433f8a93152a06940d58c49005a0f0404b81f6a6fb18bc64f4a1991ae28629bdc1cb01654de6233884aa6ef19742cd537580f607da9b9c1cd03ed4dc64eb89a525d54dbe1c29212a6db014429c536b8a864b429b4c115023600b24cbc071132d4d9e39e92c2a6cb029c0f75363831a01ec0f75361814e07da9afc3e10fe14d7633081f6a6b7327c9acc1c903ed4d5e3b1877ea6ab14a43f9894897a722f418a49b78a0608ba002cc4917a600144db53539f7e28ac44f48978a561a8c44b862699b7336c314535180a214ea9a7c6ab0386209c46b8a2d11314d362e58fc111314d2e33d86b2a6930a3441c8730a68f012c0585345906e140c45b533990464ce29a1c4fd26794d06058933f803a06ca99ec87d116124ae7df892aa4ef1fcc93b533b8f1a227299cc78b11314cde41983d70fe14cd6347889886170c2c2565333814a14d42ca53318ce61ac2252c4a50d414cbe02380b0a65b008c0d9532b8ae6219e4338624a64f074499345dda40617742d452b988da4ae2994c54d0bc54c6e0258538800b00142fc921b1a8d287e0eb8a1e9a7719f446386b0800b2f4c00286070c0a351c6a4866f0a86168426b8d4d0e6e34ec7b08d4b0ce6381435a8d4f1172208c3c585cb136a4b664eb89a5109e07a42b852358a56189c2dd8f89935e27027b0c6a30a564b6431349cf939e28b27a5c6731c0928062e587d3137326e45004d3b831a31240cb81951a962cbc69548418ada21042dd4d1d839e00b2471c23303bf08b41038508800b3d845e98a93152a238c9158d4b0c1a19ac98d81e903be135c6a6846d08e634c46958c49046e327c0ea87df11ca34ec7a580050126027c055802d1a8e0604116822f0222043c26085031a9234746a786a90a861e44411886f139228a445040058fbe34ec0ea88e51f12001418792349e9707547a58093013e00b4101932787aa062a992c7110a754c6e47181e517a5238e5e9922b1a9619ac26b8d4d26364c9490d86b71a8e22e445e8d4f0e6e208c471884ea64b2f4c9158d4b032e3122991ca890c494c6e5e9922b1a9619ac26b8d4d0c1a4c6c0ee921b0d6e351c45c88bd1a9e1cdc3558823109e283c50889c723fa157c3518626a6431e3c2e8531f8b42173298ec6f5238d4c6e0f18bd2a633073c0c553178e560a7a98ac8711165274e46e89d2965f19cc59740e390de226a005c0e3001610a2985c8bd26150d8645e8360a6271c1c29d53118f56172a975d2eb108d4c3e39b8572a61b015c38a8274a61720dc7de52eb8c8e15b296dc871115d4b462d085caa51f107c168845ca5030f4c22b526ba4e2172a92bc0550a7548e63c684d1113d48461428456a3c31e2c2e54f61878231226b2c047009618da512c1d7144301b43314a1f83a200b250ec5bb0b9649c44d445338c2614ca50ac8bb1ec1238e33788e29427092c93548d3848a234a506c6671ac927fe11d92da91a30cf446849f5849e48424f8c41525d50966380825893db093494049e584864b424f1c24d247127761bb925693b7091c4f64801848a20024ecc245251d09ee121827a932f) (ReplayFast.packedGroup 6 0x28ca518c237047228c2a92ca6f046e295aa91d43d14e950dea1b90aeaa43148c29286830b31547e1da851e893f127c350551d8bf64e12a8dc925043d546643b888eaa2f18542929515906e5452a79c2db29e554560e68662aa27075422f55118a562b52a87c45705160a344af88810955543612f8428821304242d285e2a46b150c353866f0a56065c3138f61137649c491a4f639ec650dca8690af05863d72a86d4372141542e14284f308bd18ce319853ca67b13ec99e55098e3e1dac3765461819e1dbca3055079172147a9cfc671273e4ae2a82cd392a0a326a222c671104a070c95c846d141e47dc2225505899a34baa81c0512a031c3495454ff8e4a0b34384827100220a6aa7ec1e5171953ee6f187911bb553e63ba86eca9ef0a1c03c52a182c64a82a7ac06b015d50860279420a9e71c24a78c04f04e153be95e9470a9db1c9414c54eb8576146aa74c03b29a1539e951827aa9cb1c2416e804904e1530616b94c0a9c724e44788084a9c30224a6fc8f11271537610d8623189d536e39282fca44700e491154d98b1e02caa6bc4e70a2953560f28b96a9a700ec05e94d1a76e0972a67c23714a50a4e36f829300595336392829ca99701ac0338392a993330c2958cbea98f08e45be5497a92e331aa62c4cd1b59530e35f83cea9831c94035829ca97f1d6c17c54bd934a4ab2a5dc72b053152e610a84bf01ba52de47d898aa96b1d741a99398a96701c414b54b189aa3712a57cd7f01e62d5aa56c06b053552ae0358296a9531c9414d54a78262017404254a5886e30caa51d2a32911528637f87e10ffd4ede9db80dc852b0a5422e549f899a342aa4ec4d3098e32eaa4dc22501f9526602f9482a92f13146e254958e560a6aa49c48f086a0f32a48c43b04f9523e1aa80c105f1523602f8280a9171d7417c548980c60d7ca41548780d600b2a42c1e90109520e38e827ea903331c11c8c7aa8ff1d749ce547d96022c9c11b8b14a8f7033c3d441918322003a092c067024951e60f28b8aa8ef0304a3ac33f273b4e741d154738e564a9aa38c03b04a951be203840b217551b6a3682bf057a3ebaa36d0bf05923d62a35c2bb05823df20f6c1ed03b151a6067837d0625519e01a91c6a8cb00ec8e354638b0a1e4a9ced39d05f151861c28312a8bf02fc19d82f8a8bb51748328411214551761fd83f9209925ce2328972a8b71e4444e5459904622ec44c54578242321aa00c7eb07d12d1e3729401168e1e82a04c04502ae5022a18c06903da50c2a2ac67710262522a29c54128a31e042f4544f8b161c1c025853ca70b199c9c2544d830203340164d4b90de352aa25c8250e7a2132a24c66d0e6e4dc2a23c78b23c2209c9a954458cf202740d681f0a8871f84962544180961c1c2c5853aa22745cc88987c322e150fe3b4870f06421dfa91ec31f247950f639b8a6ca87750ec2318465178d50ee5fa846919ed2ef6238846708e62ef2425c823109550e6a1b90af21360ac47ae5437a86e0a9415e8f6ea86f3e5c15390dca86b156c3a654338e1a1c4444954198e7230e286cc73719e93d8e7b182bb055e0b1c7a84f63a1b20b041548f62a1b350647a94f8b8ede4aaa7b2cf8b05820aa47b24f8ba1b20a9c7c55431808e02d2a17c43103060fb2a16c6231a2550ae1548256a853004400e81b4a84f0aa4157909ea84b099c40d8428a8470124a10c70f04e1440e881848f090643fa881d1850912440aa0fc37f053109be389826e883b1ff420e496fa7161d3a095c8190256252220ed253033a27144b7841ca83b1dbc188541b812e00b2a0cc2b521252ede5db86531ee5505e01181baa82b1ff496b5413809a06ea4cbc72b132d504633986b4a81f1c8441d540d80aa00b2071c82301c5045e08e81170059502e0289409818a0392a03c0c901c95016125824905c9500e02980570c6d500636f86e50f494ffe38f874d27fb1b4c3d245cb8d16172a9fdc68f0b954fd64a493f512c14fe68ee888ea7ef25844a4818327eb01540d953f385fe0cba425c84b23b222629f8c01101c94fbe2d2802c9fe317f406d8ff08ecf1d9c2d453ed809a014431b52d593ae213a903d3df240d19367df864ca40f4b540e9d3df046608c40e99206a7d7474445a4107820e043401653e9813e024c01653a9809e4ea29f3c0c5024d22ce4bc879791621e5c45953e58daa0f9a9f1c6550cbe16629f0c6e3103d4e8e4c188e127454f7e10181cf045d4c661019318a7bb0bfc199496da4a6067425983c512d94f6e47889eea7b325c43e38982a7af011407253d58b42173a9e9c2ff094d32e60e18cb8a6231fbc1f44d1d83a634728f0c5f90b42150c8f052358bf216849889234a7a308dc66753c1a78242329e7c6050d6d474e0e291d2a79b07142a184cf27754f2e334866d1825263e462898e9bcb37943c78d96a79313b40878232931f1ad43298655131d286650c884e92330cdc48c832ca78f19ec303859aa78b1aa48e953c38cf6181c35c52d78cd24b5c31453c18426466a9dfc6e30efd4ef62d486a0a77703ec9c4d389044d4e16351852b27094ee60968605024525b64b6841aa76f490447b53b58caa1ad20ecc17f03b1286e9c5874d12271b7440f48c380a609d638982748d871cdc50a458d8c1a16344dd89c523fa271c3618a1103d61584426463d81de089a315c0552551))))) (q (q (q (ReplayFast.packedGroup 6 0x57aab14d2b52c51353e300854d0cf6353cac556418e1a1c0c2c953558e6e3682428c9d7134a21449aa856cac7f20dc28088b68e930e943a4563d8c8a272ab1dc605245558e6381874cac6f168453956359036203c49e563390322582b18c8190efa2242b17c285075a0e3ab16c7370bf21f62b15c5ef01f6563a495c5ef01f6089c495958eac53223c446880d23b94b563e98a0113f6191c96a56279f7e2702b12c5a124e22734b11c64525a158860ba85db02d5587e02795b8ac3b458420890b4a8bb5174856913d07fe41b2b0dc29f0aa61cac2f455798dbe1ba441d9578a763092c9d856198dae1b7c3a65617a7661d32552c6df0a4a1b942938aa4ac2b1b64370874e99b719a466d45bd8d1e16f2b09c4c101c558460338122ac1f117c22b883307d558360408fb8ac171cdc4d8560983ca07a4ab1560781063f2ab02c9c913a1580ea198536ac03208c43784cd144557fe2ef896eabfb014c13955fb8b1e1d52afcc823272157de12f8430a85f50bc21455f5818a048aaf9c18307d557c641c883323b957be36c86e70efd575e39b95d6abdb0a5c14c8075077557ae33995e992c24c94a9955e78b0a359429d55e58bde1354ab055e3941e237ca9c55e181aa0c5aaefc55110b14efe36a93be8d130924126832c8b8b22fc44745bf8b7e1a242e255dd84be0cb2aedc8bf2b6545161fd9144abb3168c35055a9918a56a2aebc39f1429436639c90d8a627160c98955d5830612aa6b1cd6304b1574e2ea86a0aba31c3c13955cf8762147aae6c3a729ad572e329865508b5572630285a8ab8f019c05755c5983a14ac60b54f18e260c94a7855c383ca41e2ae0c44907d945d688b91750f6e45f2226c71100a24aa2225c44d0896198a45ac8371169446e88d91810f6e45eaadfc5510b3556f63b48310ab770c1425655b98e2609caadbc3c3085556d62aa85e8ab6721c444755b185fe0e52ad7c54d10b1551e2399546a6471cf4351852b264556b608f802cab5713948f44fcf92ea3f3aad4c4e50a31569e26680e28e93097c3a455a58e1a18aa9bcc82526f1568e16995a180d602ca9f0c6d327c1567e1248426ab3b13bc5db45338cea14caacdd1c928021b54371877f112156663bb95978fe62242acacd6503e1564e39b8739166956463c7958f13721f5aac7c78f27a9563600880130245562e33d860111554a5694a884eab1320e42a99218ab0f13cc940530b8a024c2aac2c7372b0719b4351852b0ffa4e0aac0c8bd1f7955fe2d085432a9955f641288231b7555ee75c8f1b0f6e3c9a9d8c6e1049a1b9c9d855798a4a185433155778c2621c48e7557581be038401653038cf2069c98153238cd24c8aab9c37306de22daab7c36906ce117a1ecc3d92add55c6327865b03e155be0e3818aaadb193c32d81f2a5df194c977556b839601e2ab4c55129ed559e127824b08b9559632c861707d61172a90c55100f1506605495272a4149ae2cd85950e0e4aa2928ce390cc529ce30686a3139529c65388a730059236e39b941890cf1e2c3fa87d90c7e49ac4fb4849a7aa26e43ec47f590464942367c8670ad9023e3fc87f507a2236c367408d811a0004047452d8bf21de429685ba8c8321243208850aac717e439b8896aac3208caafc78b2abb227c7e093d4a6474c8c428555b839a4d82aacc431084e1fac1f65557823247e2aaac1cb013207c2aa8c6b50ca65542aa9c4f923b54ed69da8232aaa321c428288b08ae717e42b9554f8c064ca2aa6c82310de1e2c9a642238d5a16842a1856d134249c44e382230b9915ce351852b0ce2345c39b8a11142e47f490f862703c615caaa5c5a10a862802aa4c67b0c021acaaa3c67103324e9aaa2c2332a871954359554183aa13fc119553f93be09faa9ec6ab11be271c34693eeaa77181435986510caa178c34e822ca8971a8c9d24bc38e721cdc5e1520f88d6512a889d20f22254ebe33393ae912f199c44b4f618cce3d82a96c6712a590a4e1258292a53f1c1494f546b857e51aaa21c3f7288554e64139238839f073c116542b8dea50aaa37c40f28dd4cce33a9332a57319c495c46338e2218ca950c2d3254154de38f82fca83f1caca0f41ed80d207b291ec0c924794f2e33893ca936f07544db4d4989ea352212cc24104b1278e1bf89e2aa6b072451c55338ce618da461c4251185490e33a9242aa6321dc7db483187b620c2a97c78b27f622729f7c823113517962f385e50aaa4fbaa87c3d304ce0994a8748598c2621622eec6a101a217722bcc06d0af2156250ec5a1143954b6412846d109954ae103822caa5307240fb88e513f145fe4659410a19b232440a8892a16343348bf8409082642c28bfd15d233e103485c50cda2fe4334202919eaa4f1b7c36b874eaa4719cc4a450b38a4e1b9429286df0c0a548c2f14f5f8a46149436f86d70cf6181c2c9859501561d3a519cf5f14660b2416090b2aa4b08e453a51b5a36a44b43d891b6aa47044c3d185e0954b1e8c2f44a5f85b209c2526c69f111d292646592750d6e28c430295251ee619ec32984d700321b9436f86d700421d3452f8aa50f42547c28f83b7075e05a45268271053629225a3c8cb09be1462552c6df10e22d1c4574a5f94aa08dca914a5594b21cdc52a4a4d949a08dc52f4a4994661e3c3c58aa494673f1c87b82a7218d28c65188a490476) (q (ReplayFast.packedGroup 6 0x2b6c6ee8ac30e6e150c2d080f6a3a748ac2f592c92afa19e466e91d31a2e4d6c2338db4a3a755f4b388d16958f55f4336855b0c7a20f43aa864108e21cf4b698edd141e249c8fb88df000a2b0cb00935b1b7e36d40e28ce309a635fc1138447113e0ea417f80ef04ee1e041c94ac38d5a36ec8e98ddc8c8319b43568cfb038a5aea2a5c5790c7a5b5435692c9243648acabe8dd715862b1c6d985eb0c0a134c63981c508ce37449a9956103fa1a9c3c585a10c7e19142a4854b01f6227c5138a291396275c4ba886d10d64de4b6484470ff654fa2bcc63d0cf20734a2292d50ab657a40c6866d2ab65b5466e959724ea48ac2f586052db215e45078a11142e49c426c921f000a190439b935b2cc234146df88772c8a56e444488211afe135490cc39d142920861d493f28c8307f400286a70cda342c6ee873d0a8616849b5962b0b9a4ab43c08d8501de01ec1d495b12d5e371406c84b3043d15e631e96d50cf2556c96a922b0c0a17ac336857910465b4c9ad8d048af318f433c92d5039a156cacb96d52ab6511491585eb0c0a5b64353866d19ba59bc6858ddd0c825b4c42885430b421fcc41089b5135a548c90c962b0a5214ec0028d8523f61b441d480d90af25abab6cc63d18f64d6c63a56d78aa6198aacbd2c90c794b5631e81cd288a19e4aad96d519ba4b2490d922b1bae340c2f5860510461ce46e8878b0b424b5431f92d1269a28044da88690eee275cacb965ca5ab340cb36873910ce0e746be800507321e2cb0092d51b7a1ddc43b82ff112256e419756d58cf23374964921b245636a46d085eb0c0a4d6c6d156d38e7a11c442753538f164d4c96856d180aa16529d3c19d274d5b3e6d184b31b7d023e269846b011d5b364378a22ad9726d44d2856e8617257c185802cad931ce496156c7838e06940f856c58f1631d2b60c1970c515afe0cb8da4ac13005c01481b28c7b58240fe921b2d7e30242fc87370cda5b0460896c51816181491586b3181a194429589af0fe618f460091e70eee599c8c58215042616fc7c4944a8c7b14ac33686ad099a21bc9f78a27145228b453989a509ba167c2b685e30c9218f2b62c8230cda1cdc2fc85a10a861e2cb61d1e114024d344da877710d2275cacb8846ad83486c60487370bf221c445e8e0528221adc3298c0d0c0a22bc4d78c0b0f021fcc2d0854311161ddc50056bf846e5822b5dcd0b1a0a208cb5e5609972e19c40e086ad2d7631ec411921b18e65af463a8605245631dc2b9d6090ae55af62fc91e10f1616842a189b5269a1a344e4463b92c218ec33a8792ad772e5c3388871243622f463994110d6e1cdc2fc8c770c0a1a8c29589af18ea1fcc2d0854311161ddc4205639ac722f042388bf0ac7311cc23a8cf2a3bf00d437d825a93bf060c02981ba8a8f177cb1c91df111514b62a385450a5a277ab5cd57502d55ade33f955a8c670154319559b8306566ab5ac6510bc54d76329935c8a17073428555b189e656c2111c52b0445288e4118a2287b306941ec56b387520bfc1c756b18d0606b4b3e569787525a5ab57c16b02ea03bc2f585ccad0b0f4cb4256ad89f65aae70286532b015aa6406935e8f0f0ab4a4c4611876605ca307c24f049a129a297c81d112103de9b585cd0c1e1844296856d0f0e1e0c07b80f90a5d15be2a185ed0add5a9e981802c99c707142678ce2ad4b1c343858948ad4703ec4dcc78f13715a8602681b4a71317cc2a180fb2711274e12f83b3066d14be29789d2ad3f19c4236882514315a762648d84ad370ecc0b55649838a089a9d2c9d7108d19062388640a71313243c79388a643150c99053238bf25922047c6a30cd218340e288250d5a1cf499193672c0228645078a110a8a47dc46f91fd08864fbc9d2886d011d5a66033802ca6cf19b49b349df93be520ab4bc2ff065950ae01a825a87b308241ec52a3a8564a8c9845695814e0ecc0fb82eb05c2072c9cb5693814206ac0f756918dae00b2b47c6f504b95a3632f81f6ad170c142575689971a097c5c556878e020972b42c4f327a55a0e8e785a8ad0301c409156278a56589c9b5567fa7da0392b3ec5351aca4fb4a018058a6d717b49b5554b8e6e552a320c73d0c8159ee2f987d8acf326d42e856778c0e48aab3ac67f0d6526e63ec89b90ba1214639b866d13ae21443238d16935f17e44d7565d88e25972b39d35b1bb1531626994c4ace336a42338dbaacdf36a42388d0aacdb36842388d02acd71ce439b8d02ac4f589c312408f82f2023ab34c52b0c494bae6d9846b1a0533fe5b0846716cd27062a18a18935f1a8c295873725d5226e39c8cfe8c4b19a435186248b7b26ec4e088df135e16f444d52fb90724beab33c70d0a6d4bae33692eaa4d71534301926aaccb02b490056639036203c37656418a9a180433d8d4f0b261c44b208890a70719a49c1566190460804266886f2c024fbc5138a29242e275c423840907ee1252b2fc7f3108d4a362fc928c8d6319ec30086b0ac9b1e4cb26853aa5d718944e091fd243e2844975565d8e721902b2dc4ad2cb31dcc2d456578be247eab2ac9a50ad9594e39b92b8aca319cc4b0564f8cf615343008594a4c71494931564d8e1a0cbab25c47308da3662ac8c5fd073e5642b24c6a30e6e4e947b091fd0c8e284468b564780fe558ab22d52315262242b21c67327da) (ReplayFast.packedGroup 6 0x2de445f88c9170e57e45c2570f840e5c3ab88c67b1c095c3e27c91f0acdb19fc7b8d66d2b31176633f81d5106e140c4db959908a61a6435986630bb23dc2b86c07705355c2e446885f10c21c8495a5709839602648ff5707934a07a4956570591ba2542b81cb292e0308dc58b4817902e5bfe381885ead9b132cb66522fa45e2792b7ec37d2df71c9495356f98b4e1dd434f80d6a9f3185430b86950d2e53e2b7bc7070a79523e3ad948eadeb160c29b56f38cfe1ae2a51c57b0ea945260e6868325f542ee3ad82faa1531c94129c253053a01d43315069a946096a20bc23918e5088e30682228807006c00980b287ff100c1ff841708260fe48344403a29242a485d8403214942a61fd841521514526825904f07fa414220bc3ff20ce100483e43ff882e10441ff9148ade3006c00980aeaddf1bfc20b803f04b55a8e01b96a301115bb606086f1020224144a856eb8036004c14d830104e15ba637a825aace310dcb3856e7854a096ab6fc27f000e0be2687d40b2812165259dd6df178e2cec6878d08a8b73f04a2d4d0f91965b7c5e38c3d046e324ca9d8d0f28224f0c68992351a195b962689446adc7134ca2356e191be49c43c59335044a474ab6fcce11a1154a60e481f72a52057c101822cadbb0484aa0537b83e64dec0f756db83de579c915555f8bde557a855c179033d414eb6d96dd20a60fec85556dd88220fe483556dba17a41fc1ff914a8847108c8e456d9803a008c09353538bde4d4aab0c5ef2ac1546ea8d89c4adab060410656bb8f164cd2b57c24904960b82b51d4df04b15a6e197889123ce21d418b5691a54a09cc3848598acfb033c18b567380d60a7ab38d23711ce523436383ceacdf0bd425c827c84db5744199826cacdb08bc0fb81f300ce011ca26566184925a44139564b809257f63848272861f033c18755958c32184c0dd4d278cf206b4aca43e78fd60f9a262c201038a13141134d23884a57f268fccd92ca1190e32186490ae134664c78d191a4d346e33a967c9a33592c69186691176232c35a93010caa347c51c87371a3621bcb228d18ac975044a48c8cb0009346668c846d288b131c511516189be51128a1c2ab292142d685a90a9229210148a150b5a16a42ec1f99160a16b0fc41fc90b4a66b49c446f9334ac8b13a428c436584f20d92b15c03904360372a32c2bb28c95896031834504fd580684e90af055e4252698c3bb1a61578643888bd111956c64138446ab5b06040d941df8392077cacc559f815a562a671c82508d6338a99ac5d10b9e191c99a553b822254eaaccc1c904650d5e3ae835705ed4f2e06082f4a0e711244cb504d87ca0f9c00e8f6d8dba0a7a690d06d20e6104c82641bf9eda349c45d88232436347c9e58bcb037e3484302922b0ae6348a0dfc66d0bf222ec41186ab2afe150cb5e8d1b26a606fc0e084c123b6325a9e5d21b1a3e22ec33f950f0d6618146904f6d917a4b24702887128224f0c9e586530d6e348c68f88af0bd6181439b852b0f0234849b585431ed9339667282032a51565e33e88c10d691dce3b98312ab1f075c22d5585839a20bcab349798e8e1d044bc556b80360c5aab4c09b2ad1555e45e9550aaab17bcac7520f8cda483a9afc83326bd512e333944aaa5f1a0caaa41cf8406073a918c7732bc10876224837b093208749188316a6eb19b49ba458d8cde1632a87c5ef26b55116124950ea6e319b49b8532b8cce4caa971c5ed25c548d62f7923490bb1d0442e53f385aa0efa9d3c5532aad4c3e4168864a5ab0bfc1d48332a50b186430b83e8a3a7227c323952ea05b1e2c6c84fb599da03ec6824cd5ac962fc42338bf896a31c3c12f877e8c4b1894acc85ba95bf14ac9874adb82623ed2565c61525092b1e39b87d295871b5c374881e9513185c40f49eb849e567a4e0ccdd16f10a1e143956a82330464ad6499b933627aa496c3a10e7240b2435c0810ae11906376888119a918f61ef818a8c531fcc8f3452d873a5a8a07bca890c51023e29680f70c7a24b433f92c90d6655f42f58605011e5614b398de0811f18f433f852d25921acc2f586052db21a9c0fe892d2afa19b407b8737011e1904053886b26b637646da93650a560714269818d289626ec2de892701b2089c00280ef2d3521ae6f08ddd10d64d92047c73713824d6c6ec8acb1b6a2b3c04749c1aafa19b43568de11b76377430681c508d62702496c52d01ee18f433f92c90d66556c2f58605125a1cdc9ad8dd914e74dcc2bb807b031a4eba496cde11a1637742bb873d10d7150c0c68f608af31ff44d7452d81ee18f4356867f2592486c3598dd715922b146e985eb0c0a208c3348dd118e61e2c2d081fd0a5a36cc0e284d31256558444f8d7d01de289c51491fd14e6275c929886910de5b246d08dbd1a060f640539693075a07dc0b5854b8cb6072c5a8452d8d4619a4411955b1a061ce42968da12cda4e9a296d55b1a061e2c2f58ac515924dcc2bb809d012205a40b281a5005a14b44fb87d90fa60e743bb80051afa0c04199452d958a2b2446f9625113e21bc2608dbd12be24b207bc54b0cda15e431e96d50cf24b24915957d0bd61814b6c81fd0d4e2b1c15091d3141e284450b91f711be26ac90f80f726b62b2c6da8acf038a119c269953911aa54f4223889f0d1e21b4435852c81ef49c4abe866d15be))) (q (ReplayFast.packedGroup 6 0x5cd445c86b71a5a22ec45c9411134634b49ab8c531abe356c0cb86052c8e2d3a4d1d7352e66150c696866d26ae22e4b9c8c530e6e17cc2b689a3282247f46af819728955ce645d8d2cae6b34b49ab97312e695cce45c94112e655cd645d8bdcae6734b49ab852b2e7134b645c92752e66135c5ed88b9282235749808d552e6a54ec6ac923518a12d2611e8b4889bb34b426e573389ae5ccaba7c23917195cce65396f3800a3384b995669938e26ecb344d339a6611b45eb5655838a24aab04c6052de54d5e45c86b50ca64b6c43895e1111e1c2c9ab472f846e1cba13ad40304e94abe585823715f134c611b8c4492e34abc69846cf8cce14ac2f685430d9d1f1e413886f12e21f1c45044238fd6108a42fc1cb03ed1d9627394ac8a3b3df47b382a31ea912c6276851c861b0c3425844878c265154409863910be121c291870700aa582441688292b5a1bb495a8764a683011c9a0540d818a47124b6c7fd08ce25b2545c0a915165c240f781c7281920fe4da883f2ca95d367cd8f7506b23cf2ba5d0dd05764342ba4cb691ed143ee869902906a243ea971c52b25c525de1c494ba91172f74629823d169d13764458c42898b25dc26e84c4906b0a64a5d883525b55d1e013802b041a2b2aba2c23d09c95d0e3f995e0ae83020c0cb8896ae7f08e42725415833a5052b9ecb4d047a2f6ab9dc8bb1aad5ce645d8d5ea82b1a94a0a4d2d832a34b2b9bc23718951cbe11d8b0a83d71cbc0f55735969a08f4628573397b608dc6284d2d832e34b2445c199032a313a3b2c76511155cc645c9274a92b0dcca4a408783b6021ab97c48107d95cb633c8948a4930104924567182f259c2501d23714055cae21983ec94bf012452f572980962a4a9edc73f27b6022a904d36924114e060e49693193207dc0f98609012e06949c0550b839a542ab93c3a506595a061b8968087831c0429883c104b15c4eb89944aae4b26dc34f9344ae47043caa057219a3a198a2fac82712ea2724ad8854104ee1cc22e8c5430bea1742b8fc86f113949664ba92589cf73abc75684371cf55c763d887c31e3d18be33f862eae3713e4249571990e64cdab8bc1970c4d5c5602a8a92ae2726ec938936a894b128c25256c18d4a5b02b81c1b11a355c0602280b12dbf006c072565791961ada997d429265d4bfe35380db2cad233646692fead070ebc28e40a1814207d2b36d3b30ea158763b685a8abff1a0497655f98bb61e9a680c8bd1917562c3d344c9991613242658c949917322c26a8d00aba70724b364d238e26348aaddc4d7167554d6127824b08ad5346103887d09fa12b2a15c00700064eee0a29484a53b051494e532b8e3a1d741a996dea36748dc93c92290d8a27927e6cfcd238615a48d946b98cfa1ae2942c505024222dc34d869f0bd2197c11a52818ffa336a64ed28523921fbc3504c99815a47fa48bc1c7034a1a1246cc32d0009157e41186ab18462e8c8bf8671194a18343528197192e326446c8c9b038611b466d87f3119626fc9808c9d1942260c5138a2923fa245c4e486270abe07aa64bc7fd08e6336a46ccc23174645fc65281971046232c7b993010a32236465084e7193a325c99d8a2723fa512a4b9c3d309be4a044b984a6a5cb2074465952311262234386877f90ea1dfa968c73925c91fd62fb87f4a4d3031c07251959c460514705401f803e0094093513d89123b32894c1c9045926e607a89b8a24f2dec1cf8d82a19b449489487ab224d3cb609c81331e59428e41b86629fa31cec5bf4f7b99fe2dea2bed6830d41156637d94d080db15f403685589e771bfca154d259e7605147e84d19839a0724283454b838e152a59fc2292ba506fe2c38bcb09ae34940df8b3f0476001468c8c968b0f3384002453d8e424ecc2c3853d0cee1d52690c7510e9e20bc9344b8780aa5044444965096f32de45c2c68723221eac8c94b79a32a46643e0919c96e305641164b69857a0ac484b4b6390e257fa4f8cd2113e258725acc41321452d2e1fe90b496072c0c1fb840d21492c0e856840122792916016895f2b75290e295932a933700cc37985690c4614c44cd873e902f0724a954647a4e2237c277d2d10c8e2262272c4d7170a13bc5bc8a4309ca2e1c45d84d7170a54d45818b7909de290c26f8b6908da13945c384e116b2130440b8f7b141e475c3f989be94872de440b851892e710a492e8514902f232c5bc44ef96f22914521897316c6205c27795f8902f2de440b8b399196147a40bc817170a433459c8b7109de2e1c4378b4b16f20e9c5ac84cb2a6a1ce458184750ce2288a40bcb7912e629145218816a19b2d2c5bc88cb2b9d2e0e2368d169653150c9dd45c58ca61ad2277cb7116f2263c5948201118a25cc5a58a45148633845db88712bc22c0c26084ef0b8a203c40d81c116b21dec8e8892b25b61e545c14b63970a205e33e88cd219a205440b970a962f13b428a497389ae2e144b98b292a6a5c04581497392e62de45228a4303aa13a4b81966d162e2d8c5bc8b03036e11cc0ca88cb20e95c0e5bc898f2bf322ec5c34973aa6a2c0cb818b6916062d8c5b88b1716f225cc4c78b86aa6b33845bc4f7b91be57e48fb8b7910464fbc99d889f0d2221a45b8971516d25c4c594953509c6081c5818f7b09555c565bc84df22d55c4e8fb8927038a56c41af8226abf3) (q (ReplayFast.packedGroup 6 0x263c5ae458d89ae2bac6708a57179e2ad40e1846d11962aec557882500561ba41f680190d5629bc5ad941126022ba40da8ae31f5a16325e7cce114ae29bc46582372c8a2a0255dcabb22fe2ba255dcabb09ae0fbc30d8ac315d61ff400c802b14de06ec0ce84b320f92ee616e964a96bb29245404b5b8a4606340cb953315d12d5634b866296a71da4a344b4f9bba1e3c6c2445388a6049a5a6c371254d2d262068f3a8eff47fc34192ce8c2302ac308464d8eb6517a187c8c90a3d06fe5ea84c1169206fc27884ed1b1a193445d80e3145225d44eb84e91ade209c6708f7311962f9433281c308da0c3c8eb96c9088635a43f98cef0786224c44695cf284a1dfa326c4ed037e23345ea8d8a837f13b427881bf0c9a2d746708b4e837f06fc26b8ce109da22ec3268b5b169a2faa0dfcb551692193427484ed098206fc5a985ff0cce135c6708d7317be038c03f8a29134a2b7a0dfcb49130628a44eb8827037e2e0c51391fd16aa199c27684d70a561a8cb8b8c5a837f2d244c18a2913ae289c8fe8b5509da2f449b38bcf1772232cae781be97a3338426b8bea979f0724a25818d270d2d568bf864d09da13945aa8ce117d12d5611e8c58969f2fb411e8c5c969b08f462d4b4989c613b43268b551ee619fc5f0823d18a907ae33381eb28952d1615192dc93cf279c5984af99efe18d609f8f3e8b9b03149f893e68adf150c29585a10ade18d42e649e7977208f4618464d93ce13b4278864d2a763dcc6c9867b0ce636346cb923518b9193657c88b927865044a9d89e709d213b426b8f730cca1aac45d8d731b1636446ca81c3104e150c8f0860d0c992be64f384e309d213b457c8d6b104e135c7b98d7b0cf619cc6bb85731af12be626b953b10de279c27484ed09e21e9c57c84f109da1e9c2748d731b2240b47b988cb1e52199433d934f0a86362a57cc4c127de28a451589d71f7e232c9e18af91ae2594c6c34af98f1647846b7846d2301279e67084e309da13c45f08bed2a762f9c26b8f7311962fac33d86b717ca22ec2f5957e8487090c38e89e694734f941394a2d9eae0ab484b491f923e41b40f48f48923f07940f18f8e91c319fc0fb48d785c24e5c175488b842a084c7ed46478f16191a1d5c4c7061f209c470898284470c3c111888b0756524446b891f09ae2d24a9d89a324ea1ad435b86550cca17ac6288a2d037e4be46268c472afe314a516c5eb000a28e457c8b4518a5235e46b891f931e001246bd53b11ae28b448f867f0ce6199432a8b49000a232c9e486b7037e17ac57c8b451ab6357c91a8bdc968b1cdc4d196cd2afe34ca57cc9a31a7e5b946a24a2d923e19fc33984d7169235646ae923517b5247e7b980048757222c111891f0756235e002855d9ee6195451c44fd89fa5aaa1d5c4d70aba00145a4898f1196338435b85eb2e7a11ac236851b17a22f74263851f07320eac36181be8abb2d2426b8005131e232c6708f73169a5044332973d0aba08f44d18bd117ba131c5e7455d93462d145a78af909ca131c355886f1306070c30686a51446289c51688d723fa1574b8b4bcf90de2e8e39b8a22923f5244111888b09ae0014a088b49131e2d3493a8c511346247c5c64b4d904e20946b0488b800a088c18788cb19c2135c4c78d391a6e208ca088d3516922f3c4d185728b0f036c9c242238b0e135c18789a30446326c69b808f19c234c45e742238b0e135c44596f31692268c04788cb19c24f3ca0886b70bd620943368737169a2f5c1118bd8969b209411b89a3123f15cc627488b89ae2d244d18ca7104a00144658ce128222e8c2b98ca48b0f161c2af8c23174608f458f455fa55e08e4650430f861e157c445454790e2151a445c00518a6232c6708bdd11164f3c5a494111ab648d46af488b99c2222a2afc96500090c3e18785871886157c26b8c51046e08f4002891f2e462d324dec8c70cfa26f2512ca251aca02ba2afd13b21f2310c2c389a3000a08dc2af51ad8a8617cc3c593fb28b143e687c913b800a44264659644a1f3310c611823b161600141d794d69f9b06543528c969aaf1ddc8f34c43988600126a1c8511369310e2c388cb1a862be462196451745350e27396829887161cba7472f854a445226ec80f2e310d3e27f95d2861f0c3c26e8587000a1cbc0df89a311964f3c1a78bd7174603ecaf2472f8b0e2e3457c8005069e08e45d1434f919606fc3c68895134613a43ef834f0d6e2f44afc84cb23591376187858709ae2f6a187c30f000a232c26e92e50a3e2f5426b8c4303b61cbc48f4c4391961adc26b8b49037e22544d18605076e05a43c687a72c061d547e644dd800a232c5a484d72822076c35584dd123e070411b8c511886313c41187fd08e6163248fc9a30abe329a187c30f000a0d3e46584e927690c3e0df878d112a268c5a487df09ae0c3c00288cb09d21adcafc91ad2212132c19e834f1a8644ec87c873724fe470a470c8e103860f1448f4d5590660f8422d4d5391be49c43c585f723a5354606d821e96932d240024d3dac7a289a5a4cce1169134b609092f6969300145ea8b48994308ec5c64bd58cf63dca5a4cbd518962d2462597371942263c6ab86ab2a7635444d184d71ee6355432a8673104628e49e48d531a7a06fc30686a50b4207fc43789cf2675268e4d18d2d26ae22e4980973a9347) (ReplayFast.packedGroup 6 0xec2ac4adf8bf22b7a5efc8bb17bd329e01894a695d70e345754a5b9176296a178d5a905e11b3e35186ce8f8f131c3e34287812e0a1a1e0c043078119ae335971688031004a504bd18c322f425a4c2bd169132860ad940a993719acb604c5d8dfa492244cc87f11312a9655282ee98b742cc1774c53864a53ca626c32b2841310e06a96588ee703543b946258d461892611c6ab2d792fb6aad969490cf22ec4334be79176543a56fc66915bd03de33480f697cb19a49914be1917655325efc5ef2afd21262f7884897bb208ca9e4bdb8cda5b4a5ebc0f52b212f5645d956097a3196cab24bcf8d464e4a44cc8332d51174644c8fc10ba11d9639282d70eca53025aed1dd2be22d6e148845e96b321fc9af4af383ce022a578c06b2929001e003800329ce471a1c5c38b28e5252e3ae834112960bda577c33f018252fa575c8a92bf12ba685782b521292b9e5738ae923ca0b141618f6e95d32b9c7b390d1058e4372573cae715d20ab41578f9695d32b9c7be82b522292b9e15582b305623e12397cae70e5e580415582b321412b9e573974b056e0afc86b4ae7a12a424c162909a8e5f0a8c154872e95cb3e7c7cc87ad1f352b8e350865b045d2b461268013004e033c0e9495b854604fc1d1895b24824a6c8e386bb2c492b0609980bd00c6037407e88ff11e52afe1c2947a957b0754b074ab383ca11da53cc2112465299e36a92f294970d043ae848905ed29263cf928493635cc404746e590464e922c6c6690c1a1aa42a1966885df163417786e5149229aa372c58d1362292411c8ae116b22902177c2ef0dca1b7cb568e05117a1e94462c65325b50bbe1778ab9149216364d8883d05de163400c86e500561b7c4628a791566299c55f8ac10ea62af40da8ad12602292a568c2ef1566232c55c4abf931e2ae2559ca81118929e646289b1107a07245598abf0cfe29e255fc8c5247e2ace1778ce115712a464da8a2923592a1e41281c3138d18de4a484250c6d29e63ef957894ab4d0c3308e08918b29f44628acb1505292e3d088bb14a9231652e89b1107a16341778a79118a2a1c53f8f5f146a036c00c802701ca186c372802b0dbe3384ad48a4b036a1e845484a87ae26065c6708a4a918b1e04462878b150d231646295aa9523065c7ee49b189ae26c2523c2c5057e3d4a1d7c3af105526c64d882ef157e19fc5238a8503921f7c91f9578948f292456c49b18b1a26c453a8a591ebe2b9491a875315dd26c652389b115222962557c79109a241124d8ca471362549454249b185de2afc0138021102e5c6c09342ef8b1a135c4d882ef15662a144c78af30f1633844658f732822296433d8aef155e2b92548c23d14e929de34185230a4a164c2ca80ad2a4d296e437933893630bbc2c689b119c222e4a0888bb117212041788a5b260229da4d8c2ef003200ac013802113623384548875314e12a462c682ef1362338400c86e500561b7c54887a115a206d457888cb0f16424410991a295a30bbc565cce10ea52a46177848105e126c617784d71362006430d802b159606d417784d70902163437286df11960bc43d08bd514ab5864568819714b629545484ad1a11a424439b878b15cd26c64658bd50a465864536943d13612b2e67082ee85e3263c1784ab394920bba548c78b238528660e1969e8ea7148c00c802b2a66548c40e81b2888b185429286792a290bbe22292c905de2b44520444585de2b2c52043ad847229aa177c2ef09ae0eb445e8a9115b2148c00c86df0dae008493a93c32822294c5648753016a544439e80831f710eb626b8ad915c222ec2c684d715b22b841d6882310de0bbc2229419039219fc56495790a8617b42d09723269a1e4454e44458b1a135c56c8ae105de2a4400c86e50dbe1b5c0108a531ebe1d3c3d087390f162b2405a80831f8d0eb653e808f14fa29ac45c9275299d0bbe26b8ae314820bbc5298ad90cfe5adc93a88b9011e29f40e492c92af10bbe5718a4109ae2b6424082ef14fa023c45d8ae105e321c4ba342ef89ae2b641778ab308da070c412848115d219c45718a410b1a1aa4372802715d65864564854305e20c5c0878b5b16ba3b7450c42f18b1a2b8c52084d715b219c457482ef156611b45758ac90a8658640e186a905e22a7408783ad16b60e3c13b844516bb22e49da444588da070c412867114321114750848f1dfd2d6e260850515c221bc45d8a2285e32b6455988250b1a1b9436f802106720a7c3d282f095d7135c7af42f18f1e1aa4b0c8ac9220e43dc78e85430be60d444e4967885df2ba45718a410542135c56c84810b1a1b9401386df15d6156c2f9961916b65c8c54e83170f4a1e3c88391b705e20bbc00283b3226a51d4824815f1f8e07a48bb4b5b94fa07045768a9d26162b845acc8bb011d2bb6100938895d72b2426b8ae31ebe2902574cae31482135c56c87371ebe2b22571cacb25922b46529823d14d52b2e2c684d715b22b843c5886f28b2289c37286df0f4204bc3548019004e29ac0ff80e50b42036c3538e2713952ab62598aac95770e2c0934ab5a16a2ad45ac8b02956b42d42048b0294ef29dc578923515cd2abe295866b2e264dac0f196ca913b21bc3c5889c8b1b16345684a8190ee295a537c6790c6d295e1038aca8b1b163443b8ce114ae2b2c5378207046e2a022c6c58d15da)))) (q (q (ReplayFast.packedGroup 6 0x16b23c2ccab1d551e0e3c0849d1cf21a5432b87830bd249fc7518a9b093a39e432b86950f021e0c2f4927f1d460afc2f0816118d2328c34b86590cb6193c3c282d31be61eac7528845116e144c1de81f7065207a470a81451601211624e8e791946195c34a85e90bc249fc75182bf0f0a0b4c6f98161108a0ef41948e15028a2df2422cdf30d321a5c34a865b0c9e144c0fb8ae303d22ed23c2c1610d321a5c32c94b3077e144c48d88b719291e0e6348ca30f0a22bc6f982bd159e22bc6f982bd18d21e1442287811946127473c86970cb222dc28987831d4653b49a28c890f1e32423c1c8af1be60af401a8c691946356c12086f52dd21e0c49848af98d21e1442287811946127473c86970cb252b4a5587251d460afc56788b7268a144c64648458f02328c24e8e790d2e19643278eab115e3444a5687251d46219415f88451a2934463c086970cb222bc6518df3057a2b3e688878f19e11e1624e8e7905aa3a8c3c28a9b8f663aaa3c2c49d1cf20b5475182a11ab60b4c6f980352dd224c437a8c690f02328c12086990d2e1a5432c865b0c9e07dc0f487830a2622dc5718bb48f071c643c086970c2e186432c8b4f116e1e146bf8a9b195a1e0c4ea850329a235b41f68fdd1ae91e163c086590d2e22dc30b86190f0a1e3c5678cc113aa140ca688db507da36fc7eec3c91d293ee63c78ddc995f07a423b4c6998d21e04651849d1cf21a5432b865b0c9e32bc2f485e102c20efc1698df303ee07a43c68be2995f31a43c6878b194635fa655c8b91953193c35a4c6999523a6c3278c6899531e0465186990d2e196c26084ad045e32a42658cab0f1632ba655cca31d32127473c86950cae17a42f0927f02c23a8cb4082bf018a322470a83b1042a3102654c78d1955328e24e8e7906de0dc474d8e33044a127473c869906de3ee41d3865b06e208d432b869506e617a46518fb9074e196c24e8e7906e21a641b782350cb21a5cab98ca9093a39e41b9878b1d4d3ee624e8e7906de3a6c34c86970cb60dc411a8e330cae1a541b985e91d4e1964ab9822519821e2c6634fad9d36196432d8e9508b6120c21a8dac9ebf059c3594f5383d2329a79dcea90cb2193c75188631e53210c59d4f1d9c2a3924ab6821128f1365e7498e1502920adc6ad9471126625641d18339127223c449b89810076127473c8df303d2365c23b80850e4a10cc02d829e811b37cc01a8e93056e356c12882eb011a3a948ef89391e3a23c402d8084811b127473c8725006a356c30995030e063a74380825b126e24e44c088f108fe023441e94349e3b0adc1288255126e24cc4c0895908ee0e8c219833911ad3bfe2ad856926da3a7276ec0351ab60adc12a893911e2127473c87b71c4e3a9c1c58e329c4f017409d80889b2f3a8c7498e1504a2184c6f982eb028e53ac04683310ab615a4b338e9c9a1b15a46864d958f863a926c8c139010935ce74e8d731c29362e2dc8e9c9aef0134aca4d738b723a9224ec49d1ab7101474c449d854a184c6bb893911e2127438086fb0dfe1bd474e8ea51d523a8ca81944f1c2a37cc01d805f028a0224042855b03ce18cc724449d9aee24dc4c486170c32127421984371d2a0fb424084b71d3131a628986b492b70d144ad449d893a38546bb893713020a943098619156611dc72481db2d4112766bb8d5b1d3a24dc4c082a504a235cc74c8c691d2a12742198613156611dc72481db008e28da24ec251054a35dc6ad8e9d1ae624dc74c8c691d2a262430b8619093a0fb26bcc763257531a610a843704ee196432d83c308ba1a5c34c84af1af2392402386130c3230cc63581b5015a14ac6344d87808e56526bcc619031a086caac8c5e834707941088623034535ce6bb8d5b1d3a010c49c88f1054a362c6f94d5b9276265449c88f1054a184c30c8d791c2a00ec6c38d911be6017c0a28d5b010a35cc7244d918c26513c751871b1b223a7c6c9855b0e7e1f2c3e088431d563a944448ea89b27184c29c4d918c26161429c4d8d8b0a4c6a6c5c05f2775361e02580551be6392402f81451ab535ee2ad85389af324ec4ca893911e20a9430980511af63a7c6bc8ea3289e5bdc6f9855b006a017c0f4808a9af7014430993131d46113429c871b1d52156c421873e9af3184ca8187c11d4935de1528257054a184c38086fb1d3a3a94a8194711c2935ce0ed81b49ae3011430a8619018a5a626b7ce5303ce38026b5ce5103ce37fa6b4ce4b03ce37d26b0c64f0d41356e15380350816079ca7196e69ab359c44744d458b9234fea448945120a040269cc7931a462522659c26b08512d9636886d30f452d2e2d98f0c824700840138122960701fc39b8199275d2bc634a85e0953b033c09149f1a0022bc4802440d93e22a74a37904f081a41f2551caa3160642d2578c5af1ffd2ad66318b65047232ca551cb4b15692a863d1839724592a7e382881e953b27c4a3784050812414225cc27b09722762250c75d06a6526425c82f8893f128424f4a6585a62bc2527c83324dd28de0c181b48163299417785230032008426b8e05117a4b2455195490ce6151c35b8a4f153e2a8430287370a5628dc058807f1f71299662d8a37153a293c11e8a64953b338454e4d33953a0e7c520430986120972698c479096e10ccb974abb818a056c2ed8071157533be1ac96ec8ab3) (q (ReplayFast.packedGroup 6 0x18641f5808b04de3a5c70a8e951d3200cc0468e650cb2196c1f8845d0de637cc02482cf04d909be0468e650cb2196c027845d15e60b44afe408b8c2e18641f58e951d3209bc30b861907d63a5445b8e151d2e27bc6f9808d1cca013c0198e930586022cafe83b681173a640198e9313de37cc0468e6515e60b4473c8437029e022a579c0331d26023473293a911863a92567c6130cae193c933859893df00cc749808d1cca4ea475289e99772230e3e18ea2916f185c30c83eb1d2a3a64019808d1cca036445b8df3009209b41678e791d2e10dc1f88e991b0e392410d8c5e916f185c30c83eb1d2a3a6413786f380f63a640468e650cb6193c74b86f31c9207d410d81e717211bce30986190cb6193c23fc05303ee06e21dbcea300f6023473286570c9e4a9474e85990ad233d2137c3f11d2d022e0468e650c26186432d864f07e234a45af826126c206e45f781e71c9100ce0468e650c2e18641db8df300660c9470a8e9901160b341d9825f1cf23a5c13783eb17a23a541f88437028a2d7a137c3b71be60234732808b059a39e402f82db1d4600cc12f82a1064a385401883271d4a1a6434b86170c261864257814507d210cc984894511e216e40448e9d0ab649ea045c08d1cca00cc193869711223a5c1db8df3011a399401983251c2a00c474c865b0c9e348c72481f5080e086c0f38b912d12108415882c91d2a39e475190ab24fe244471988f9026211fa019c3b71be6023473286990d2e196c327808b11861c4c724803304e253c413780111d323854210821b1d2a12bc74b81f503ce2e2c5ca82b10592120c73c8ea3172e3a6ca7f84e7299900ce1db8df3011a399404588c31c9200cc15082cd05b639e474b8ea300be1c6c3798e9d0ad22bcc4749237050210cc21b927d1d291bce02f808d1cca230c72480330c2649ec986855b07de10845798d591d29022e1db808d1cca184c32c864f1d5222dc4cd82a1059a0b6c73c8e971d46218c379884324ce3a8c38d8df300be023473286570c9e3a742cc80370ad21cfc4f489ef246e23c4140808b08ca10dc6d58a9b883e3a524cdc08d1cca014c7548df30cae1964327924b04e23a7474b87091d46218c2cc88430592343245bce97076e37cc7248033011a3994309865b0c9e079c0fa88b705420b3416d8e791d46017c38d86f31086266c74e927b0ab64f6a45bc3b71be6079c0468e650d2e1a5430986570cb2492c74e8623178a0ac41648e791d4653fc93f83732ae63a9c2f48c1d0f1630621dbc3b700ce0234732804905b20574057956d011a399416c8697116d0ede0468e6505b21a5c1db88b79a4622dc52f870f112122de0468e650c260c9419392671ae50ede74b808d1cca012416c82490d321a5430a86130c32196432d8e49076e0c941938e1501ae3a64752821b005a01ac73c88af2b72108422e8e95086e30cc1598ea3289e362a457c69711210ede7248e97011a399402482d90c2619643278a5f29ca492c3898ea31d3a3aa443186231086344c1598e792ada0eda422c6130c3206d23c3c71b2c491e161098e98893b012ca80447f817a58aa226c3470f0d100638f8782811b023474b43bd8c263bfa1dbc6150c32092c035802d0d321a5495080af02ba035a046c251093a39e41258d5b076e3a4c15b83bd0e4a100449b89331302256422683a3067211fc719834d06923a9c74d8783065e001428d87651be6365c0f4808c8f07185c30a8703189111fe39280ed254e10cc16b847703d237ca226ce9304961134719814f029237cc6b88e14889b04bc09a813b028638546f98e9f008a01ac16b94d888030edc74982b71ab6095412b84010df63a921dec3b71d263a8c6ca83b71d260adc6ad8ea30dea095c4998959093a39e412583bd1be610042268d711c6604fc1d187b70f9a0ce41a48ea71d563a6c3958d78889b0edc74982b71ab63a6437a8257127223ec24e8e790496094430a86191c2a0cb40a4821529d62c2c06e80bb27d11006309804300763a74a818e14877b3a8c1db8e93056e0944309807b05d6146c76e832d0ad2540c74e43b79ab6127473c824b0c2e18541db8ea70e5629946f98035057a0ef43b186ed0dde1c0c385825b1d463aa449b8843130207a423f43bd893a39e41db8ea714ca37cc15e80351946356c12a89371302100416a83bd29d9100624e8e79076e3a9c5328df3006a0af474c8d5b04aa24e447d88f10f0a24dc95889891302185c30c8ea30f063a742268ea9108610046988e948f0b3a6470a942b25391136309844c8f07127473c83b71d4e29946f982bd1d4a15a42dc85af1c2a3a7c55d8e3300ba04e4b5144c98ec61e921dec433195d0ede651849d1cf20edc1de84c924fe3a8c2d687b51d3d16b60b083be89930ef41db87830f02328c24e8e790d2a195c71985e909923a8c39294ad1be60af47da44c98cae1a543c085e91c660ef41db878319460afc7da43bd876e1e0c1108ca31d32356c24e8e7905420b4c16a8df31d4600d4b7489390f6a1eac47d88f11d3e3a941de8e3300ba07a46c843bd82c20ef4b40832901764a7470a43b78f0a1e0c110878119463a646ad849d1cf21a6434b86590cb6193c2898e9b116e12b41128e3324fe3a8c15f84c905a60edc6f981f72d0207a40628e15042a051457a44c98442196432d94b3099210cc22d8cf1099a) (ReplayFast.packedGroup 6 0x99420f8725129a37dc3a789910fc20ede41e87fe861f1fcc311864f0cb606340fa80bf07de184c215830f0436234461d8b9b076e37ec771814704ca159cb1543b78c260b0c6b782ab08d237c42248c6a861f193c32d81f50c263b4c6ff8d6b05862f12046c6fd000202fc1f782490092539416e808d064e10041878623076e16c40d18ef51dda0994afd894d107a264440241a38c4600f400080bf0c26086c1de899f18ba156c23b962b11ee23cc487927904ca068c7714477987604bc1cd80b3299631621dec0bf11fa29e21dbc7f30cb2193c2d88eb72bf6231c430430f8492023420094e5064e0b7437e8521000202fc12285b1061e3aec7588e4b1d6e1d7420f858f1d5a250424487e10e2e4a5c17d430f85ba1fcc00080bf048a0c3c3ae8265129a0edc7288eed083e163c76089410fc21c5c4f043b7800202fc132894f131225344bf82dd00920fbc12486170c320edc20f8e4f1cae163cafd8941107a1c9472382ab1a610ede00080bf01b21a6434a86150c32196432d83b70e4a01aca5694c1005a116c1c380d6876f09944a6929b12a61d741a08245076e1b1c3f08ebf1cfa3b1c155858f273a09fc097805b01650ede4f082430e2e3a1c2c78940861f092420082dd00021a6434b86590cb6193c72e8ee31e2e3bd420f858f128257ec2578ecd0e4a2184244845d1d1a232421b8dac84cb0d04a4542478ab61d42046d4e505ba012406c8333048e16e400086990d2e184c32c865b1de2396c770841f095e0234765845d1d16122421b8db10a5616c46d7858f1e29091e327818d0b7216c478a81690b1e4dec05b41b98b72396a046c2dd0e12092432c865b0e4a52b4a6094f90712116a045c709179900060dc8247011a399404580010d2e10941958890848f023473280010372013c30986190cb6193c12381f70369091e123808d1cca022c00094e5059e0992123c08d1cca022c0008e97084a11e44cd4033886e34ba000c001011600cc749808d1cca092434b82471d4a001412f826b1122223c21083b711864a7c39294f8848f0234732800103720cac00240019c92023473281b90116184c32d864f1d2e00042108ea9048e0c3c74e86230dfa0ef41958c4d08ee07d45ec4477854206e404583ef00663a4c0468e65049235c4a7282cf1c663a8c73c88430f0e280c40243bd811a39940458001084222ba187c08d1cca09be309926680033924000824783ca3a5a000c26f0542091c7248e9502f23a5c04583ef061e39e421b847712f625f491b88e7121a0f3c85586c700020a02187c26f048e06e40468e650cb6193c16782d11be607d45678ea3077a2e62137c2471c923a5c019956d03ca2e2c187826f08d62e72137ce491d2a091c74c808b07de10ac25f8987121e3a5c0f290ab008200cc749956d17160b143098b9b12fe147c45c87f302f209bc47383cf0fc611ec351938284df022c12383ef1d32261425f42478f0a39220dcc247037200cc7498e970f0609bc1558e790eca1452137c2470c261e0ca278e9d1d2e09bc0dc8e1501163a640468e650d321a5c32c865b108a392410d8c3b0c463aa42108e95095e30d424187891d3521160468e6500663a6470a824704de3a5c3c181b90116196432d841f1d2a145410a87898eca39e422e94a48f073a5c137808d1cca022c0198e931d460b143c184251e751e0e0198e931d2e3a8c162826f1e3911e60198e93011a3994a72851b058a3a8a137c2471d323854045808d1cca1964327825f059e0b7474b8ea304ca392410d826f08423aa4431884318a109be73c8e970cb2196c74a845d086e3112132cea31cf23a5c0468e650cb2196c3278425083e3aa44318e9508ba210c21b8d36848f022c0468e650cb6193c123826513de07dc42242479c2a37cc01880331d26051c045808d1cca09bc1998e97058627bc212841f1d523a5479d80331d260b0c0468e6504d60fbc1248783107a100475388b71cf21c940468e650492100475380331d260b0c3c1883d0fc2185c30a86130dda1d643a892670ab63a7429086fd048e23a44bd808908f2016c21994cc848f091c4738a1313aa0224478895d0f120e8a4f7cdf300663a4c74b82c31d323854045808d1cca196c3278e4903ea086c4f4c1e72d1122de0198e93116e48dc22648b780be00cc74982c307de023473288e912f6021423c81e7086e2a6c724478380663a4ca9b8f791d4e39e4226834725811bce2268347055a4b0223fc1e32d1109be0198e930a360b0c74b41b98116023473281b904d200120dcc6130c3206e40da826e876f3a5c74a80331d26196432d8e7908ba0aac21b8cfa84df06e474c8e151c92086ca6a8e9683733a6470a81b91c92086c0198e930116023473282490c26196c3278e9703ea001463b833304be09ac61b82c505563a8c73c944f0e4a3a743c186231d4e1d3c75488570f763aaa0dcc0331d263a6470a808b011a399412486990d2e1a5430a8619083e12bc74b8fad000a097c1368149042a2c5461b89f9058a0aac06b8ea31cf20e1cb7d408b811a399430986190cb6193c045847f0c26186402481ba81173a6430c86170d2e1a6404584af07d212b426f81b91c2a3a5c7248407043631820dcc0331d26023473293a91d4a27a40468e65009e3a5c30986191be609b40dc8e4903ce101c5f8426d8cb6193c0fb408b8c2e))) (q (ReplayFast.packedGroup 6 0x13ac12580bf0c2e18547718e751e3e0edc392893124f211ec3ac875b0dda1c0c793447b85f60be4240833d09c10a763db8ef483731bfc12e408d81da06e4392808d08f63972046c3ef11a20a7424084e1011a1edc76444e18c2e1864270429d843600e405f82ed07de1a6434b84b50d7e234c4c38985131612bc1e9833906820cfc920927911f6390c17d962b29661af40a3825d1c1e0b3c73a41b98d3203b417683ef0d2e06e414e8481095e0f4c469833906820cfc14f80711c850a761f788d10c2e186414e834109c33b34ae08f04853b086c1f788d1007202fc176839901b202347668ec304ca254447d962b131a051c71b8df7070e3104461832c811b0fbc46880bf05da185c309861907da112476b8f0504ca25344a8924111f60edcb1587b71cda051c78084211c02499c783808d1df506e607680bf0c2e18647268e5d0682099493c8957053a0fb40dc8449090a394a14ec0ed1c9a0bb434c8697095a0f4c14e84e1053e0a6403882a1152e38b214ec0ed1c9a0f4c17686990d2e12b41cc80d9000a236412f8299053a393c1c3806b1c5a37bc1618a96837302fc72e8265129a49040768e4d05da0fbc3098e4f076e1edc7228e5908420b4472f81b90066513c72a40ed817e0bb41f786990d2e0f0c0768489095e1afc2b38e5d24be09922b3c0ed091202fc1f78567130a48ea35fc0bf05da0e6406c83ef0436311c196825f186a234c1cd962b296e12d21e7c989247503b67288765007602fc12283ef02f223f40768265129a2544920896304aa097415082bb05461afc36083cf11ba10cc02d8e7f299a3b7a076c8fd0eca03b401d80bf07de243c247c2a31cfd03b647e80ed091e3b5c47e8765007602fc1f78ee3121a243e1de9470921b0e2439582a1057252b46fd48fd8eca00ec05f83ef076e0ef61de893891931cac1c4829e916f092c7828f030e561e2630b8615193d1d967358ed301da123c1e182ed0732036430b86150cb6193c12487650f1222dc2158ee91dea1c4c1c4872b0dda230c3b181f51ad60ccc5e548c3859e52b245bc3c3067e092430b861508563bd471d87130e560e2c37682d10ec6218677787c31de11e2676980bf07de1e2419d8e47007229e40f2821111ee243c85547899da60f0c32c865b08ba1d947408789086e0bb41cc80d91ca20ccc1088c448f1310dc12483ef0c2e18543878ef50ec61bb438b8789127e473421e945f0d960f3c0bc8e50908b499c74247e38e3a09f23c4c2ab086e09f23b2c0bf04ca254447d87648f0b1f0c7704783855e39c2275c78304c903b60768e4f017e00e42758179007202fc1f783d10d960bec3c1c3bd12a103b605f83ef01da159c47987659ca200e453c46c78e561bb22b3d27911ce0bec17a8a2f0d960cec1e683d1086605e471689971c8d03b60768ef489d7259c1dec8fb14f103b605f834104ca253493c895709d603b472843b780760adc12a40ed92c6490405f824507de00e40bc89db07a210cc21b84350d7e1b3412e800f00b603b415083b681db2a5c1de8e2f1cc639b41c380ec89d71edc777447b8f6e39621dec3b705a23a021dbd4cd1d0106e632d864f03ea06e47078def0682234a0dcc14705862efc4a581e71cb9021e00086990d2e196432d808d0066021c16d82d104be06e4947841f1d6212bc7568e7b091234ba043c033011a1fcc01e8001017e1c24124808708020edc138851b00a60ef423d86231bde393c72e82b10eba391ca7f833905f2254447d929d1ca111ee327865b03ea184c5ec847b1bf6078c727447b8c9e196c0fa861317b21a6430a865908d211d469a8d5d000a13ac4b9891b10c2144c6af8d41194a13346b743bd8c9e196c0fa86131d5e392c6b49244876f092420086fd0a4202fc1f78709048a0c9c7588ebb0eba06e420f8ead09121f8417d894d1322278438b83b70e9d06e67578eb10c26196c32781f51c9635a4311821b1735021e0468087011a196c32783bd03ea06e431185b90c263bc4770821b03ce2e6a1dec001017e0fbc3848249083e16e47788ee11d9612241de87250e3e3a2c79382b109410ef63f080010c2e185437694f90eb20bec4a6896329260f34a218f03086625dc745430f8b723b82019c0330fe622ba043c5b91c1900ce000808d0dfa148405f82490c26196c3278401010e0a84168825f061e00cc0c6862303ea07945ec403385a20a8400080bf00661d741328953077a37bc6f8841f04861f846fb43bd817e051c23c403384be0b4400086990d2e196432d8e5d1dea3a34947841f095e3b342448032861f37ec77184a11cfd021e12484010002023437e803d0a4202fc1f78709048a184c30c830f077a37ec7278ed31dc6051c029841f0eba099475f894d09121f844b188ed13c20f4438b80090ea2156c04381b4877b0234000824908020c3c05f83bd08ee051c23d841f08f2397223dc08d04921004000830f077a11dc0a386fd0a4202fc34c8697095e1c2412486170c2a196432d84791dea3b3424487e108f61d64376872508ba3a3421b8cf888f711e412282fb273a51d44a683390676390c4f08e8d0e2e4a9a23cc34128fd11de00080bf07de1a6434b8e0f1bde37fc1a0875d04ca107c9ce894d095e37dc09a896309121f846f69493258a33ac70083871be10ef612484010dfa02fc1f7870905860aac7078def1be2) (q (ReplayFast.packedGroup 6 0x196432d845f09c200cc00083ef0a360c841348567076e3c043e18f02876f146c12686150c3210ec1a18ce9076e0c0436445678c2e186432c865b08be0fb473e8e811d0610d42418cf889c30aac1628e88876f09fc49f8943246e23d44c0895705c610ec1d1899318650b8e7748e53244638f2076c03300021dbc126839901b218640c78431066e068c3c487170e560b8c39783b72ab203b427043b7884e00cc00083ef09020f4c24c8567076e39ac7228e631cda086c21d8c328acf24c449b9237131213ac28a8ee909ce394a28ac343228513ae7408e4709cf086c25a44e1873200cc000824d0ede10c40d1818f01b20cdc3c4872b0e5e0b8c38b839107de186455f9559086613841db8931127248dc47d84e72c4a2634740821b1c8d139e1db893713022acc71644e19cd639147178e6304360d1461840ed8cb2196c076448f9d120ef63e18e8a853b396c2dc8e54831f00cc000876f049a0e642138431031e0f4c4f1808d0347185c30a8d4c831f185c30c86590cb650741f680ed86fe0e0c22f408d85c61cbc28d4087a57a52fa019c1a301da093c04686590c9e021c72880330842397c457840110c639641628843031e097c59d418f842a3142019ce51034600cc04680bf05da0e6406c83ef1c8a10c419683b7134624c473092791112396c85d8aef090a38b45758e52810f03640d180ed011a0bb41cc83ef010e10c4196829d13460edc498893724f226240c78ef9077a222477843bd817e1934a5f8aef067a0ef20c7c21b097d021e06c81a301da093c04682ed0732185c30a86130842021c12f826b06661d8c20086ed0e56063c10d847b1e423a241558c3b0c46499c785447b858a55b4a3c418f8c9e196443186131dee09bc7778eeb10860b14a16408781da10840d18033011a0bb430986590c9e063c77b826f1dd6188c04388631dde210c6ae418f849e02fc176824507321a5c23c818f111911e628a8004831f184c10d8c4f14c600e41cc80d90d321a5430a861915d60524ab680d72c562c2c5c688f702d6063c02486c9001d0a7606c82ed073239ac196821b2ada53f20d1ce4f007203b47278033049e0234176839901b20fbc30b861503460cb413583330ec6100476986ed1dbe234410d872b0f9a3b5c73f8ee715d60abc71c898d236623ca0d1c0ed0346393c3098ed31cd2086c2108c4f24ce13820d1c033011a0a7472789a300760fbc7698ee711a2086c76b8aeb1c72068c4c6429d80760944076824f011a02fc176839901b20fbc19884011c9e0a7476f43bd9dd23a048398e3a872300ec01c8e4484fb0b14734403381da093c04680331cae09f420087cf1cb109f672b85b31cb500ce13e803304363bb43e48ef0806709f40198eed0b663bc2019c2ed04fa03b41f7861307220ef4210926708ee3c4c78c80331e1111de2d88b4a877b00e405f8613077a05342d885b32c5639cc7868f1b11ee513c9208e0d057209521dec6131e263c5473785590b72051c784944f1c0d0e461f788d101b20bb41cc827d066603b41c883bd1dc216cc76d43bd8e6603b4046878107320b14218851b05c60bac03583bd116e16cc77e43bd889223221c8c7330c26313c32b86590c9e108493388630b2613846288c4b108614ac788427d81da093c04680bf07de1964327840104fa3bb4789821b0722108476d88631e320b144218c5104be30f21c8c0391cde0a761de968e84fb03b4127808d080209f410d829c84fb093c200827d053b1f3c777427d817e00e40a680dd034723e44c483ef097d03b604680ed05da0e6406c8e4d1d82086c0d18ec704fa0e44196824905390e46530829d88021f3c764427d9d8e16cc76541a381da0fbc726808d1d822344761821b007202fc176839901b20524b1588f711e649e40d18ecb06662bbc4d18e3715d63b3a0d1c2ed0732068c764840104920cb4af741a3a53649041f781a32d1e399a0d1c7630c2e1854124870f16a21bb43958e7d06760abc3c38c31071a38da046c0ed017e0234766848f1c99023623d808d017e0bb41cc83ef0c2610841c8825f04d20a7413e8e4f1dc639fc7728265129a4a6c2268dfb0346499c76c427d811a11ec14e839104be0fbc30b861904fa397474688d104360cec1558f0511a630c42738c3684fb023423d842105da184c3db827d1d1e3a24019884484fb023423d829d068202fc13287b7129a4a6c1c8826904be108417683ef0c2e186438e82ab089a09f423c9483086604bc0a6805b07da12044698e5f1cb211dca6c8e56853b108405f82ed0c263a0477a8ef71da60aac14e84a11dde37fc019944f1dd50e4623d808d017e0e447408ef51da60aac14e851b09423bbc16e8dfe8723023405f83ef072239747278e4706821d74155814927390e4630b861911a2086c1c88e8d1e0a0cec469800509ce31021c8c21b05da0e6430b8619068231041c888d3000a139e24084e707d9138677286231db111ee05f847b1c8a39d4247c03909d511ee04683ef01da11ec05f8ecd1cfa399c13282a329dd11ee01d847b12620edc247825488f702fc30b8619246e49e41328ee31d1a0adc19d945f05ea1b14240972b04f902360468e5101da023476083ef08f6138405f8ef51da639ac13292bd076d13862108ef688f702341768613053a11ec777803324ce3baa23dc0ed011a0a7401c80bf07de) (ReplayFast.packedGroup 6 0x4ef246cc7090e9d231646286b491a701fc64748c98b0618ca45bc8f1194d049e0338129024e081498396f08f130eeca5647878f4e2d946a7451381ea55521dac787074e0ed41d88ce1131e0e644f387890982144c45b8bc9119a4c0435b88c9167522deadd89e726021adc2f588d3116e2cf2469c23d187e236c50a48c98bd62f0c50a48b796621b0c59a4787876a0ec43c348b3802a50023c3cce10f0d21ee36e8b428faf27dc3eb4879894e4c44256484585320a6c41b958e8fc7014caf986d504e51e2646585188f0f1e1c3c48ba08f0f1e1c3c48af68f0f08ec3c347898f1208ec11b8b088f132c7411e8c208f0f08e45c5478587a60a3c22b47838f060af416190a08f07445415c90ae8ee719fc9ac4765839207c2364d2650fa51b1e9b18ade8d8b1cdc2ff87d8862706dc51b842886230c4c3b9831104161a82360c6610ca605a40fb44e389c6146235fd52324ae594235ec38500ce176c0af86148c9b1084adc4615819e049a2b3cbc119f611b4684443f810a10fca4c455f8dea0b048e3451b8eba0d4c17c44eb900e1fc2273c15927cd138638482db0e9d12f617787a511661e8225ac37d02d5123e43c887b127a4faa23bc477174d120e20695f3154511fe33993f488f7004499f4479846e08e457e4477847a2c8a0fac1f51ed110ee146845e886b06740ca8c0c879f004c99643bd847a2d9a1dbd47d047a0e4611c8bac864345948b387ab22d10c3e0cc8c7685c71c1c3828948853b0054059427d87ea41fa0fac1f521cd099e952894883eb0b0484b41a3836e34aa0c7c039044a084456040ed8cb2196c22d403381da32a4019818e81db0fbc01981f501da068c13e87b10f92099c78b427d8722184c7788e5b1e4e086c3de8f15046a3c34380830884e30d1c3f142678c2616e478782358e0e5bd20fac03303ea03b413841f5806603b473a818f0f7639da0c7c889086100ce0c7825f0d3203640fa80ed006600041cc86570cb2196c13e82350e622d4c1679571045a05240b58267163d09f60fa81a381da0e64b8e957a831f07d40c780ed006600041cc851b0642068cabd426782d6157a0d1c1a303eb07d4137818f01da099c14e847704360b8c786830f05ba09f2187ce0d2ae227a4770427d8c2630ec2dc852b1e2a163c61c42679de21ec477a41f5806650fc000418f80660004150818f05560ab4133827d064207d213ec18f05460aac7344267831e0aac0768ee30f623b820fad4231bf5063e0c781f51d1603b43d88e8c83eb07d40c78e47054200cc00086130642492c4d18e851d22222474094dd1d1d07d60c78e63056e39fa0c7c0ed0066000430981f504ce1c940c7827d056e0ae46fd944f1dc20b8e3d885b91e1d09f6392818f04e339d43d88e72831f093430b8615031d099e0fa826704fa39c2133c2b705763b7a0fac033000207d411a82a1049a099c17187132dd609c4706826f0b72380a171c235115d09c630a86190092521a133c235058609bc1878ed8846b093430b86150ed21c3c37641f58e4a07d416182c71dbd07d639281f51c160b146fd41f58e4a1b44150803300020124138832103ea3c6c1628ee083eb1c940d1c0ed2e39063e3b4928281db063c0768e4e831f03b4769818f043607d40198001049a0e64a3080d9157e0cdc20080ed0722120411a81a305c60fbc25e8267130d0b8e151878283470fbc0d18e6304aa0f3c49b42358e561e2421841a385420e2c1db418f846a086c0d182e303ea00cc000839901b20ef419b818e877b093420084310f121cac1dbce6305763a22171c1f5072203b41f78e39131a23dc133d24128e239a20d1c0ed03ea0e440198001049a1dbc0d182a307de0954499895904ce38e20d1ce2f131a23dc94d81a31ce20a06157878683471a5c20081a31121099e1a28a96846b03b476941f581da07d40198001073211e4126876f046a3b7c190878483eb00cc000824d0ede08d40768edf1c9e185c30a86190cb6193c1c18ed30436099c12f826b04d21bb43958e7f055e30c41a28e39019e00b40338dfb03ea11fa133c3830ede093430b861528c250746208e3909320d142158e7f0e261b1a11ac6170c2a1c7c38486ec81db03b401980010ede093430b8615046a1cac1bf86ed04ce09ac389941f19ce507211ac0ed006600043b7824d0c2e185411a86ed04ce09ac38484e10a3508d6076803300020fbc38f823509020a047408e471d1213ac10d8039131623ec4c68e3128c20c841de4281846a120438f84e10e2e03b401980010ede0fbc30a828128c2146c17183b7043612d4002898722c24a6c62285152c4a10dc71e84991c6d0ede5a8886085c738b409a9625068a4b02140c4e10066000412683ef0c2a1864190825f04d20c1417f802d00b60a0403382e3042210d2171c64f0cb607d432c8c3117160d0c6b7849908ba30cc21b8e4d03ce37da140c481086a2184273821b130e262c618929b11f60d0c14082e3086612641db42358e3e1384076803300022afc11a8383283a0c8412f848f086a218410d8c31068a11ec72044359cb21f0c72d43b7986630c421b83451c6d08d60198001157e1c7c38b86d101da093434c86170c2a186432c865b08be08d41f683b704be507449e843b1cfa3a047418435090634ba21dc6170c320fb42b3843b2a09159e7618ee91ca610dc10d8c44876f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1693b8426976f0e94aee4bb18cc60eecb864b9b84be0bfcb934b9989fe24520ebc1d7143e257cb454b8d8a8617b4938931e970719fca8b81cd106e559c28195d2875f19fc1d74831901e20c25afc5430bda3d82050c1ab01412c7e2f98b1e96a7065c5fa4b51906e140ca894b438a0a29249ef82ef12b929262828a49024219841194b35a5b61dec8e84b31808a100c0724b1d865e27a41994af7865e587c199442d836a10b24b8c57b12e12b3e36e8ace927b1e7c177893c95a71a641164acf8dc61e92560c261013e235a543c73b0fb126de9be811d00591ca633f8503136e5c94acc921b0d321ca4a8a44478382111c6ef4a63904e557a4e4c5a10bde1a9c3c686ab03fe352c4378bd88d5318143594513821601e2223c447038227246f0882311761aa46c08a6309ca08e46618a8727222cf45158dd31f7e55242898dd8950f130426584931b81298e33f921b0d66374c3028be71bb11aa6223867f038227246f088bb15aa2b4c3548cc32e361acc6e085eb03fe298c6db898327b228a46d289d7159e4e043538d0713de4d9c6ec95491ba5298e56a8ad3069d1aa60e089c91bc222ec35449c9a592111a354c08f2e7d111e0e08c0d1bbe2a1c45c88bb1bc2111c52a8ac0888f07046ef8a871176378445c8a631b6e3034ba288711bbe11b441281c30ce24f0c6e985470e6e2b04a9d8e052d56555c4628dd90c9e19542608d810f021aa42a188e526d61ea4b0e89b50d4225d44e48229088e38fc1a88ea0950f07045318c0d2e8a377c6db8825038619c45438de1046e330c90d953b1ba6308c6ec4a879bbe209433888bd2786374c2a38737170617e47928f23141e46ec54386050a863762576c8bd0d6d298e0e08ddf181a298c45d8de117a62b02531caed0382298c6064aed8382377c60686711b8208f411b84e5198654ecb91921b1bb236046e987370be62f4c6f08a912e0e5b324f7c86f0d5627ba567d53b243637645ef8dd2958717bc9ea45cb8d52209423687370be6345c2a18a0f143249c42e54a63846e2c724dcc5431371070667081c0936718140b949a39066116a440c73924311b9657b91e689db501c197430d91020c3437644bd831a35421d7c25f17d907061d781c1131e32142ae88cb09ae31c49808c8318fa2f7c640953b09da12f427241c1875e30a459a88cb075e2e6c61481c127864f3c4668f7318fa320464186650e6e268c63895a9137e32143f98a9111761b924d1caed17be3164ace8c84909b0044b6f43af909a15744d188cb109a2ec42408ac3166a4f3c46683af1832306c5f480fb09aa2f524d1c84d2e8a232c43b888f0eee56a49e193cf119a595c2f583af134626cc53182371176333a4d9c23716863324aa58ccc934737943c5878d1b1d21364d9884d131e135c5a897451196547c4d1484d909a232c5678bfb17612b3e426974511964f3c5c6484d959e2d7c4d9884d17622f4426b8b50909b5d145af88cb119a4f0c4268bcb14c521367b9866511964f0c4668965176e567446284c117321e049b589b513ae08dc5a98ccf08da209439b9743109926ce4658bc5131e3dcc26b9657260219942f589b31806373c6e68dc710465d14a9d8dcb0e6e07865488c2313ae269432181e11a2d26ceb2b85eb11964c0426b898f1366304c60e8c1b17be3064a9d84e509da2cc45f444ed89da04849da49b397de5d12277c9cb1366289c2774bef9196547c1114bc596be2b3c46586a7178a2ec45f78bfb98324f3c59a4bef8d5a16842f78bd1183a21bc3c5889d17b3289c51589cb1f7e588a5e8c965176e56745fd84c12caa2fa25e2cbc52e892f3637086e70f492f1646588cd27864f3c5e28b8d179708dc6678bdf19912f1646593cf171a232c9e188cd14c623144b28bb72b3a1e042608b9926d626d44eb823716a6594c6674b99999236240e0892a971b08dc6664b5f83fa07fc65e4b53846e32da5a8cc1b117630725a5d4bd15212d0e9e88c1a966b2cd427245d18f1617424dcc39f137112f66428c59073e320c63e8c590bfe12f259ec5ff2bad2cd611d82391735103e8b1907f04fa103c92a91a49663132caeb4b23a7be4da41194b1f81f64c8258ec7df19852c2e384871310c52bf605b8f9e95ef48941974af382420bba567ccbd046e300a561cc1d2b52300a560c23719852afe507937895670734ab74a9b811e139253cc0a726b1298e11b8cd094070e1c95346378c6e280a530c2a91ecd293e621849e8c6f1e4c31b468ba69a1a2c9a7489d899a2272509cc430d41280ea018d392b7218ea4fcc6ab10de1a9c4f7ca5b0b4234f45f047658cfe1d924f4c04f2bf910d6b5f8bf0861f10d41878b9693cf3eac85e82c12335278e7ce82b521c127562d989f0933f58e46d3499b8fce20ea13ec99b07e209f24cdd14b080e41aa293c877095d149629285270bc20bba4cbc6a32409264e439880d1119262e00b8029036a27aa4bfc6a92c6d25f6389827305a2092456193e1244a287c527845c92f70d1486749738c261a821f1c6eb106600b41f187f092cf0674352951b24a525769b481d292b30a1455e42758cf209d24a5c1cd24220a14b07845f03064bba2dfc5f90a5616fa25ec4cb0d8509d69868275129108362ed84bc83130624106491b8ec647ca487c4d518a92436009941691fb22ec63248f98b422f3a46ec3cf2b5a) (q (ReplayFast.packedGroup 6 0x338433f88230e9e359c0ce87fd0db603dc238873726b233b40568d7c8e9f208c670874f124a132c6a58a2723fa494c6d1953b2a921fb2492c6a51b3625640ce87fd12471cdc07b474f93921d3a3f6cb61167a36823a7c8231b36494c65587ed1b5a2a4449240b180da12c40e48ce11a4e02c46c18dc303fe352c51384d91392376ca9d954916f657ac25ec6a7097902c603684b10392349c33f86b30bd633843a7892301622a646ba81ff138a35fca9d954916ae57ac35380db031a069c10f89b7123a566446f9612938b1e2c52d8a2b13fa27146be967727362d5c9688cec938b19fc5f349238392349c33f86b30bd63384491892512b207fc2658d4b1102289c26c89c52a9257ac353818d043e54ec06d8b74938b37449cd8d0492b336fcaa48dbc924b249490d89c91b7924963c689c916de36f41cf80f5273633f439c884892470724693867f0d6617ac2ad8923124a54ec9be95eb034e256426588810d862cf46998b33147a506c9ac4959aa76072455c8ab716de26dc6428b3c924b0bbc6df8acd099654a459e8b7692471cdc3368a910a8626945f785708e9f072433f85092af23344ae945179b4636d49ec8dbe896333846d48dc51bc607fc2588447195e1a940ce92530ffa27148fe89251422087cb2e8d0b2d6e036c5be44b199c237140ff8de31b0a19fc35981c90c26349c25885171bae552497d967727361e9c6ee8b7d077e342c3a7878f073e1ce489a451795c22b7433f85172a522df2415c78f1895145e2ad8de315c22b740e4839f107637749be95eb0d4e036c0c681a7043e00b44db89230aaa08b44fe869d28a258b2258cdc515c22b746d48d850392077c2848dbb2bf24f7c26183c507ca26dc7dc914e80db19fc35985eb24ea338443b8493040e205c3ef80ef15d612c403684470a2e360c6dc878d2a723bd451586a1167e3efc2cf85cf1bb5145e07784c10bd6208c28b878d27223bd45138a2b0d422cfc8fe8fbf0b3e494c2e78da28a2f359c6558d6c80db124c33f86b3102e1f7c103887714ae072403644b18fbe205c103887714ae124c33f86b3039233846f18caf00db184c693806d12e507e60fc895911960e9c258882b0a2e2ea2415c8cb074e20aa4acc1f9181e2fc46088bad10465c3c65984ff16a6303436d963927be25625a9d72316025c3c600886f09fe07544118a5114a6184c33986b52a822c8c9ef8b5327da500c9fa8c091112206440692fb0dda0c0c19a4b5381de048466441f983f22eb45d28bb3176a2e9c465882316a62eac99d8a2723fa494c8bf81c096a72ed45d295190f1a468c3d3891b0d623eec8cd41f983f2232c7b986b71df2194c32a86730cf607040db95cf20fe06745a98bf317761cf4a51919a83f32f8c6078bf11822208c6758c0110de132c99d8a271452485c8fe89d703f2494c60683f718125524b3b8c0b160203d465443f78cda345c39b83f7108d33ae6088c0f10462fc45f188770f1a33ac60681b7061e1a943fe80f720f61ccc39b87a72c823022675c20710ee25cc3ef8be318221e345f88c0f17f2119c8af87a70ba654ec8ac85fd160133a623886da99cf07246938c3a99a32adc55893d91551333e6e18ccda7b236e2664c5d1181532f606d8b6097532ea45da8ba727b22eaa65bccb51976331c9ec8cb0996730045f88bf927b230420d1c1a3038132beabe8da91b763784655c4670db532a6a2d9554887720e421d41d787a6137429797030cea075a4dcc25f1371329627982ff27a647c41f091dd15ee4a62651c82327224764b6443d5834a0f5498c4c9f83f6087a64bca93066d3256490821e99231cf404082ca916f22dc49c474f85c61d3a41fd627107e4daa647c0ad23e92bce27f953515e532262f980738e6e01ca579d59915e6574a642c4c12b3126e618995f6907717dc39b89b88db71a940ce92808b53182491540738f161f644fb927111be46b2036cb3f01a216a430986db0dce1b8c41d866300e601b4b53479787520bfc9e991f127ee56b4444879699071a9c0ff89ee8e5319cc9f680e5079e590a2f2c05101c9149629285e48bb31ca42ec4ab3905e2aca462c8bd11891f8e20f87e28abf00d42af44eb905213aa335c6a50cd5320637a946498ef070463b4c7d80a24c4a635c37902c22a322fac6ab0be929e653c93808feb22ec3fa453d8da214f2185c60f06152a2e2918a8a98d34efc4494c658332325a62fd0770422402a229c453046531663398337065e0324b3f4c558cda211a628d2630b35313e8e7967e989717bc3398d4326d5311e282848e988b54cc339967f2c86502c2274c4185c61d325ecd50d0445075e43b81d717b130ee0e684ff164530d641c96d68f2f4fb4a018330891f123c3cb478587665ae220dc7f308350c362799535061911feb28847f27ee05fc22e430d96b213ccac387850522257c1864c33918e5042186c3d32b0e13cc125830c98631e3cb3d493d8a0258fca9a893c983b231c60e4a258c262892614c793066930860d381ad26d1307640989be98371954116456f8cce17b42b74c198f165c4a5a9c19d16a5041e1778106978b2f142144295860e0c14376802d10720a52609c81b1965300e0d58269084d2fee5d8845e97df01ec9ac4be9976211725ecd2fb23b9116e27f845b08be0f54147920897a3072c04881f6979717dc3c58d530fad) (ReplayFast.packedGroup 6 0x12ba258cc0f011e08e4580406d89ae01b224bcda7011e08e45b04487a822111a23fca9b1bbd106e6dc808f16cd10663c58ac283f308e45b3406d9bc6023ca63400580da07e400243c58ce21ce4b6641f9919645fc0ed83c4834745fc0d1400580da00146588da903f2135ca9d921b1b4e368c6d086711046150c39b85f325b22a42002c00500d90f061e08b3301062dd21e0c07f00fa340a1dec6a703f717bc4f74005800a0ef40ca81db090e07ec6638cc50ce211cc1e0841922c641b466183cf0ce6106c65d96d510de1aa43398ed3198e33043c5915f109648343f988390e5611fa20dc67308f63b4c53d8cc714fa21dc20d8cad0f1a457c3d38b650c0a45642fc8cbf0a9a125c05591f52666257c2ee4497998a323495992ca883713cc3cb41fb83b60654243841b036e41b42398de303f654ecb9187a7097a41ea0fdc1db032a121c836847303f5106e0ed87df032a121c24b84b10836370a258c1db032a121c24b87df08e612c4a9d97230f4e457c25ec78d0f1635fa258c4730ce6184c0ea823d16de07fc91585eb0d4e27bc5bb8c352a922dd439b8c4122b5125e6f18473047a2df4a9d921b2e4637746eb882b1b0911966ed8c191ba9106e11e8b7b2a765c8c6ed89c91b050ef60ca83bd198e32d423288270386076c243906d198a06dc3388419243648ac65f86051846330220cc23d164d0ef60ca81db0836121c24b8ed320da0ef40db83cf2a76486c91584b108320eac6dc8db517be36ca258d53b10ee081c35095c918861b8c8e48526892f076c23991d4877b065420d83bd2e1e125a243c8c7090e06dc83f4497840e21dc0ed8ed320da1a840db8673047a2d5c3c6915f0f4e174c359441b9b76119476a91631da2231c6f1823d16fa54ec90d8ddd1bae1cdc2a18a18883336b46e18dbf1b7a1e2c2e543bd88320eac1de4419847a2dba1e4c01115810f160e081b7032e41fa1e0c8231f990c2e2f9830a86cb05fc9fa430b8cde209c3c585430d15087e1f393f683f708f45bd41f9847a2d82071c39d06c9030e1d38b1681631e442f880f52ab901b626b822303f2338403680b11962331c6628823018632ec65b81fb1986494c36d89bb08e2237c64680e30982252a0fdcce1197607fc662867f0d6617ac0fd8cbf2a9227e466041fb8cfe1acc2f581cd1a4e32ec0ff88231962156c9ad8cc10c0a57ac59386a701b6063410f891d1242237c4eb80e317b613044a58c8c80e71cdc33685ff10461744548854300e6269409d8570818733846628823196212c46708cc514f629f4658822303f613cc0e691f11a4e257c0619709197d030e33f86b30bd633849ad80c3198211c408f8555050e32320fdc67f04461acc2f5861b19c221dc17f8cc514f629f46588cb508ce030c65f921b2d6255245938cc101b616841858c8d015a4c0c0fd854b1ff507ee6628cb1196a119c2d0830b197e48740c681fa86171ce41d0886683f7036c3538cbf10ee29f4646830b12d224744d4821f23f607ec1e0852707861062185c78b266a354c07784c12ad20c2a061c67f0d6617ac93a8ce105fe156c336873726b6214466089210c0a2c9c35380db0186087c0c68fc52a6631144448c28818707ec34891f10982288a058cce104465c3c05884470186370c6f18da727b22bcc6dc40c384465c3c19c8ce1078a2bcc41186ab0d4a183433f86b30bd6338420d8d9b15562a9c6cc81ff10de131c4c18a271452485c4e58497092a1d8406183c905f2253425e8da12a9227bc6d144bd93ae19a4306873726ea211c2a287f913c1106e41186a5033a494c3fe8cab137603dc6d688df0e6e296c28b43c595ba2b841a78cae816333840588ad91b862b5c6f18da719ce3332058c1c91a4e338405883c5097a256420d851727b2368caa48da08a2f36d4aa48db2897b072469384bd0b8e0bbc27f9535187512f62e382ef0f16208c0e48d270cfe1acc2f58cd11646130444f8a2709b2320c6de84bd24362dba25ec1c91b7a48740c68c210d4e036c64f822c878b0724693867f0d6617ac9ad841b078a54ec28b43c58836156c1e28d991b362d844c181ff144e57ac26c84bc878b106c1e28b6f0c534f645b3441b89fe55049ef812102360bbc5669208878b208cabc8cd1164613041e281ff10de038c5138a29242e275c1fb8494878b156c35985eb1b7e36b40908467045a57ac42881fb0d4e036c0c68c9481630724693867f0d6617ac6d48add15c237146738b231b7655f42608467078a02c46eb921b243a2df405c8c2101b608b49348ff681630f14233866d0e6e345c5078a11142e47dc4b5921f1f061924321856d00f614a43b29523031a106a036cce10cfe088c0368cad1962331c6628823016232ec65b81ff10de132c99d8a271452485c4eb849507ee32fc359939b0bd6220464640b199c2331c6628823016212c666186a5033a1ff436d8cab01ee11c465a8737191a073464c8cbe816333846638cc5104629ec53e8cad0cfe1acc2f580b1198255243028cbf164e19b439b8b3d271e13444fd8cb513ae073444c9589108e477431440b1995a331c3c6867f0b8e1e9c77984b1197e59dc0588b268963208c35587371522150c9ba40b18b8e03d409487a7208501b6670806d096202c422386a50e9e360c6e18da703fe352c4e4819d144e376c26c953b043e036c5bd474f8d4a))) (q (ReplayFast.packedGroup 6 0x4fc0a48f2a969f13342658cac897b12f45a741eb810607aa6a6cd4d0292053c7994d4f991a527c67e4d4d9fde05147c04d439a720dd46a68d429a7334e40a4814f1e5d35360a281391fa5350e7978d4182663cf269ecc01098e2fe269acd35292e36ea69ad4c51a6934e67be81451fd5344e6898b7c974719b45d14d37847a30024aed3df12b934d6a4e8cb49a6720949784d318cfe4dca2fbc5f72d7534be4fd87da9a571a8c9714d29998a08dc63c4d219eee159a68ac2391989344e11e8c109a23111c63b4d0d8472323267fc23d181d33e6a7d8d8299eb33d403e8081182933d65bf8083160933c62b594e10abd33ae47889c484ff4b0413f4bf397e633aa485c1a9121533ae8c88fa30ad2462a3f8d2b50fe24772673c01b27290f9600a83e48a7b162c02587511b2650c429e4ac195823ac25d3c70b2dfd28665d38a1921a52cd63be8b3499a31c24642cc8529d925be392896e999f1cac1bf8396947728ec88f911105923dfa516ca2d213e3dfc160911e999b0b442c780492b41321639294a900ee32123d4c7a922b93326024806b164645240594cb78592457257cc2bf22b91ea60f39078893f1a8424f80d30f5118d657c8635027240a2659c8f11ea532be0a8919294431c7c2ed921280d301a4510497b92f643ea654c0492b712e9e50c8ba7213d2b0e02f8ac2975f2ebc7ea81391e613296158915c993f4a9440e9266992b0c3c5f84c8580ea3482641c72509c1313e38492b6989735ac7694c458f661efc8ce4c3b854a45723b6c71f0f4e1e8c5b2876d26524ada61cc35122012da65b4974921b52da661c82a716d242b261ccf57054a3e3a30ac0710c2930a685682a721b5306603884e697e72fcc8c6856b1f412fce2b185651f492fbe1f990a507ea413a1f9c3f30816419a5ddcbbb216e3d5c16490ac97772eec15e82bf1f492f6eb1c846f181d2eee8ad82c11f1d2ebe09981451e7d07d60fa8baf05520ad47ab4bafa16e3e9415390e69757006462d80e49753018cb8289e48c6f19cc31b4ba7854e3dfa5d2c71f072d2e8600d8013016906866218a4f03412d6e38492b2863f0c7c7c5497b92f6409c19d902292f70cfc4bd4b538ad2389a591c04929e92c5e50f845c958700c404448b58a0222d2560c0331c392aae6398c750d9e31da553d0ed21ca188c82a45d58702175424f967c953719f44324a5f9dee3bac3118e5094af49e49954a3b94763e94161915a94770b1c1628f8e8c6b053c31a4a2d945a3d5c16390b6945b0aec15c8fa4943328b415c82a31ed128062ad860893ff0d1ca4149f98ab614ea4f7c259231d0c463b1831d06da56f443b831089e31d6c917412782d20de42ed8c6b2bf20efc2788126938f00d4a33893911e2017c4e2c151290926de1b6876f136d04f602e813d020126de18d92aa92d70b7c3928367295925a616b96fc92b3163c433494b80d60b5c48e4925806a4edc2af40e982ce0ca407449218b061e4a48ec04502ca5362469c70f064e297a44ec2a910db46cc498825890cf1c7c16e92e090971c349a8482b96122e2c03f8c38904302f409880dc8ff72c9c1cf8cac8ff3176c9b747f7808a571a3f6c10f0a0a4ed23cbd6c518f51e466378c7b098e319a3b8c0f518e91d3e5808c0901022f02371c6e3175e02045d046e380fa234a36dc6db295e03c407d8b768db72c9c66080f519591b1e3b492310343068418b46a998de133463d469198ae31bc2658c7a8d1b2c540798c748d1708ec5ce466f984e27fc58a4645971e1e345cf4643a4621dc22f8cb0504722eca2e8cdd5246a376a2b8d4471bb515260478bac8a8b1f7c6dc44ef8b421e2c2f784ee83f307e465a44ef8d5613ba1c8c391160114b6a9986732db512c60d995ad2ba9125e11b8cc488ff20e45ad4465a1720fcc8a343f78306504a0fbc1ff03f501b66628cc126b632fa002c005046e01b20d1c3a905fe13ccb59962f0522329207cc6c728950346068897280db0014111806d1196338407c951f08f103e64658ce1034501b626b822301f201b4258867f03ee08e4296849708fe067435983f708c914b66d3808f16c1125e1fb8b7b1b86486cb1d8dd51bb647847e0889c87ef07f4411808f16de569c43784cd0d4e289c514921713ae12540fd83f716ee55245ba41f7892e088c0e6867f047214b4223819d0d6607dc232cb7b2436181423241f78cfe208c04786db0ffa11c44d781f7166602b45ba452d8cfe1acc2f5854516f65adc90d963b0c6e34246ea8ddb0e76150c3c585a1140214b43bb88211b0515160e68d270cfe1acc44c8877011e28f452082270a8a2dd430487372b12477462088912016465c99285b92319151644c8613039a490c9cd92fb0dda09cc8ee83070669089e3098c4e81f3135c24b84b10cfe01b435980f9088e08e420d882719562dec3038605044d03e603680f9199e023c11c841b27b22dba07cc4b100da08e420d80f916f658ecb3b82279bb65b8c6ea40f9904e134c0e288770cfe1acc2f581fd0d5a023c67f8a3f14761a9c1138b752a922ddc3c58bd501f21684b70892b26a6227c507863f0c8a15245138a291a8e5b244e589750ff61fdc436953f2b61089e41384d3038a17ac356855b0cda1cdc68b88510c12288c507892914521a348fb89c7044e54e444f84430a8203bc5ab8781078617a417f85178d3a) (q (ReplayFast.packedGroup 6 0x11a60e68d5507a624d41ec8c1318060a521e2cb41285d01f626b807c873719c4405407d99c201f41cd88cb26020ed4ae780b719ea1d547e5873b18fe08f460a407d878a44241e2807d2cae232c2f5851f076a14641cc8739098228540df407d99c20f144c7839b11964c041da95cf016e1d5439c8e3f1f9601f45ff43c587360f1467088cb2602573c05b87550eae1b8c7e5439b93ce0e6c1e2846908f2595c67088cb260217ac1da85192b9e1d5457a84e9161a38b48bd4479878a0e6c2ae846996562c844658aff098214621cdc39b19c2232c9808b07076a573c5c080b70eaa38b4b03439b878a263c4b288bf16560ed4ace8b2507362c821e2c4d708d208e41e2822119c21a2a234c3c51632338423c43c5878a08e441a83c50a2257342348ce104762e3a234d5cd08d22bec2668afe95f733846954835968e14421e2c4690a2257345a383c5046e20d46708afa906b11a441a84d515ff595c46585eb11020ed21e2cce111960f141da48359636338411b8b068a2311a4110883519c2232c980851f076a1464ae78755016e0e9c2889519064e2bfc39c873b047231fa41ac83513cf0e9c59c483588d2088467088cb2602147c1da85192b9e1d5405b85112a320c9c7168afe88d308844b288bf2b3a147c1da83b1106a595c67084d7118a4c04aed8b6318d602dc19483271972385409988bf0a3e576c19383b50762338498080b709ae2d8c4f3959d12ca0ca470a82152b5203c42348b1098c702dc6124c2989a202c2612c07d1f2e08ec3ab4afd81e61062234c3b508d2573c3aa8afd22f6564c5bf49ed854211a40418279016e3e447b389ed12ee52ccba64b91858a3f2a57ec3b52b9e11a40418afc876b0ed428f49e393c645e2321c643062d2c3e5878c2504762e425c9c7c1223d02e655180b908191d0e3a1930e90bf451483a409b813656fa04bc09710bd2c4e6148f8e961b11d42348b6a921f063407b44cd899a243a57fd0c922f60af47e54af595fe2bec58284cb11010f165898b1b15ea2c3458c847507892e2623a846f18c5233623582792a7213446519259145103c64c78af5172a2e4c5c48b8f01e223345ce40e389a21e340714ccb9c6659b2133ce4304cd32e681e9025054a408251cc44f27ad251e328968c90bb1dec8ee89f310b9225eae2960d182d13160418896850f483c50b8947050d03c667180f1098907ae65c81eb19950f961f28a389b3b12cc002474791761d1a603c4b3033a3d225b9cd9d1b9206746d7441d833a12cc20e8f49058241da39ecb7310461cf4a0a8d9f27811cf6150873c96e7301c5b94bb3847a2eca724cb2b08f308dc582447788f211da723cb9f187e362645d8d88980f08f46034e4583c64b5a165c27905952a7e5338a9e992f015464b4c3f963622ec58c4c3d8efa0c7440f83e1094d2f2661e88bb187d2f1e5e388bb179136ae45d8b06973f22ec5cf45538a9e154c3044cf7917654e247ec8fd18c5284eaa48a1299230a6414b86dd003a0fa244dc0270036004c011889a976b22ec5da4aa591762ffa091c1231549291686c8cf70e7636aa44dc60f14891cf639e889a81cf0cdc199826b01cd0e6e150846b04f220d4871429d803a0a72143c46b073609e4648411f823e0a1a721cd23195207ba71fc73908d645ea71ec3a1073e33b271dc409108d0a1e2aa828681c7038ca9c4e398fbe2d9a456c5550cc622b42f446298c522df271bc24f252538ce42a92e889db13b419b4e31805a498c2894e2f8092598262fc88b18bd38b6ac98fd09c4f1eac8984e159e724024164901c9c1f11bc03e8f46992f1e4c64b4dcd8426512a4d1c3d7134520ae097882a8c8f17bc3234a438d46290a41fc5ed107d33461688cd09757009c5d54bdb85422f6a6d8c667251934ceaf38d8c998717b46e64a2188da34ca202c38514410fce20283f2904300c44104c899176322260cc1c1198518561be861496bb0dc460c4b23859e2c8a3fbc1570fed09d666e827489d721cc2754295849a0a5246ed59511b91ba6a9a8b5c88b7559c22d440f87de103a1f1c6e907c5063e1ad818e99bf048417793689947134465140e399be038a504c1cd2acd25e60e48917141124f60e48f70901711d492747478e724e7a280c5012a6a1d1c4bc880b127922d66d888b505dd202e4059336859711ac9b3873d0102285c4a382ca9c170a241724cab904a32aa703cbad1986330491a8cbe9c0708e451e4e01a6aa369a6fac23d17e122d63cf88b492271b44489483f8a56199c2a1883e9b9b14ac3518dcc8b1b070c412858c9a5708ec5cf4b8d8a56199c06d8d2b25fe04e45c689a89be708e46584def96ea37b611e8c089bcb37ac0198df4861f063431c830e9057076c03e882a992b186c0cb8c949b9f08dc65f4dcd8a8628726e5c6090d6d371e1008c6e9b6f375c45d8dd49b6314042474073917601ca6d7c73b1e99365eab39487162d365603580b49b2716149154b4b8e6e17cc5a54d91918e303a6c7c237181d01b60368cc699a719b46694d8b831a18ba6c4c23b185935be6b78b0099ab33548ea4d8783b63ddc2348db89af30dcc2644d739802260c5fc4d6f96c211cc5bd4d5f83fa32ea345cb190d1630aa6adcd5b1abe08f46b5c23b1855357e58c8d5d846e2caa6adc5f1173935663c785ca8a9315246074d259ab23cb46924d59829e) (ReplayFast.packedGroup 6 0x18141e240218032224c5d3867d2e15006601380190056148c0108a6b14fa2a0455c95330ea64b240d78aad00090086010802b011e0eb45204021804e0082015c8b928220062013cacb0031008626b8ad8803311dc26b82ef0a46006401580270dbe1b5c01084df0c021d341788a7514e229b4a1e852b2362232c53542f1899a0bc462d846f1481133611c86d70dbe135c17784df0c021d341788bab18b613342918a8514ba2a0c51a8a7f01b614ac39b901289bf13342378a7d05e2316c23784d715b228c41788c5b09ae148c36f86d719c229dc520874d15921cdc2ff9511235d133623782ef2a76290426b85230032009c36f86d72a921d345358ad915921cdc072951101b6404a178c2f1117a11dc56a82ef0d62135c56c85230dbe1b5c3a6960b159111de36b86df09ae0bbc45c86b10e9a11bc5358ad9159222ec39b85f915c211dc22388712bc2582444787f314821ddc2c3447789ae148c00c802b036a294c22381970a56420a237c07d04450cce1998222866b0cd411144599aea52c465d430d87a610a4279830d2b962c2a222c2a521cd0fc61cc83f107e5103e20788371411103e33c8837088a0234095c871117a223c4c9812b18924b6a1f3cadd0f162b321e2cda11b52368c9ad8da6877309344e1408d811a184c33c81cd25f509d616c8d30811b19e430981cd186a16a433c955b19c230bc93a81a7011a0ed4368827519ba099c41c86e10dbe073433c86130a765cb444183c50cc60cd42ab957484eb222429d972c811b023441c86dd039a33741dc829108ba11fc27995f2811b073433c861307ce09d41dd93b301190f9e41c86dd039a19e466e861307ce103c8f38fc52be60eec22e440f876a184c33c81cd25f620e4331855707ce1b8436f840f066e0cbc064802d034e57a221dc00519e612cc67e440f8c2619e40e6883907764ecc36e8cdd04ce117417480a7081e10ecaf98877044d10ee0e686130cf24bec1da95e8883b220c998440f8cf2073430983bb1072117421d83e70666126426d857687f30fe489691330f5e44d21fcc3f90f821ed489c43f99c4e44ba1f9d1b50f7a1f248df43f18f6e1f3c8de43e787e20cac1f3888928210fc61da81cd0cf2184c1f8832307e65cb497d964c87e70fc441c86e10dbe0ed40e686790c26221c8e792fb0cc657a42ab81a72aea47121f8c3b5065a0f9c44383c487cf073433c86131f8a5cb497d8c96878b19e430981cd186a310c41c86e10dbe4bec33186a12bd2155c0698458876b073469343b198ae31ec26a8c26874f260c143ca27145247f44d280f880fb01f4465951e84f3082c182852683d70e7454341bf8bf21cecba041bdabda1cba083c113020d06660fe9648832b216cb3640f1a8ba0fcc20383f1209501f626b807c81872a34398407d99c206640ca80f100fa22e40de898f1ee6193c32986550ce619ec28f83b50a32595cb2280c32b9e528c4c580b719ea13040df83b1101e206c0f58279047a31b44f68c7e84f32ff460f8a59182a09e423c878d0e763f1c3958f6e83d72c145b589ed16fd06f66708d5b033301f445c95cf19c206f40ca80f100fa22e40f58f730c9e194c32a86730cf6147c1da85192c8a595ca5181c1037e0e9c1d887f3033208f455282871176305a0ccc6a503322db458681970e724b5a1d8c3c511250e9e05b8c3f173e20ac46d84751f2d07ae67081eb037a01f42748511047a2ed20f5cce1044206f403e8e47046e08e40cc41bd80fa22e407888711f6e263c0ca8ce12bc2262c4479747101e477459a87992cae4c04304419580fa22e427181bd032a33840f58bb3185507ae0ca81bd19c208e434541bd80fa0654ad48c3f19c21574724419580fa56a445c819503b60ed427195cf08ea4c043aa80b7184a1b8c61f419580fa56a445c80f12a6206641da95cf19c24c043aa9603016e06520cccce11b5506565e188bb112d048e7c383f91ea903c603e88b9099a338420783b101e2048c0ca8199037a0ed48bf9301038206dc54f80b719ea065c5b98f4d180e29120dec19900fa133420783b101e2048c0ca8ce111720ed48bf930108ea07040db8a9f032e41b4837873d096643620ccc07d081e0e9c1d880f10246065467088b90332307c5fa8c0517d61e343e38bfd2c8a17c20ccc07d01e2103c1d88ce1178e1334091819511722fdc238917f260207040db8a9f016e107439e419599c222e447e8c3f17920f9c8bf9301038206dc05b81991c1d048e078840f07620e9c67084cd00fa22e42ae951902460ca423b880b0eae065426f8c3d0c1e19ccaf88a25156a357411c8c9301b611bc0de41958eae202c23b807d1172157455a83b522fe4c040ca846f038208dc0f54757901611dc2ae80f1081e0ec467084cd00fa22e43ab83b522fe4c0423a8a1b18c5202e23b807d01e2157467085f1176a08e46d544778aba01f40788ce1187e0f9c6b5807d01e230fc67083e70aba36221f3cb9f173903c620783b1074e3384266807d1172263cad489652bb60f9c19383b522fe06dc078847728ba2ef4a1d846f17f903c60788b8928ba2c3a3abcdab0dc708dc288c8bb165913a645d8c2c899b01f445c888d10e626fcaf08ce11126103c1d883270652120c47e917f260206dc3aa8a4518bd103ea83807c878b0c9c1e2427d881e09f442f4479a56a4fe2133c67904cd)))) (q (q (ReplayFast.packedGroup 6 0x1c1c29e43f595062a1488b910d07ea417a542ca85150e0fd483087ab20b92a1e88a87ab22312a1688787ab22152a0e54187b10f86422c8aa83f522ed2a0e8ba8a8307ea42243db908e9507454c3db9156950319e4b96925712c129fe224904c94fb11246484a7989ca14ac5ba4a77856e3e1253ac4c309a23712538cb6f16fa132c5ab44598a221162536d3b7238d29ae3c18a6b05824272106c38d041929ae163878294bb32d46138cab198929660d3802c94af11bc6764a53806a0952289c6ed0a2600b21fcc527095a13d4a0043f38dda08b21f8c3f907e21f0c1f943ab98ce31ec5cb8c61075631ba416c2b121a520a6414882d148b157425888909483108c293453389fe20aa13cc8c70a65088e13c8222946b58c411143c98792088a44bc89704450ee61dc822288d311a411149199232088a276c4ed0445226e44d822293a7274c11147f18fe2088a0d1c1a3044526e64dc822283af075c1114a319806088a512cb9b0445287e62c82228f0b1e1411143af875e088a14ac2950445286e5db82229413304c11147578eae088a372c6e50445281e58e822293e72bdc11149edabee088a4f3caa10445278e9ee82228dd31ba411146118c22088a4e1d70f044526feb4d8222934f4b54111498fad2e088a4c5d3d3044525e6b4282228e931d2411146e18dc2088a36fc6df044525968f88222896312c4111477b8ef6088a195c32b04450c9e193822284c30984111426984d2088a192c32504450ca6194822286470c8c11143198632088a18ec31d04450c6e18d822286070c0c1114307860e088a180c3010445097e12f822287530ea41114337866e088a198c33104451df63be822284c7098c111426b84d6088a196c32d04450ece1d98222874b0e9411142ff85fe088a06fc0df044503860708222860b0c14111485da5322e62299c6730c72204ca2a899312be2234449805510ea2a4c42e853288f311e4111495fa8662064a9140e781ce088a3d4c045009a1ea47d3495d927a142442f493d839202840f98097034a337c49aca07005923f639288d891b74574421919691af07a411f48bfa46e295a186c76f0935006600c830c912f0064b144479803211e21dcc019077111a600c846890bb006442e40e78032039a08cc0190231045e00c811690ff006471845018032140243cc01912f1217e00c893c906b00646cb482b803225723f8c0190fe1202e00c8b168fdf0064b9041a38032068a0ebc01903ad1f1e00c8c468f0b00643c247958032308214ac0190529116e00c845a869f00641a7475780322cd23a9c01913e5123e00c848e8dd30064374474d80324fa23a2c01914f11cf600c95d28e5f0064b3146ed803234722a5c0190a951bae00c8d1e8dc70064b1a464180321902370c0192be11b7e00c95748daf006450f468b80325422344c0192899183e00c895e8be3006490341d38032074a2d4c0190e89169600c87948abb006495a453f803214fa2abc01919b1148e00c91d08a3f006467245198032482a258c01923b9126e00c86ec805b0064016447183d24572222d19d06971edc8cb41ed8f9e464a0ecd15b088a42da0dec7af203102e61bd829a80fb10340958055009a00441f780b91546472443f86552a4611c40ec807d2b3607b4b4b8bec80fb1034095801107de013402a952308e2076426b92c9154602e40098047093601f48e481bd0caa1acc43f86d50306197cacd834b03da0e9428793b910f621e434e85e90a1e1b6c258851908ce07e46334519a03e40ec20990308963378c6c18db9155e376a0f6c40d02560fbc02a952309ae2a8c8e486dd008e126c03e84b11172198432d865504a60bf49f1851908c607b228ccb3b1a0615e468341bd8caa1acc8e4887f0dba196c26b959b065a0bfc46b93b905fa34940de8b32896310341f780b91546472443f888c88e307240db446388c611c46dc407d881a0fbc55191c900fa232c634449b87de479c05c412b87de10345518183025606ca0f6c519286d04ae095952300320fbc1e2840d1546060c0e5890d005904ae00c83ef078a10345518183039600b405c91c910fe126c09580190cb61a842a580d5066904ae20695a5003210340e483ef01722a8c8e4887f0dba198432a83c5096204ac0f645199626278c2099095056a3d52258c07d2b35126e00c83c50936257c0e584b083db00641f783c5017210345518183239221fc32a894900aa147c28c81ed132622e48f386dd0cb64fdc2a581cb12be00b435085a501aa2a4c256850f24361acc2c193bf241a0cb41b783a50a46155c6848cfb1666119c6a1455794661e5c0fc821508c63f947f182a71e5d148e1f78baf000a2c5228fc0190cb601bc4af89a70059146620683ef1546472446389928a232d3cb4e8cc6837b0a840de4503ac723422274ceb525ce392a271c72b1af1137e192924a899b0b546424461808e5b421ffc8370496093c28181d508c10f161ff88bd07890ffe2378aa9049a093c53483ff14f60f1445c800509662adc1038526878b11bc554941107890ffe2378a6909ae2b5c11b8a511362380a1e2c2490052005c12781bb078a0ffa078c0f117dd11de3448222865f0cbc11143c58dd61b6426b881e875b209c61442f18da24ff2177c019049a4e32015c4db2be61fbc448402799c2135c33f92c924ea1acc90d88b90bd6) (q (ReplayFast.packedGroup 6 0x1ac01680bb02920b1457b87b7227a03b20a4ceef1c463c2c01e81492971051e2d88e8680cb083c0328eb11c3a3a046ff81471de9083e70d8eaf1cfe37ec7718147817e0ab4250406588de051c0328e18828f1a5c34c82ed095e122467e8dad1cf610dc1618df080cb3ab46fb8e7d1d9a051c3794061815600cc2128b06806702ac030803304be01942d68eb080cb02ac12f846f05ee196c03092010066108434c869700ca48f4a788001095e3abc7568d6909123002032c033041e0c64a1f8064841f1a64055825f05ee196c03092010066108434b8001095e16b47578e4b1d5a385c6b4848904362e52030c03301560bdc21086990d2e01844698e4b1d623ab4a1f832b000212bc70b8489043613a2030c03300c2000418c923d00cb3ad475c85b91c2d01862ad80ab05ee00cc12f838708420fbc12486990d2e182c12282ed095e12e4a788d711d5e392c6f38eb51d5a3ae471a81790082148424486f9018242ec4a6896324b6003c4ed83d10a62019403084390fca188430e85ab2c0a083c27444b98d2e1a6417684af097238647088489042613a62378c6e89731a6434b82ed095e11bc2748e551d8a086c25c44e98d321a5c17684af08de16e44328ecb0973122463743879dd63ac477883250b723872019c0ab05ee10841f782490d321a5c30c84b90b2a000425780330656097c27483870b1e188c7758ef10b5e3bb2311c0ab0002108431184891d8a3b2c2d78ec68c4702ac12f846f0d2e1a6421084af19fa0e845b74387865611bc43083871cb2393c726848901d90e1e1248d710c460e1c76487c31d950e1e23786570cb2196c3278489070e39040769250870f12242378a2f129a258c94d89db070e03b41408e7e870f3b7c21b8e8881db0b1467e40338d2e1a6405582f70842165425780010972012401983990d2a184c30c86590cb6386470d8ac11c221224237825f1b8231bc67e819715c60b14600883501da1174711809901ae0e1ca544595897202ac019839905ee1c4c91e8e1b158238442ca943f1c49165605586170cae193c12f85950b260c343d88e288b2b11bc2c78e23058a084c61b44b9815600cc34c86970d2a196c90084b9247a386c7088a850586079c2ca44b9815612e46ff8ed30586312c32d92010b2b11bc12f8bc089731a5c34c80ab05ee108425780010cb64804019869504be12e470c8e1b1c222a1424482c303ce2efa25cc0ab000209a412f846f0d2e1a6417b8421095e196c90082490c3219641958595018a2a4c016880b00b612e4457846f1cfe3afc156848919f922be40a8566897337dc7068dfb1be2122419d82ab086e12e22cac64f0cae165432d920108de1a6432d8b0e85ef0bdc34b832b1121188eab68b2289d3025436f42f78156156c12486170c32195c32c865b0c9e297c2cc84e9160e37945608623161a38447108e17115e3174200943f133238a4000923724f20d043ae844d14960bdc7098e19239612041f684491c3d2c3656086130066392c10d8c768c4738ac0198ebc89d302ac31184e9160f0c9c45746238732188a52fc0ab115e234c52f8b0709d2188e31180331c552c1e3098c7695c700cc70d82c50556388ca608e1294bf02ac45788d31622188c34b888d118e184c223462389d200cc31148659c4a3bc410d8e5a8c4738443118e2081cb1a6434a8619012a057c06b802c81572b8c5dc86170c26196432780ab0e26207c463886481570394583846f15c62ee402486130cb2193c45795d1015a02ac4318d1114be2c346308c95197a3842588ce5f1c56086c77b4b0f845a1d2a571c46f0c9e195c2cc87090492185c3098b0f160e0394ab8861315c62c346308bf11b4a065c10a8e10961f207c42b874108f12c365868e5f080e3b92586c409082a393a571c61314be312c58544f58d321a5c30b8619095a12bc27a83e88b5b1a64237864f0cae165434b86950cb655c43a58ae3045a0dd42d6474b8c0e0eda072cd772752013c32b864f01ca1664b4887090e96184c30b881f115d03969d486970c2e184c0728263115e207c463888e81cb195c3278bb90b26059402780e52ada5bc2585c1c118192c1e0299594960b011c0164aff86da0e5a523c2c9148d2a8e1f78aa32516103257dd3df022e074a2b5c56b0aca404a57acaf520052b468ed8ad10dd92bde7698f291ded2bd63d5900695c3457415990e8933f196c32b8619133d2b668cb8cb71f4d2b560e08da4959711bc6b345bfa8963e242df474d91ca073c3a64019905e0062010c8c700410f261d983c889070fbc24148f991762e8a2f6c5ed11f1233645d88cc936345fc4d84ac999c226c255ccce1011d2ad602196869527092c549430d849a0c32557ce37078927ae4f583c48fe3093c3f5849a83af184c0eb449f8efa1fc21c1c383093d2ab61468cc8834725e40d1445b83aa116a554d66724ce4db419b4a9f8aba223a2b3cd21153e159a3b8c77118ad2a962238c7095430aa47b543c1825e0f0254fcd87181d267e03c802c8e9f0aa495143c187821d3a365c06705dd14968f6829d0a4919be13083368c5318a458a41439e7a050c7be45038a06267a1dbc3b70cdd155e2ab9532879b0b7c0ae83be801b49e447383cb079a003436582fa95270314038802c951b183c2574a859bd61a82186c71f06192a0e2e9961c8a070fbc5ed85028a7b) (ReplayFast.packedGroup 6 0x1ce42358a0f1422288c49388df135647f434788690332227cb70862501de1e045bb91ef14f109d60d78b1516fa135c5bd867f0d4e208c19e817d164e07f451e827516c24dcc2bb807b031a06940d5956316ea552404c8b77005a07ec5b783d3044509d658a8ce90af22ccc9cd8b74835f19fc19e8b15147a13944e08b61000a12cc5b78877146a089c0d78899076a023425883b923ce0cd419982752b7106be26b89c11ef62d9c5b08b15067a00142598b6f10ee13945bd96750cfe2df40d78463060e479a0d7c17d164e2df426981c5104617ac19e8b1516ea182433688511a2e24a45148a0f033254e444f91f717ba03bc5ab87810886150417f83c30a2e17a20becb15147a06bc27284ab16fa0cf40be8b6f08ba12e42a98433130628a44eb85551666165626b8b7b0cd25b222aac67f12b9154e25c867f09562df458a817d16de117451e8b67069e2d5c53889bd2cea154c5bd44b9895615520bece39162a06bc27284ab067a12e44638b7b19562d845be8a3d02fa19fc249971b2cea13045ab85538bd622043a28b3282fb2c540d784e50972231c5bd84ab067a05f225cc87724ea223407687f30972135c5bd44ab835e2c54acb8b7b117a49d42a941af8ce606bc7028b7c835f06bc2ca87df16dd06be58a81af16de12ac22e41af89562d9c41380ab183a270c5bd8f7b16ae33dc0d78a290fe6275c8eb8d1701da118c5ba4595912a2c5422e8595259a03b22cac1db0aab0cf426b817d16f5154e27280ed117a57843f984b916ce2f4c1db44b9993647f4508952d0e6e4c045ba44ab903a06ba231c6730d6602ac44a87f316ce184c30d85eb0c022ddc4e08c3316c22dec3148b6f10ee118c59382070392284c520921c88c7209c26993532dc218fc55f4307962a19ccb5287772bc2548c5408b7d067a14a40d78b270d661a9c2f5860116ee16842dd96e1135106be58a80ab112a28f4183952304f214a45bd84630eee06bc002845d16de270c103887716ae25cc2cf8e390d4e33dc51389ab042a170a0d7ca3d04f22decb2880ab035d118e3538a3d04f22decb28952300aa479c4488b6f0d3607fc22e81fb03522ddc08b91ea860f28f413c8b7b2ca22c54055830723ce2dbc22e81af835e05f222ec0ab112a36745b04307aca25c54a91417d962a03b41db845d16fa0c1c0be8b6e88bb22f4af08bd328224c043f98b6709ca2dd441281970d4a248a183cb1503fe0edc076883d112a208c35381fb16ee55245ba87370ae64e7c2728b670c2619cc23181d5186a4df4620967f08b905f63ef8b6708da070c27e957d16fa21dc1038671147a270c25c8b57145213444eb897508862884b2992b91a8e0f0c13b8b750e661fcc25585270cf655244488a4f18860c1c35987a70efa19640be864088c72dd439b922b0c1219cc7028b7d104617ac076883d0eee118c5b08d6f10a228a425c800509662dba25cc9c30fbe2d5c91c8b6688c719cc7028b7d147a207459781b10352479c94c811716de08b49cf81d516cd117651e8463096608545b0845d202d118e002919708bb1374258443987520c5a200c889066d098e2008c612c762d846f9963b078a19cc30981c92a92349c9be95e915f647140d38117005a44a42aa869d0d3e198c2f488ad07061c9c26b826313ce0ddc196440198c2009c5b080db0d4e135c1318da7282222f46d488b9245617ac6d186090b421e2c11c8cb1080226a44fb85c125a21ddc6798a1f27360e946cc83ad1595100646f85f714b603bc40b8d9a84c7009c5b08c61282222f46d488b9245619cc133940304c6368c304939b015a36641d68acb074a10043b28df288032d8463083c5047232c43ca912924d23492131c67304ce098ca0183c5004e2d846d39411117a36a441188b9245617acaa495e91b42380435f81a70cda1fcc4448883108e089c50b89fd271e2b2c08f83a5070e00b21e8c8bd2b650e1e1808332867b02ac5be433b905e2a6a17bc1c9045a0dd49834205840a045411642f585ea43bc1538fae85eb0b0455042b3856642fa164c36b06690ace84c82b51eb1083e2318d0908ce33ea100c2b305923d420e0c7cb234103c6078945c82fb154c398417b9efe20b488841498ede1d8c197414794a208f453440ed88de2c02072c067005902ae26b846f11762dea032c20110de273cad3406188de28fa019c2cd06e60efa006c1c11b8100061378061015600cc20f842507de156c12486970c2e182c44884b1287e0cac38b8001048a01947698eaf1db23b946f48ebf1c36148437e87e1091202fc01e84b7130e26144b1925b1322278493c800d07a214c43ff87610ebe0bd40bd817d0c3e20944e8833d06764a22032c0ab0066109434b8891287e000412282490c2e12c438b806104be107c1f780651d7a3ad47588ead0fc2148437e8489096e261c4c2896313c20034a49875d086639ec75989771d75019634b80ab0066107c2128891287e0cac12486170962018412f805301da019416282c3055637c47098e851d12163c0a340658cb2196c22e800108de0394200874100ca159c2c7967481cb11bc1f786190cae196432785990b26218c0728567013200b45998d09186e02ec06d8149108638aa076c6970d3202ac019841f084a2244a1f84af00020cac12486170962097c237805307de186432b86590c9e1c94395859910c6))) (q (ReplayFast.packedGroup 6 0x23f40f6c15f2082448400c919d069a522491b8957247a2a5c806418780321bcc26b85948033448419e8ef1030e43a4395820f03da33442ca82d10e120dfc1c48c4f0666461c340804f13d211bc06f8a9f10aa00648ae90a905861b5c7198fa680331a04778885710aa42a4280801908b6353a0f6d197041e061c874912105020ccc0f6820f030e43a4140815f208244040609121067e04bc7d3805d063e0e248c3822501fa240c49788d722b90c7e890820f030e43a414091011f4e057c0b9831f0666013c17883430fca463a1a1d121041e061c874828122023e9c0af8173063e1cac3d28759058e410402e80c1067e04bc01b856901124e64474431f858e057c820805d01820cfc09785c70c0604043c98901231e23b401b8b5285031cac1bf9215063e230cb10420f830e43a43959121067a057c820832f066e05241bf80c9199e038418b846f107e083c1a4967309ee461a107c18721d20cbc90a815f1365061e890815f2082083c0c390b912b600d40218fa72882463a0c3c15f208244841a2812f030e3e9c0b582ad247a44048d992be830f083c384833d02be3bc45dc886705ba256404a859116b605c43e586df10ae332c0c3817f085509fe38287f0841f083c8cb41ed82ca07b2107d12102be4104140923712ae0abc1a2812f0745057e097820f224211140af815b1f4e0ccc2b1843f0ff2101457585db242a1c5c8cb918721d20b1c02f834304fd10fe222815f1f4e056c8068031041e0ccc19b9121025e3bc48ce86f3087e43a41a3c471068d10fe1be8cd0868f0ab402f8347087d158e222820f02b60ccc89091a10ac61eec8ce4563a34210143e69196888b083c89085632456499c197833700a2055c310867b24d64aa4368870726de1112310d22b1551158e90d9193041e19bc8cb91210f7a46748c787cb119622e44608d3b0ac61882460c111021e4ffc46087a68ac7083c2b285631f4e465c0ab875505ba0cda3e5d19322421f448d0420f82c2464c1d9820f23424f0c35c87550f9526668d09193139e1c1c3e5c7cb232d083e1d989c1217205848c9815d1f4e04bc1079197058220b402f90e907162de2107c3b3138242e44cc815d1f4e0564806803102c2464c09796fd21d2017c153846f13a2156c56188e911d648dc4998255238e1aec37f948d233e10cc42b820f22b927463aa885722ba467c4e294df1691273e99893c30a6d270618c899982b240340b09193133226ae2d8918e9333056419a8161124d2576161915c92530b148ae4927a456499a491c16528c60cda47ec2ab22b9234e2ad85690a76463a458c2ad058e43a4b7e9196915b22b4457c46f186d22b645688bb112a0fbc1cc846f1a063224682843b08de083c1df8b3328ae3432456c8bb112a1d541f788ad08de0efc599843b13863432456c8bb186e232c8bd48698cf24fb42a54201840221a2312ca6b0c4921a6a1c886914c23d52434c2c115d121967cc8f930b723cba430c55b2649210e1d982ea907f1bb4a9540e5808a031407243498692089465640eb807629b2069c0d301d520d61078d9919e611ac6d3482d806a33c240cc3b30752295a405c6050c022dd219dc8c706764e2c12746538ca64dda3a1c7430a7d1f96303853a8fc34bac6ea47cf8daa1b743a847adabfe1a54aa7479598f6319c2698c268d171c14345475f901a206424d474191521e9a37ec6fd0f922e4a37ed1910f864472379c44522411b2603895f48d2f107c4ef466f8f821f3c89046578bd219e404b464183d203b230fd0cd0c3e1f0c3d891a88c3f187c8d3462993e216c44ea916e840350e415f82008c4b3e5ca358f5481d703ac18b4623833a111a310cdd5011e32fa25ac3670969187e3db91aa8c3b18743e087b52195187686187ab2189186e3098a888c17007405c91e28bef17dc0ff8d5e8bef371c61345e9835a2962285c1c90a15170e63c8473172d16b663c8c730af231da2cac2d111f9154e070866e8a2f036c59944e5acea1acc35b83b70cfa22e42a444b9885a0012255cbe31802132c6084331819e03141984497866a0ccc1d28d22890f00b423cc0d3244110d64a28905293510b626b80aa861f0c3c21a424f8cfa1d0c010880708f100a61278017005210b2055c4ab2e62303c25c8de3015612acb988c0f0972121c6ed953b092d121e2e384ab2e62303c25c88b92786174424340ab847a02aa25ccc79095722e445d84ab0e6e4c046eb44ab91724c0445d8c7b117212ac35b92750c0a344a255c83d1b6e22ec63d86a71172377424385430b4219b42fc852b107e1eb44204463865a1b1c19b445d9f661eac7d843b587420662015d1e700550cf6124824d065d0bd6b2d86a085670bd41594307833205f496483b684eb47a445881af8ec6148a0ccc17d0331046608c95b5005906661db833d16fa19fc0be8b27162a28f426b967516f617ac41186a7035e186c334827516ce134c6558b6103322ccc04b9693060e2dd453c86090e6e26bc3f9828711aa260c3478b6f07b200b46ab833d16fa28f41da87810f1a2d5c4208541023247e21dac6c9113d0c1e58a84d716f606bc19e827516ce32ac5b096750bd62df40cc8b332d2605f459384d3038a183435381fd147a552464c8b7709de07ec495886916de2d5c2a58a24833305f45938b7d09a6135c5bd86690c36208c19e8b150b2a) (q (ReplayFast.packedGroup 6 0x3e9c098805d00c205b483c81870112156c0af8633233d061e85c915d057e403401d824111d223ac467893302ee5ba41f78a05216105b615f803b0816079c45b96e882bf465c8ae82bf169232cc49c40ffa2ba42e400c804b0b0a568c8749069081642c4075c63320f100c63c0803116f1023e2928b36806300c47d39041201a464c09b80bd12d60d348744031a082464c8068137017a1ed48cb8031201a26ac8c94031a3261c1c0f690411de20d1c87482d506ce321200cc0191f4e0d0c0af904100ba0a640759197030e403401890b9007602f4097816d0bd6023c237855f124a24c449c821711fe23c40448ca719da15842b4823701fe1e3c50e408f82be061c00c8fa7053203ac8cb900d006242e401d8335208204bc04790e922ba07a465388eb11de24cc49796e908ca08748c38225047d023e00c80eb006209dc1734019803205a48c9829901d6465c0c38031066a057c820900d017a04bc15e90e9068e467404781c115fd023e00c818700620cd4097815f2082403405e829902d2464c15e90e9068e46741b680eb232e1c6c03190b9011e1e9c0e0c1c100320a640af90411152461c1ad8818811f1b7436886f5049a00ec05e812f0b8e1694237931d126224ec21688ff132a03fc2fc808f0e7d0af600c816901d60d1214cc0eb232e00c457c90b881d700c485c837f1f4e03ac0f6c2bd22b903ae1a481ed0da2006418f90e905aa0a640af818700620cd4369829b003610e4643846f06fe3e9c383918f0dde403485c9041017a04bc12c80eb127223c46468237194d0c7e1bf8fa7069207b4382919f006242e418f89331692457218fc15f2082061c806803121720dfc7d382a711d60c7a1bfc019069205a48c981ed0e0e463c0c385b120190d3661d83468687057c820818700620cd400c836721d2018c1b4918706da467419c90b9201a02f40978281854e10d4a4c41ed80320ecc7788019099a43a401890b9187600641408fa702d2464c77884cd21d2061c018833502be410480680bd025e0d1c0f6919c8503057c8208ef10032133487480312172061c80682a705024674a44894511e20c7e2388ca6850300c40c3833503db2e94acb92b283c7018c1af8d3e80633bc41a4803119a20dfa018c34903da0e8c0c3900d06863e9c018815f208201740f1907900a60a0400c812f232e0d3418f90e9059a52ec69182730866467c1f7915d11b60fdc469808887ef02f447488eb11de23fc47a898101fe037411b847c869b0d240f6834d030e403438a918f0b6218148c943a38032171c1a683a903db07b41bfc31f21d107b68ce82810032057c82082cd24ba07b4880919706b231148d088cb19d90d360f1907900a6092400c834905e21e9c18f90e9059a1cac139841f108a22a454f431f80320ecc18f4349875200621a1c019075200641a190e905b20c7a1a3c06306be35121a1c01902d207b41a241e380320d0c0f681e302d20d165328b7883c700641a182cd05023e9c0c68187201a08440f181ef17150d0e0af904100320d0c8c981691f4e061c80682110502078c65388eb11ea20821a1d0e9030e057c2f5816d00320b641d4831f88de0a0400c815f208233b418c8c388503057c8208187201a02f400c812f05023e9c0b49193063e44041a190790072084406e88f324f223fc378919d14ca43a403183510bde04021a1c01905023e9c0b491930542061c80683430a7a26aa1a1c01905023e9c0b49193232e1ed48ce8a6515c10c7e18c801885c32b848cb4281996e465c0f6820f994a43a20f6c01909ae320a0c3c019064a057c820801902c63e9c02e8167232642e401a915d057a271447589331692467c0c3820f07de119420581ed0fd641e4b5b91c8841f061c00c915d02c63e9c85c803502ce464c0af904100ba0af44e288eb126623a491b96e904b6465c35d82d521d25224914919d136e44020f6c01902c63e9c8ae81e908de2fc48ae90b908ca102c9459078830f42e400c81631f4e457401a81672326057c820805d057a271447589331692467c237812f030e2a3c06f882d04b2294c8cb918f07de274442b8a8b0a05061e00c90b902be41040b18fa700ba059c8c9812f13321ae49e1918f0eaa15948cb82c12d450066107818703da0b841408019233a44840b282d78f7a464a0f6c20f0542057c8208019233a061c8749489127e10f40f686f122010a060c390e9041e0a8418f418782be41041408fa700ba083c1508187224200648ce834d067a04bc3de87bb0de6464c8d082d121720cbc19b915d006a032463e88cb231e07a43808be3010a4d9447586571266096c1f783f708c90a06107801905ae1bca107c0190de6448410790e911fa0a047d39121003246743de919302ca0c7e19b81ed06650a060af9041030e448400c919d069a0ab452b420f830e057c8209121003246741a68ef10e4a52b46688fa721720ae452b418780324674890833d02be41040c390b9065e0cdc3de87bb0de6464c8d0816511963e9c15c820f050243a41bd9187044a3234b918a9503a50a060c390b9066e00648ce91210f7a464c0b28fa7006a04bc1a3420f830e42e400c86f3066e467489087bd232631f48c7870102ca3e9c15c815f2082017409782e1217200d4142915d03d20214475893304b642c4232840b084641e20c3c15f224200640c390e90726) (ReplayFast.packedGroup 6 0xd42378019006241040048325201a04cc3c088c5033100d68ae8009006a013c890803105421e0400c8ef1058a0b0c15591971f4e43a491e8b2329821c94ad094ad072a1a0c0e6857f08aa198a01ad121054200241248019066600d47d3915d058a0aac8cb90e9177201ac59194c10e4a02e4a5681cd1346039a01ac95d224100c6150800900623e9c01a805b224222c4199405b80623e9c02d927f041d016e0188ad8806b2574192912080630a84004801900ce01240598031064a448449491970b1e00241508031064a448449491970012006402495c700ce02cc341857f1a1d00c6150800900323bc402d8035201a002401882a10032464c024806701662b848cb858b1355016e00c82a10092571c03380b30d063bc4890833305de071c02d88fd21d1016e1be87888063006415080090092019c059858f232e00c4494912080630a8400480191de200c401ac371169a2ab4a59403180120a8400c8067009202cc2c782e0801342e4018803500120a8402d8fa700ce018419b833508de0dac07f40618542247457c919680b70b0415c82a7011100260048337065e448419e80310032016c03090e90d9202140728a931f4e01343d4814f0eca03b2042c6c927be0874a06931880c302140308fa6810b002419b9121006a42e4042844c80c300240188337066200649eb405b80120cdc1978035006242e43c0837d070243a48c3805b127e24cc12c918f18fa1bca02dd1210e3a14548ae40098062002438e871900c100260af900d006a00c485c805b232e49fc874915d001224fc499947104b242c4205918f119241e2004d15d0062057c19a80cf201a03ac0048fa721720064a468103086610dc8c3914713ea060c0a281e903de03b202dc0091f4e42e437a855f127626540b6873f0ab600247d390b90abe24c491b846f0062057c19a80cf201a03ac01a80191de20514304817d2b1a2a74b4088d300b643a4369948306ba17548c3416d80123e9c85c855f127223c4018815f066a033c01a801902da43a4b4086150e6e061a0b6d00d028a1cdc561415f81d600247d38035006242e400c815f063624c488088bf21d249fc5ae86c9232e05b40c3d15d08de3e9c300877303d230220b6c0190ad2502c8c740eba17200247d3803500620ce41b8836b21d20cd4a4c808582da24fa004c46f0062019c01a8009232e0b7c48e82c90799002685c86f500624574042846f00ce006412b8931126e48dc473891101d60efc16990e9117e040c8809187019e0c6c54e8229201a061c01d800920f1061e06780671de2011c17781770306451c21b83cb0902190a004c18d03ca08440cf8c6102ee0024213874f086627d2075c37106d643a445f9100806b00c485c915d006a0adc15f82a501134484030d19724fe43a201ac031006a3e9c8ae808500ce42e400c808920f227ac01f8061170a03acb77825b233e1c048c7858b289e012c9a3862d05de04ee0e381f281d700d47d3803112d243a406790b920f200fc0429193003224c449b9237122224bc08191870702570cb0880eb01ca403419b814b04220b7c58440eb844241e40bb819f042208fc806815306364482030d0b9011241e401f80351f4e1e045bc813b12620182044d15d006200d47d380672172006402380eb232e061c4988089065e0b7c059858b13dd022601a8fa7008e00c4042806712d20bbc87481770306451c21b81c1224209c449f8089239a530a0e0c46f06d60f320c3c0eb232e00d47d3803122ba464c85c9237027625a48748103230e0e043de9121027b11bc1e6413ba4f248dc0189101065e49fc99590e881d71ed48c9408984ae42e2042c06721720fbc232840b078a41e4023818305de039419a4061a2ba42e412c931d04aa463c8cb90b10816162c0754035a32600c485c807b006a0b5c8908b8524fe43a48ae8b69138e1c0437f918f233e018412a83ef08ca102c505907880c3017c85c803519d624e2018c08922420b5c8208089224204f47d3813b21720ae401a805d006201840ed808511d605b6499815e80c341040449121027a3e9c09d801900c1057e2af8259232e31f48c7413d8112448416b803101120cbc0649121208242e400c813d21d2018c15189ff127e24cc12c85e5231d04f601880890f02252c37940898062410485c801901123e9c022831b22021bc44a692412536057c8c9813d21d2252cad191970b0a457437a918f057e010c8e3415f81123e9c018831b2202410437887b5232e0b7c4a6929b2482011485c80191de21ee48d0815f0e4a5304ad192a1039a16442c58e33231e08ac8588ab482bf4104874813d98765222044c031208242e418d910101820d64378894d12a24904482855f232e07b412c918f18fa464c2e4813c80c319048ae4031a08242e48068337066a00c403080891f4e11bc098801902be4fcc874835f16ad057e02e8131017a0ce41b48367230e0a048744089866e018419a90b90032163c16f896b016e0a74afd87cf08de43a40ed883d077e018c1af871d05fe0da4559918707da451c2208283128626048ae8465054a11f2030d0b9232e2be4030918f232e42e480680891f4e04c402e85692d45022619a833701120b4c1b3846f01ff00641df4089a172465c806803b21d2522449f89332639018685c91970dea403401d80bd066e00648ae82bf01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x127a0f3c46f03c62dd40e981e518e622f46eb88b9118e37544118237197e54ec0e089c91b7a21dc3ef82071b6625cc26881c308da33dc6218a291f9e12ba0f2c46f03ca50446e941e588de079426b8dd483cb11bc63981e510ee22343f98c9b1376237c6e7846f03a629543ef8dd719ee36ca0f2c46f03c62dd40e9833918e636f40ff82370d6a504435b84d7197e193c32a86651ba61a9c2f586051baa23940cb81c10b4207ec6eb83152bc20f4443896ab118a36cc3f987770ece1b1c264872b104a11b49d68d6125ae0854114966b076625ea0f1c46f03c6079c63941e388de31cc0f28dd303d2078c65f88b9047e368400284b3118e36f46ea8cab041d08fe11f846f18e659d46f6423f88de07a46eb81e3197e074c6398ac50d5e231c6ea82411b7a35246d988cd047d090623781e91bae17ac0f18cbf03a631cc56284cb110208fe68187451bd9085e6de820f8fbe36ca0f2c46f18e607946f641ed92be1afa0f2c46f03ca07a40f18cbf18e649d466e87df11723684107800483cb11bc30981e91bae078c65f81d3067231cc6d981e524ea33740ef88b92456368407785eb27b21e34a9c8dbd145621dc10384931f7e25cc59f859f0b9e07020f4c46f18e622f40f3d2751bd9074e2378c7303a62dd40f38239197d079e23781e71bae135c6ea81e91afa2b1410b81ed0cfe5c6c49e8cdd069e36f43f0966b1ba636cc43786692889085e23781e703d235f46398da1000a270c107c4b31b79079e45e81e683db11bc6398def03a711bc6398d7d03a632fc97c8dbd03fe555c6eb953b0382135c1de8dd483a711bc26b8dd503d22ae40e941e988de22e421681e788de35f456295e12b661c2c3e38cbf2592074a0f2c46f181208f463941e388de105a0f0cb2f036214ca0e9c46f181208dc63940ff89f622f41e895e10e1603fa0e0c46f1ba1066639d85ff10d5061e23788af03322ccc11e8186833f130439e418788de2f040cf967508de22bc0cc8b330c0234140e08d0d08de22bc0c386a724ea07244638d092aa607dc67e41c188de061c4578d050f16066428b8b33112a33b41df8e3d0f4e03d47fa85cd205d067e2378bc1033e135c684419fa4ea11bc457966b107a061c44a842d0332067c31b8cdd19e610ec4568877143e28d44448a80833f11bc45781991666036c41e87552cd6061c6818895085a19fc68389af0fe629cc67d819f23ce0e9c67e419f8a561ddcb3385bf042646320ccc46f030e06645e0867f09ae486c3598d091a0618145f38d04833311bc457880308de061c44a84d72a76486c68480ab1a0a340cb3588230ce217bc0f0418788de061c68595971a1259ac3aa81991e9611bc68185f91a0e14ac45e95e12c061fcc8d786cf0c0a34120ccc46f115e061c6818d0b0a2e2ccc0cc8d072bc20f443f987772a39066623788af0a2e342cacb81870eaa3424b358673033222f44388fb7081e089c41a9002833311bc33988af1666145c6859597030e1d54684966b078202dc79b8871044d061e237867b1c0a342a0b6c04500920cda0afc01921a60aec84b415188de0eda0a5cf8d1e9e0fec7d541358e761312093d16d22e616e44f8410385120e3a07fc87d04e903b633f8673146d03ae9ef824b1526074a014c0290789039e6fa8c6081cb31e423a8b96819f36cc6dc8db5191236ea05cc3770e81023e43b820707f1022622386a501ed02163d78f9880c3073c1ba93de80b7512c6ef4019a84e447c15190b680130064237800907a20662018c03b26390026018912100b60024030940920810186018813f224100260308031224200248ce900d066604d435e904080b7053c7d3403586f257e2018c031006a3e9a018c031028a403201ac035208200c4004919d00b61af409382d90669016e018900d0296464a01ac03102664032018c03121d200d47d3805b00c317f48c9405b864a42e4004919d136e440400c805b2082018404284030bca463c61d886c810b163c2c29197113a463a030d0b9054246cc96e915d126242c4205825920f2463c2c2863280b7019c1bc85db27cd00d6004919d0032054409c919320820de42ed85cc806300248ce801914ca3e9c2378031006600d409c9040806b1cac55d87f9066900c6004919d14ca32bc7d34009806a464c030900d0296002402d8fa708de00c400c808505b22cca042c0351e81016e01a9193010a43a479a80090632016c8804085810a0224890927f006a1a1c8c94089806a0b5a042c061201a00d48c9803100121e0400c9041017a172409b81e321d202147d3805d19de440418c8f34810b092402482cf011d018601a919300120c9479a403580c23e9c01a9121029e02140188009003245740f48b33033203b4acb8d3104be3dea042c035167101862378009006a1e04044808500ce00d403083330f0224743794085806a01840049121003202148748ccd0695021682091010eba00c438e922e80c3002491e900d006a44843c08085208204d4030808985ba1bca042c035001201243c0801900ce1bcc16e94d8806b002418c80352201018601880191665016e0188009064a128405f900c806b00d47d380090032016c16690e906a6018409c814520824034062924680c311bc00c83a516ad016e237803100120064192900d028a2cca01ac0310012006416c846f064a403428b8c368063) (q (ReplayFast.packedGroup 6 0x100e237841a87f311bc68c41df88de077a1fbc46f2af90f862378acc879b11bc53443c188de2a621dfc46f14f50ede23783be874f11bc52843a388de36ea1cac46f15610e3e2378c74870311bc6ec437f88de368a1b1c46f1bb90d7e2378d7e86bb11bc605435b88de33021acc46f1b690d4e2378de0869f11bc5fc434d88de30421a5c46f1b850d262378d9a868f11bc6d6434588de30021a1c46f156d0cc62378c66863f11bc5cb431588de31ea185c46f1b310b962378bf085c311bc6d342df88de2b7216ec46f0a190b66237850885af11bc6ba42d388de3602167c46f1ad90b262378be2858f11bc62b42c588de360a160c46f184d0af62378cb4857711bc65d42b788de32b2157c46f198d0aae2378cb0854f11bc5d642a388de143a14ec46f0a0d0a662378da8852311bc6c2428988de3712140c2e904ef2b9c0c342759ec60b940c3427188de238a12dc0a9038109662378c612822369412c8b61278607040138bf1046e48d4658953b1b450966237927501cd08fe2f697130f562d7a10dc2b105864352105c46f1b7d07ae29f888c834720dc0ea92ec820f02b40e0405b88de041c63c8d8300b62dec11f81a304b207ac66286070382051c6f18cf901564dac4e48fbf1b8628ac3ef820a83d711bc12c85eb047e068c02d8b7b020e360c63c81fd046e181c60781c10a862c7c3c789b524e24f344d289f71b725adc0c381eb0e7622e46d8821a84b311bc11f805b16f631e490d922b2cea377c2e88c0e84af11bc1108258847f11bc02d8b7b0c0a08fcb3a8c0e848317e40e0423f88de34a4237805b2a762dea114c54d0c0219ec8f591ed089e1a542d187a30e4e1c7c3f78787042f118468d420baa7236e202dc46f18f208f4607973108de31e411e8c0f259211bc11481a318f2085c109823d181e041c6c18de3047e370c6a5820b2a92289c66e81c123fa016a11fc46f020e360c3c6822903460e7c63c8239198a08f460781c90cfe2b5c3ef91db2a5636e426080ef2a72038c515818710ee25543598b3f06c61d1417684f4845311bc63c823d181e08e466281071b0603d4aaa8fbf259228ac6f18d4b2a7215146e1421788de31e411e8c0f047233140838d832592378c002878d08de04bc083867f224e1acc9648ad70e8a036c1df91231fda1e9cafc9549166218d2083c46f042e2dec63c810715ae08a42828d14842f11bc0838217198a31e445e92751b1d08a6af083d1117a1c2c247421ba822377a10bc1470a0a043c303954482fb486c0a3410788de085c05581071b8631e46f181ff041621bc10d8c0f0452068ca9d817c845311bc4378237198a5c8c90d8db90616070210dc46f19ba1a9cb3a8ddf0c0a183427781a2842f11bc10b8b7b1a2a11bc10b8b7b19fe11bc0838dc30156085c6f1821b1b72260c51391fd09b2082c4378b7b03fe33746ef822912fe068caa48dcd038108a62378ddf0d4a041c6e181ff1b16354210dc46f042e2dec56b834f19fd082e23784b90966369a0d1c46f1bb5041e083846f045202aa0bec46f198a31e411b823909ca18145bd410788de041cb568de2820f11bc0be8b7b25f2041c6dc824118f105f6237817c820f11bc0838b7b02fb08fc63c410788de2b5c0d18107022617bc6ed410788de13cc0be8c7912f25ab44c583df07c212e46f18ad712ca068c1058113021a041c12b8ddb0dbe26a44fb86a70b421e2c4d3898f0eee12c41308e2f00a617043e98291030e086c15782c71e89095e23780ef02265aec6ed417d88de085c0be823f16f505f623796ad1bc6095c3c58ddb0c0a05f212bc46f042e4be4b5680ab1bc62b5c12b417d88de085c0be8cc504b308dc272417d88de13e424992f902f9095e12b82411b71095e23784f30346262c0778113021a0f7c6ed86df083217bc4d392710eee1f5a120c46f198a134c11b921b09ca07043028570847f270c68a42299172171499e421788de31e2107d21b038105f667f817c83cf097c17541a188de20f40e08579088e16b20a3c46f2b2e22f493a8f4b1a22051c6078c79047a05f4a9d85d0828f11bc7a595e107a21c2c3f988bd2b2e151c93a8bd310e207040a3953b0fda5aac70288c50d6e1dec32786510caa2f3456787a50342239440f872b2c3a1a84101822903ce05a40b2874d065a159c39b8d231556222c8ad41e791ca144c03c82690f0a079a0a3c46f117a49d47a5820f038205f40a38217117a372a0a3c46f028d085e2378a4902fa22f493a8bd308de565c68895e107a21c2c45e887109021d5c2d28617101e1fac36381b719aa085c64a905920da1224832421788de2e5c5818c60841f11bc0e0820f02fa13f4acb953b17a6578445e8dc3259250446df8dad0fe630042c68d10841f13f42378c6f117a49d469b41e984d20cda0f3c201030d07961d2818683c71d140c341d3902a00865578020838311bc0f18b75041e54ec0e081e91bae079c0f28c0903a631cc93a84d7117237545ea89c901de205c6de420f88de079460481e316ea32fc26b8ac91ba907a623781e5259230220f3c46f03a6132c268821683cb11bc63981e71ba6065c352860d03ca22f40e9833903c62dd46eb88b9118e37544118237197e54ec3d381c10ce22b144e48dbd0fbe36cc26881c308da33dc5ea8cdb145203bc3f989d712ea54ac8f3884f0886198439983c30bea) (ReplayFast.packedGroup 6 0x42a40ea97231761018e42b8aaf10aa216c0318157039e011406f86df0dda2b4c034406390ae2abc42a885b030e0064004935900c6094402787090be2037c376806702f61f24059815b039e267c43f81948167456410d8f5a80cf022c3928a030f5a00044b8817280c7061c1978b6915465bf4392860b00c64a1c48f82e480c710c4214804d043a03aa00ccc4d016600641948635060e05cc031818714321c94303894080c70ca403380198652313403180b525ea02dc03581870032163c2c886b2803300640af90e6816b018c444818702ca0114626921b2456135c42580b51b2a50a4688875500322a9a031c0b3189a061c07e8307074240a40318141223a213448e406380c6427a07ec67f02ca1aca059cc4d0652061ca048a2d1432231ca6d406380c6447a033cc4d145a061a031c2bf2221017e2cb8bf3038101760e78934806f08e41834033882606e2007c325064e405c07e92a5202600cc0078f3702d216bc80a400f86320c947f4805f1fae030407e92a5202614841228327202e402c02e803700c63fe424490bb129a253c007898902f23f6c691901b07fa12da031c32501fa402c03380632b7202ca033c03307520c9402f8fd701fa0c647f483e515963f9c1aa8a7d201d018e0298fdb080e402a019c319064a3fa402f8fd701820c9c80b80fd254a404c37c85210eb60914805830700663f9c0c8835100c627944a6929b24b6019c79b8177006e0054029800f1fb6064c20a83fb0a62406c7fc8081280210cc13d4067864a00cc7f3819101fa402c65480b280bf03f49528325064e405c18c8fe9020200cc7f383b70266017c0338f3680bf057419280fd254a04041db837920320c647f48327202e1d6c0198fe72026148437c813312a6090c3ee871d129a4a6c19c819102ee017c00a828307d60f1c7fc415d864a03f49528101076e0de480c83191fd20c9c80b875b00663f9c80985210df204cc4a982430fba1c744a6929b06ea0ce425380671e6e05dc02f8015050610cc1f4410182c2057480a85971e6e15ac0e040fd864a0c9c80b80fd1fce00cc0808fd702c20e2c0de901482030c941f783191fd20c9c80b900b018204047fc819b8912497c85d4101864a03f47f3803307520fbc193901720160c647f48101201e12141ab4101a016214c22486dd0e560a5c80c801d0de20fb44a78481244d03f61f78319064a3fa419390170eb6402c0cd81910902121409783a9201e400c1fc8fd701820d4403189e5129a254494d8905020203f42f78221202a0a740b484331e6e0ac413d43f9864a0fbc0c8815d08123cda0cdc3ef03220c641928fe9064e405c3ad855513ca3f5c0ae83f883230edc19283e504d2102479b83191fd20914193901720160ce4099894d129e1554033929b13222624240848509123f5c8078ff90182018c1bb87e30c9a40647ed901b20061c74a4486f7050611ac3ff8805097e1b340cd819087cb0c94193901720160c647f492a50abe0edc099894f244e0c641928fe9064e405c099894d25360ce48058481090a12248078ff907ca10cc1ba83771fae4064031871d0505157e80983a915960d447eb816102ba40542cb8f370aca07021fcc3f91e6d00ce19280332016157c059c0b32035157e8058d231fb6101e203900286af497c1ab948f20320e2c7eb4033864a402c18c8fe90abe403c24284b7130a49e41ab80332031157e1b783b688130c941fcd0030562061a0bbc3b7064a4a9480980370a4209cc36a83191fd2091419390170eb6402c19c83f909021214244900f1ff20dd41b783eb1fae3f9c0bb80c117510fe680595b920363fa44ec894f131212dc059c4092005019e4a78989064a402c18c8fe9064e405c02480672b8e02cc34183f90aaa32a480d83b7096e0de42048af48aab253c4c4900b07de12da1fcd00b09021214244900f1ff20dd41fc87e303e504ce3ad900b067227644f284851fae0dd48074125860e123c7fe814502663e44092903288bb11747d74549a06604e47c842e186fe0a645ea82e08697082c1a58bd50511151617f84968a7f0c5c19a453d8a9a0702299d3010381149626b805a8a2f55240e045158e661cdcacf81c08a2719ec0e044c39f8607021c2c38506f20cb2185c30b09860d220d7c3d12bc21c2c45e9581035e4c52152d171054a43c2288c56f06c5049e31481268a1f0cbc0b183348a1b19ec2a68d0f1471142e3b296c7035600b2284c315047a0d32283c52b2705140e18a834d08df08dc15740cf88de033a073c46f01cd1166237845881cb11bc072450188de5b3a27ec46f101513ee23785f689f311bc28544f788de170a27ac46f0f29139623784e4806711bc01944ef88de38f21dac46f07690c3e237830e897311bc25c442d88de10b226cc46f0aa912ae23784aa860f11bc18340ab88de02aa131c46f04c5134e2378e06898b11bc3a544bd88de29d2257c46f0ee112862378c60891f11bc2b3447d88de52021d5c46f075511d62378a5c88e311bc28843e788de0f9a1d8c46f07611196237879688c311bc64a445b88de1522226c46f1a7911162378d34888311bc6a7443f88de335221ec46f1ae501b6237806c887711bc25e443788de364221ac46f0ff5109e23786da884711bc3c841f988de07e21c8c46f0721106e237868c882f11bc354440f88de1a42205c46f2991))) (q (ReplayFast.packedGroup 6 0x15c93387930e2a00ac007863b01a22214037867504924a4424f841f27ed02a60b7830680df499c02b863b04921e4c2ba885902fe040c03780a90059040e195800f00d6006206bc72b15cd034631d82490cea02cc44888710aba153c948885902fe034431d86750c0e5034183819100b6097c0c383b5125a1ce409c8f8481a3153c42c801900de02b2059c8131052218a007c4d706320c94193802b24ce1e4c33a80570e2a092403580b3193e09cc31d9299112622448f3841f12161a6c438855d001e030e4908926801f153c0c3805b04924a4439c86072b16003c18383b701a2030c01a89dd01ae0fcc22b8445024903461b880d70525030e3988839091e05147cb40b3864e00ac933879300ae1c54137824900d6097c1d982db074a0c1c05982f3112622448f388710aba340406840b387660e9416d82cd04be0c641928327049218ec06188bd060e562c680843b0166040c32f843f26921b5c0ea875f02525be2059cd012b16220c1838675087602cc081843f25f61d7c24887750d3a146431e84ad24c6112a081d007028a3e6a059c05b1a02562c44188b9101a0c1c15080d10ebe1dd434e85a701660facb6c814f020645f48bb90fd21be40e439a84f0829f12841a48299159627241bf40b39a02562c45c8307031600b4a9095df01de04a44cd8abd098202cc170810380b611cc27b800509660d12059c0b301cd03462a79349087e0b64190840f019b08f425540c38cea546452695b3112e02ac06192fb043e10fc16c818b04fa45ac1858aca8187153c3308c8b0e6100ae035802b03dd02b619982ef003102a634480d08057499c66e82670f2619d404b824924ce17a41798cdd0e2a099c3c9867500d600ac0548891064e006406680d081534d748ff9359128e4e6c15082490d361a7c43a887110ee21cc2ae8c9d0b5213e40af877f278e0c1c6a68319059a0e9406180d68057499c3c9867500d64d648ff82490bd2337438a826727360bcc1508325065648f406f940b019621a4abb802b23ce0c1c43a88730aba13e40af85a902060ba4b0d9317084e11740a7902a80d701ac05492670f2633740568266815301ac02580a905e61c4499292a90b0a162420e819319ba0f1404c81f302cb184c43481c7090e0cd2054c06b015233746c69674815306541e2806b2882012c0de817b037202a404c80ad060e13b49eb802d030e0cd430c8891253221dc321836d06ce2de42fe816503ea430420991b8837306e40dec06b009616146c6853b0daa479c241826282f701ac0bd80a9037348ac98d417b80d605ec98d86790d6505ee025802302f648ac0dd417b809613b403580ad060e4a641db840d02cb128411c82f7055501ae025806b0a7236342c486b280d701ac0bd8165245505ee0bd819500d60cdc0b4922a816f084420894d280d706e40c3821d02f6510418380b725fa1614035847b0c72016c39c85fd037906e60ca817b0096086c27683a5037206540bd804b0a764c94b808ce70da6479c29f421b832a0ecc10d421d832a05ec02581b90a764c9498d86d9146a4a643098877043a088428789d301260324375422189da5c0467383a50c860cd210ec04b0a761b4c98d8ba1016e143c21c821b924648aa0fac61d055243cc3d590f483b310a451b8430837b0a9486041b98b1216143594195893a364cb94419391124cc20c8c3650c7505eea318926816b231c05a4177848217ac9a5416b85460f4c16e40478392245c2548685008e045a0b1c60103810406181810082bf130422c8445242211020aec683038105061c480ea826708e415541018ef60cba07ec2eb030e1894523878314ee3d7205dc7230e3e179a05ac73700b502ce8af907107f64502045c4c9116a1e82043c5990381019e11b82aa80c70b0c5c8401982d6006202fc4b506fa0066692830680131d4c370848e8003061c00080190012017c0598063060e01140c383a101b2022c059867f060e08e40c383a10032002445c80d900ce4f5ca0480bb0192113c46388bd06b61acc02d847d000a161439c878b07de463488f800f216e212487f8ab501ea021a059c84d25e9022e0e095a10e76447c00781d880cf0724022809927ae5024012805c80c7006400481870002017c03182c103920f340228b310132502402e4063803200240c3800100be135c0c3805b0e722cc49eb9409089e106c81f405f860e0e8402f8635223e1eac033838b2245017e18383b7064a07d41b8837300be1eac7d481392085017e7d28139207d000600c8001030e017c03140678f863dfc15a90d280c70064004818700c628ea02fc00900c6059c02f84df1775018e0b281630df900060c3801900120004033806310b6215c059808b16d21c943a88707016a335c5e894cc816b548c07080b48117314c627808b02f61ec47d482ad21d502d61898aa3123e10c417240b3955e02cc26286b2816712a4b8481c70dbd019e031816510b61aca031d21b0ea9000603196150eaa00040ab8095039e1b7a000c0630eaa58540c380190012019c128804f11b2314c2ca800101be1c84376857b02f61f24059406780c61d5433d8187016a03f4330806716d103f60c380b500c6299c00c8f5f065e2864b7e806704661154453940e816b196c34c8e6b1bfe2dc415c8eb080c7061c42d885500c6058c6298b6900ce196c34c8b7080cf) (q (ReplayFast.packedGroup 6 0x157432187150e520cd207dc0c301a254ec183801f17a60e7c21680f50672111c0db846101f6016c0d080e681f754ec18383c50cf6153430082291a1e036c2fe8fd881eb0f1400f833904f2231c02b830f036e0edc83140e397a612e2068c06d003e038c0be87df01a1038e03680c301360d72061c06d003e0ce42ec87df0186034628084b88187007c3ef83390bb20f14a9d83070972135caa4805b03821cf42608b3d015b0a642598288814f0704303830680df05f404d406d89ae016c2e3801f067201b40c3806f07a222f45e987770f1e17bc1ce87390faa27dc938955526d6109c9e181c080df01b40c384d700b6171c19c843b015617bc1ce87390fb221244fb80f524e20c1c9b5820e80db135c3c7806d07a222f43bb9411088e330c299406d8bde1e3c26b805b0b8e007c19c80ab00da01bc0e0854310764dac39b866d060e26d4b5b89a5069a36c42b68237088e14a41578673129221443ef881d08e6053a037c01f24360c1c11e939b069901b626b80ab0bde1e3c02d85a11046018c0e0921b003e0ce418380b1047a4e6c25587df0721018e41185430e6e19b4b614057867626f41e24027814e0c1a00fc063003e015c03684d700de016c2238cab067202b4564802725920abc1d788cd030d02b622386a500b6209490d81c10e6e02b4af087f30a0d02b6061805a80df007c0a88063003e0ce433f806f038202b470282a2815b0c1c11c8339015a0efc0d740b38a2a061a037c30700c6135c02d805700da111c00f80d10166033c03740d189ae016c02b806d088e007c19c82a3019f5d0c4d740b380b62cf411c83bf035e0aba036c057003e018c05981c100da033c02d959701a208dc1a6953914563efc0a88257163e18141ae40d1877e09e2061c0c3054e0abcaf19652819f02cc031883d00da015c00f80c303820a9c6ac835b2c760542061c23708b60542036c0b3038219cc02b801f00c630cc02d88250e6e19b403695230fe6211c50788df2a723814157823915920c1a036c0b30ce6015c00f883d01860c1c93a89b12c7648ac2f588bd00d9030e05987930382015c00f80630bfa3374061826312be07b492b853b1166414a061c39f117a01bc361847c8167007c03183391e960a8c056c06f2a92486c21d87a70252109c822406f89a2133c1574057803e018c45c9411085a22e402b92c9118a1adcb5587810bd61304037860502a101be0e084d303fa071411b8b2906b9015e45c9300803f007c45c842d2602051a00fc06f060e0e7c0318339015a19cc00f805b047a3d2c02b81c92cea077c69385eb01de337413183c5000a119c10a80b3038220ec428890714520554a9c807b06c64c0c08b40b3867257e4300843b0b9a401a02bc307069a134459e80b30381007e33983070672565c4638279183a515440981ed0d62009400f82d9097a01acb3f8056815b01bc183823d00c601bc18380ad073e0ce406180cf069a22f41e886b10eee2f5c1ae40cf8cf60c1cb3a95492592135c3d3843b05be0d4c0ef805b01b617346558ff505321d141db40c380c601bc18380ad0cf60ce444a80b30392077c07780e326fe061a059c67b060e1acc30083ad06b902b60e080ad09a22cf429240ad8382051c11e839f05be0d4c1a6867f2cea135c02d82cb1956061c3a2829880df486c2928147085a0704a9d8063104a1cdc336806f141e597ca9d83390382051c216843b00c601bc4fb80b30eee1cdc3368825141e213c2339367030e4ae44d0883d155e030c2a185f3255a30c42b6807b073214a43b985530159030ea9d837f06ba19fc28f40b38e6e17e43e9406f867210ec93888df19ee4dac1b1406380c6486c183806300de55241ac406f80de0e8c11c82bd085a03d44e48347047a081c26b834f260e016c2608bd480df5c44031c0b300de0af445e927500c502ce03782bd01660e8c26a842d03fa095c3028359125603ec325955e816707e4037c1c1028e0e8c0598307073e17fc0379275118e02d402d8a150982132c249834680df01bc18340b3828e0e8c21681c10672135ca9d805b019e0d64336873707ee2a441ce85430be6275c4d2818719a6211c68b856d00f61fcc2948773079202b6a9189b9087d026e11e830680df08f41a74063846e0d3a02bd01115b6411a015c4e9046e0d12004c0c3001e00ac93387930cea1c54124806b0166002444b8057111a21c4037825f00b6061c055873922f6018c89b406fa4ce1e4c33a826f254a0ba40c883ba80af1e4c38a92670492002444b86750166003c015806b193e2074174828d0e5a1cac21f92db0156446a004c2490e2a499c02b87930cea02cc007802b04de01ac0048c9f103a222444182e900de4a443af80ad222619d48e78c51013622ac21f828507e2480c1018227025a1842056c3330ede0fc2037c06b001e002464f82e911062224933881d05e6092438a80570f2619d4059802b04de15d4037810301a210fc14586630dae07448e780ac82072224395875f0ede480c42c8333018e061403a802c81a32224068406f9112207433a80b300de229441b843f01a345d454387b10f8645da037c2e90e5a222440e899b050a11443038d01060e0fd4073400984921c5493387930cea02cc007802b00d601bc3298009112215743968280801309243bd832b0dc2181c1838d390012097c21f406f80d6) (ReplayFast.packedGroup 6 0x4460888306820b041418340df81be0c1a070c0e1060d02460488306813b027418340658d5a019208ec5fb0b0d045e0918f8e80bf0d9c02f4109849a2b42069c4a301a5040e3f4868a81f71e749d340f78ab614da07ac55b0ea903362cd81c08187164c0e040a58a6a0702051c583038102862c281c0813715d40e04099814a070204ac5810381023604a81c080db02640e0405781460702023c551038100de1e2849a80571b8c3ab95b2803f011c036801f00de015c01584810672011c16e847109ae02343028037230617e428b408d80b6007c19c802b008e015c23883072a92070459e809b055d00de023801f09ae016c02b842d067200ac238860504ae086410a954908b648ac15781c10816111c41185f90b7a19aa00fc057003e00dc02d80a1137a023425c40a18056120419c804700ae0b74238806d003e03d44de8500806f015c216804700da028401b835a8143028401580fb107a015c216804703fe02cc0468cdd0186111c32e860d0d4a03dc355886f1a96289c51589cb13fa167c2f085eb0c0a4e3c183408d805612cc023808d0555030e00f81cd019a19fc97681c100560ce4023805708e2030cb5b8307167a11f2066c0a1107a19fc00f81cd00ae00ac2408339008e0b7423886590c263c14223843b0166033453981c0814320f400f81cd0056120419c804700ae0b7423887a716ca02cc05086591e02117c38f92b305a20b540a487a28143015c19c87a7016621ec5b2802b01f612cc41e867f003e07340238471186a1e8c3738a450142098c9f040a1867221ec3d381cd0cfe30d45b287a30dce2914901839709020b740508187018608ac1ce865d220644948a683b70d8204240c440a18f4e073433f8c350f46480cb5b80a104be49a44f340fb907a19fc00f81cd00ae00ac2408339008e0b742388ee901ea02cc61a918501f646245b287a32566585c9018c8f2cca060496940fb80ae011c216878d01ef00dc15740f588761e9c8c44037957200da066c54d0c022bc497640b38e7202ca02bd2c9003e20dc45e92db07a21dec3be87772bc2565c015804700da4c040e08547019a137440e844700de16941268056819b565c45e93010382151c00f883725b60f443bd877d0eee5784438802b09020ce41e2861b0d8e03343cc875f088e015eacb805b0e6e1fcc2fc80570b0e0c1a066c04700da01be037835c80af1e6430287f122a2464424491048057011c00f80572b2e0d8402d82bb04720c1c564802a813708ec1a64057885a015c036808d046e0d7401b8ab90a49023601b860504ad015e023806d06b60aec157842d019a001415580570c0a34ec353805b1046023460c80f518ca0a9a046c04700da58ec1ad4057808e0aac036835b10ee0efc00f8339060e10d404d82a70cfe015c3008d3b00b6208c07a8899044e28d40468ff109620ee41db833509c2567a07ac05b1832188c35287fd19d202cc07b4057808e0ce421a83070f1a0efc00f81c101ea016c13c88c700ae580c1db840b225503d641186c50cda1cdc4fd89d71c76345a066c047055e10b4066830702a2007c4de805b10460f4c11184dd008e01b41ad83bf039a19fc1ec8a3108d233745048295005a130460c852727222cf435286690d32289c0e08c3523fa54bc522842517890336023806d06b618140669675054d0336023801f077e033460c82af137a016c411842d243615cc0e040cd90ee2cbc40e9523146a075c92b40c397f605ac5f4406f846e0d6a023c06d003e011c03787df041501be0368047019a0d74061806f06c5030e0368047019a0d74061801f06722254265878d085a5c7c5138a2913ae26f402d88230736061c12f80e307022cbc40e81b12a462f6403581d524564c4c173884308920a2c22940e3a3fa065ca25823d01a3070490d8306819b007c19c85d9085a030c00f806d008e0f8433f851f060e0ce42ec83630bfa10ec6a58a2b137a27f4b3a805b25a2078a023c0c3003e011c066881d165e06c40d481d5155e045c11640cd819a007c4de80c2819b007c061804701a2016ca9d83070672038c07a8d492a9203340e040f583aa20dc1ff81470cf61534ac5964f03462d5438386170b4a4d12071c0f513d6011c061801f01ea4c9c03d80d1088e016ca9d830706722f4c6a480fb0382038c284819709562cf207dc06b2a7619ec2a686010a1a08a42c98117027a012448c40f5803e030c02380d12a76552499740d1aa76075433f83d50aee4df49b9822d03564f5c08e811705de09245578335111249d2023c0c3003e1a64aa481c101a219fc2bb92cd26e606340d5807b01c620bcac2804700d221e2071c05b2ac6111a068d549028e0704a9d8307040e030c00f8339137a016c066c509019a2cf2061c01f03aa0f1406180d12a760c1c0718bd3073e10b407a805b01f6184c339958902065944a9996330fe61d7c294855d0b461a841039549015a07043c685ff289227ec3624103803e075406880fb2b1219cc30980c3078a040c2a686012b5e490c10b883309361574ad695d88207007c0ea80d101f656243398613018654ec1838bd3073e10b407a805b01c60f1419c81c118824d0439b81032a461d7c2d188750d42081cad693052806279c056878d167a3f1c03f84aa820711ec1e783c50c660154ad6810311220f8c258410383da184c1e28877110a)))) (q (q (ReplayFast.packedGroup 6 0x11c0ff8160808f08f426b834d003e0b24289805b0d66058c1ae81fb02c1006600880490bfe00643f980470d4e0184041806d047a0d3c1a68b0b01b614ac4138667171a0d74696800b089a10f40ff886f0b7a289c3139217031a084cadb849480db5d0c00c4061abc210b2023c0190fe6548c3398961036227e438a86d50022012400f823d24560b240978d2d285d00660088049003e08f4164834f00322c2c9159411025e22e45248d2d069a002c4c18827145210dc4eb80b518a9006600f823d05922e344cb835d1376292469688df085a0062022c877103a2cbc51a9523036227e200cc43d0699004600f804900220b3c1e0867f24ea22e426b8cdd1c0a016c2239675052219a43a2818709de1ce423592c30fea285c09a921f141a058a008d27511720724102867f0092004400b8249049a0e54057924d066a286c2fe83990eee061c26b8cdd1c0a016c22383f70e7211ac334929480230724102867f008a0064023801100ae142a023c06103920814415802d19be0dbc036804700f101a6036802c808b19fc49e818707420724102873b0102046c40884a9122e045439e81ab22521acc01686990d3a04bc034811910aa0ddc022411b8cfe24f40c380810e760e840e4820501ea011403082f70d3a59d409781212b320ddc08c81ab0c5d011688f8f85042a3fcc022924c815f009400b924d08ed027617f800a8107007c0c94049937a020c02484dd013a29345cc409d89fe075437440498106137427f81d50dd2020c4e1800b09fe06440b481d5013a0e9442e822f04665b74441869d02360de41b8836b0eea05d43fb8049015d05d640d805b030e1ce4985847f04561cbc3f8910304920f9c7b290a68093012419a409d82d2020c19e81e1088e1a9402d89c3001607fc98581912dba08f41a681fb06b902263ef800a810705a400f82c901122f4c05580828113007c0c68197165e0b4a041c01f17a60a446a481690592016c0ba823d00b6208c005801f0592034439b81950d6648ac0cc808901061fcc0c389b904be0494070809c832b07fc0a383bd026905d600f8bd3052205a4164867100f606540688b4b033205d409a4199803e19ccab182d2832b007c0b48193847a0b220b4c1d5003e19fc5c187df11c24b340f9800b15e60b4c0c681ff07820a4430686a510be05a4355886f098210b40e982c50d6619a49f785eb144e28ac3a291fd139627f40c384ef0c4e1ce42d587da80330724102815d03265b1c0f881ab249a337c00c4193839208140ae805700da027c016418b8d3622420bfc889092d05ee4bc800a82c3270c005413ba6ce061a08ac67d023604543b98811013e2c1209ac01f06bd03b61d284c909c61672066c14f02260562064caed0155000e25b8987130a490493c968f000642ea061c489001502ee064924c813f069409d409d923202a202ec0c300d60332006c1472455002e0058513013a064a005c17b09ae02ac02d813500ba002c1a39653013a285c0b0921f0019002e26b805b02f60a2441180ab00ba02742fc800b030e0e6c50b921f02fd002e04e816102f60a2409a84d700b601743388b4b04161cdc41180ab0686076c0bf8125243e285c68b884708e613a43f98349003e002c4f68bd909ba097c16b809f01da044c3a48101146e02ec171849a82ff135c02d813502c2003656f922b0019058626b805b02f602ac14485eb028e082c3c585a100c504d626b817f057601ec04e84e9003e0b5c0a7805d031600340cb817b0156016c1a18135032205cc0878187068e038406f81cf08da2f940b04193814e1aca0c5c343031609e402d418b831613a20c8c10f2a81062e0bd82891176208c02e8671047a077491580a7028e308c1054185a39e49320c0c8bd12be225a0bdcf4b030205ec45c955109d2007c16b417bab2e2a940bd8aec83030aec0bfc4e9046e01720bdc09d2b2e016c06780a6823f0f4445e95570d6e051c2644059a7da06c46b29403014a016204ec05d047a13a202ec3450cfe381414484d700b6208c055809d09d2007c11c82d7057607240bd8347023e19b45f3820b02420174acc822d030e130434e96c9141e285c46f921f113e514c0cc411f868a135c02d84e90cfe381414488230156027411c82bb02f60d1c0e486b302c6082c08f80ef027e566411684c10d324d4c6a98bcb0a8218fc50789a90eee198cb6492ff25321f9ca0781870a52041c043411f868a19fc70286b302c6027427482390576135c1a1819f069501761a2812124ea07242168343023e136402e8349118e02d4693805b107a188c41e800d0ffa02220bec7330e6e1ce40c38285074a041c174417b868a007c57982d682eb051c3594173821e00620b8c10f01c2006209ac14f013a0d1408781570bd604d4053416f824a079a04ed675014e59d433f81470416135c02d8be725920a22048c091013a0724087805c82d7041402e4169839a024404e83d500ba041401641678a0a043c11941618dda00b402394f6825f04bc50040af825e02ba0afc12f076d056e0ba830682b305c4183415782e60c1a046c08d060d054612d8306829f0ea418341478c0a0c1a0a2c15b060d04f60b083068273059c183412d82b20c1a094c169060d027e04f83068227044c183410f821e0c1a092c3b3060d024e04983068247055c183410b82160c1a086c10d060d) (q (ReplayFast.packedGroup 6 0x16600883c5117a0f443cf87568093004433f82132ac608e403d9359055500a600884d700b600a433f8e050d66034414c814717ce0dfa014c01115aa135c02d81b708c200a406887370bf214ac84390810e0e03da014c011014e051c11f837e800f0854259800b10ee00a4030888d118e016c22387fd000e26bc0684007801621dc44688c7088e016c3fe806124a647f4508965d030e32ac311889100220f1400f805916b2012425881b70e2e0a347ef90572a060cac191908520a2416c38080072cdd016602d8cab003e0b3c4e1823908e9012600883c5003e1b84a8587df00c900a6259800b0052135c22340298fe6004402480290ef61df4444832b24ea06dc26b89130fe203c2014c6a7003e54641e888b9118e016c9298cab23fa2844b2e818700b200a40348291059e15e4411851318ca0b2408392de80d3546446382ff074a1b941978223009e493202cd5191172231c02d857901a101263f98011003e012402c88b9118e22f4444805b1226494c65591fd142259740c3812506660cdc4f18397060a0984167857912fa029c1f84059833a00441e2801f24ea06dc7f0842d01fe295400c40498fe6012445c88c71112016c9298cab23fa2844b2e81870472015c1d289e280af007c16787df056d01263f995190eee011e08e853280530044486804d2499009602b8068802301240128029015e01642898011003e08e404f82b70a66011c0c3810704be5a4c04b88e1005a0c0450d832f110a152a023c0590a26018c00880250472012466e8c190742011c1ad81630d65018e45c86b48053020c1cc8011003e018c15b83bf18320e940c3808d06b6011c014842c808f00942fe8011077e007c15b80250052074c157805b0f1619a439c87d90fea27dc23588df008e296c005408d809201640b1967480930124012801100f1020e02480250022337403cc239054d01be00f806584720ada02cc02504720164024801119ba0a9a02cc0110092018c1538065030e007c02c82b680cb009400880631832012415381d300030a8407a805b0e76020406d9563042649d4000900a80c708e401240598cfe027cb3a9275004a5a4c04b83a5015e0e9412f802d0602286c197812f0196031c44280fb0d42185c2584049847a0092023c011003e0adc4bc82bc805703840f44029917a00acaf04025802200940a3802906b608dc0128147002200a41ad86a7014e135c02d87370bd60d7433f92c919ba02ac1b18447135e29cc3f98403008b0114347828711a90116295860d00ca002c8f38777179e16ec0c689ad13da275c09d4029803e00a402292c9117a578416483a7005501160148025014e150c2d084d700b61cdc33685eb002202ac02282af069a19fc66e84470c1a36c453989a108060fdc0e293c4808b1e2c0314029804a029c26b805b002248d42238673008a38140058bdf08dd0096008801f004a095c15b4025a4562bb426b86b7029e59d406886b300b6111c05a8665004a03340ac815b01de01ec2888b4b06ba065c9d740258d66199432886b701a202d491584d7088e016c57680ab2cea1a9c00880e10a06208c28387f3004a01ec0918b4b008e062c2f1806e804b0344b3a84d700b61adc05a922b088e1a9c57680ab00221acc28188230a0e1fcc07080df0c9e053c0ab8113021a00943bd8885065615f4014860f0d120624217402589ae016c35b80b52456111c3538aed0156208c28387f3067a2244012825f04d6061c07a855d01ae0fc2012d67509ae016c35b80b524561a9c41185070fe6076200cc2b7046e0b22008c01100b201e401280190092007c04180e1011a0f0437696750592065c0498aed04e1024e00c8111026a024611f80d0811b053c087833d039e055c359802d0122023433e809301ea123c8894083802201e4041814f021e0562041c01100b201e401280192456012400f82cf01c60564199833702b603bc088825f04d2499c03d86cb026a020c9ef856f05b2049c0a89597091d038e0088079024a061c00c801f2cea03440df82c88107007c1e0883f0dda042407781111c12130409a842d14c60a42012c01b00260094aa1816a80f3016400885eb014e051c041814f00f2037c1c34079802201642f580a7028e020c0a7833d01c6043c1f9869f002201642f580a7028e020c08780490d4e135c297807881c7053c070816d02e5020e1e8806d826a168400f842d052210ec26b806300b5016626b801100b2012402d806d020a020c3538079888e029c02d873700f219543578167045a02ac1fb869f24e6141a03cd2f70016053c053805b028e1ad445c8e052762045403c8363246a0d3203cc1ff03f601e41ae80e3144d04560488772810719ccb528083029e029c4fc8d3302e104160088059014e016c3368737028e17ac3bb801f026a1a9c2d08543108214a429582d301072074a91406d80220164053866d0e6e051c2f58777003e043c0858105078204d435385a10a862104294852b0aae0b4a02cc0110092007c9158aed09ae1adcb3a80d10d6602ac02d88890caa01640878111059e10ec16485cb02690166138814f02b20384023c32b03b1006691586b30cfa111a008c05900320044353804680b301b400c85130022565c2238059003e08f416483a7168501e61b1898306b101b635280190022007c11e82c92aae011e00f823d0592) (ReplayFast.packedGroup 6 0x1fac7ce4035803631f409c8f9302be0a8416a886d1ecd00be7aa8f75003a3cf400d871f1bf613241788335099a31f409c8f671f26057c150886c803b006c38f8f8f18d649fc1bc85db080a00d45a894d109922b3c7ba83350016139c244801d07da3e1a00dc71f1efa00bc0278149003604fc79e85db0f4a49b41c696aa8037006c0178c7d1f26013c7aa804302923df438f80e1028a3cf44ad8f670186051c3d240c3871205047c880a9844a0082027c02f00363df47c7832b1f3248f47ba875b009e051479e8aef28ee253c1508989140e0fbc032406d89123e1a027c01b009e3df492680c5027e3cf2017cf7d1f2a1f240548f9880373df4797801b1f320cdc01787c91f2900be49085b91f25006e061871f08ee1c0c3b1849b0eee3df47c78f2f0f0237ec439806d1e7a00bc47b924101aa50fc7aa803b00663e7400d88890fce201c34e8f9f01560e0c7de40d59efa3cbc01788f324f202f443985eb1f1e1ccc6fc8dfd1eea0cb419f880112420be4244848b091a3e4c3b08f870b6e1fac4e689f70fa622e4446406d8e06030c3b184770e3e176c3d2926d117a0832017c0d700da3e4c017931281873df47ca80a98fa23e7c444871f155e1c0c3b1849b0bd600b479780d501523e74061869f01b600242d88f9281b73e3c6fd8f55070a118c209891b1062024a016cf95000203547be871f1f3a2abc7c787c91f321c0c3b1832b0936038406f8f550186104c049843108520f6c1ee96d5005a042c0ab40d59efa053479780db0656035206dcf7d1f3a3e3c7aa86ff08260e8403740d58f923e62000cf950bfa3e547ce80011f321f147cf80d50b663cba06ac14f024a04b43b688a3112100067c78dfb06223dd419483271e5e3d5405f86ff082617f400040c39bf6480c38f8f951f3a2abc7c78f7d01861f243e88f991f3e1c0c24d88730bba3cf40a180a906560c8c7aa8f750826024c5a283db1ece002c2428f9107124b1a061cf9d1f1e3e1c1fe8f7d1bf6480c38f8f95155e1f247cc8703093613ac17e8bd90125006e6fd92030e3e0e643f880c300363e543e887c901b5030e1e296af102a585200dcf871f1e37ec08186a11506006c00980d5151a030c7ba40db9f3222247cf40d7807a01b2066cf3d1eea1bc47cd4001800253a2065c00129a502b600080e4814b000427b409f800213d204bc001095d024e00084a0812300041d5408f80020ec2046c00108c9022e000842281070004322407d8002105a03dc001081d01e6000830880e700042ac406f80024eaa036c001131901a600083cc80cf000425d4065800212fa030c00101b90166000838e80af00041984049800231da014c001063d009e000831480470004163402180020b0200fc001073e0b1a00ccf95026240d2008c001062a01cc1c740078002061c39d84a1118e07bc07a80e520de44fc1fd915a800b177ca1a40018002004400f80051596098c17280070016270c0334007800e0044002801f1596006414c80010d4e0f1413c802100b5001e0008673000e4fb40088005003e2b2c00c829904c61a9c1e2827900b6493401483cf10ee21d443996330016126c0ff81fb01f60dfa003c011000a000413180e70022001400f8acb00320a6400082630d4e0f1413c805b000e002c010c1ff03f648ac0a3837e8033000400883c5117a06041e8879b0ead001e43b80010ce600441e2814f05fe0cb4a0180092a6611ec0d981831519001600c8007000a000433980112456504470280d10bd6051c25c806d0966053c005887705fe278c196877b1112500c46e96508033001c00280010ce600441e293ed1c0a12e4259800b10ee28d491580d10bd6051c00c89f900da0074a9982ff25162a32003c005000200443398e05097212cc005823d003e0b244e18078800b0004013800d004e0124000801100b222f400284b3001621dc51a80071112004445e80050966002c43b8001146a14b443b80290a8a0084219823900ad008600f8001245621dc3098011078a008c2f4823903960adc8ed8b3f03bd001e0008021000d0166a0880008093000400883c5117210b44af899307a216943ab4027ae62009a023c88902fe0cd400495328047008ca00822280530004339861327da0612013c0270002004433986132456381409780050966002c014952300d6002404d804726ba198a023c1cd00f900a643b8001282219cc00883c5111200a4a99806b001202940f881cb02c900a60009411111221dc3098011034e06b4014854500de07248ed8a4f011d00a600086130309009e0008011078a19cc93a88bd2456034400285eb096601b4005814f10ee0bfc51a8021111227cc4f1802701be21a432b81f080435944a9181ad13f10066000867300224fd40d988612a65001e0b1922a8003004400084b92b2e001c31195e112261fcc1e88777088e22f40108059008e0f4445e8011078a1d5c00f9275023e0062010c0110972565c02d83d10efa1dec45e83c50eae06bc264808b01fe141400584fb12da259c1ac80db0121001e00883c5000212e40d7801f159600a4282813280030044003802901ce001c01480110d4e00841bf96750002058a010c01f00222b2c099801124ea5c6c46388bd001602b40fb805a8003001c014801115aa00840c38001118e0962010c0110cfe0f14024805b118e093c01086d30e85))) (q (q (ReplayFast.packedGroup 6 0x523a016c01b06523cbc0168d41000100b6000801b063a3dd47aa80031f3a3e3c20986ff06523cbc01d825d0bfa3e544989279017e00b40af80311f36176c076403180360c747ba83291e5e02fc7c780031f3a3d5420986ff007609744989279005a472c28d875d1f223d9c17d8071090212247c38a7f08923db4a17402d80360ce41bc82f90eba3e6a00ec8a905b1000e00d8001003a3e5c001831d064e1c2c444877b06523dd47aa8f9f1e5e1ecc01d8f9b005a1fc43958f6704020b9c018815f12620de48d98f3c805b3d547c78f87022e1224930968e8007006c7cc8003064a3cbc2dc80091f25000e7cc801d1f2e37ec7aa802d1eea0cd40198883239e1eac3e08f9b1f2a00d40008f8f00061044926804d1e8d00d600d8f8f1bf6120424284891f223e1c05c88a906ee0b642eb86af089500ce00e8f9700663e62016cf99003a3e5c01680338f7e3e7a016cdfb110611e4126801d1f2e006c00087ab0f823e6c7ca876f06da0c5c0af82e7242a1cac2e9872f094a045c049401d8e0a006c000802d006600d418e80e9064e1dec7ba8f2f003a02fc7cd8037130a49e428d80cd24fe3d9a01bcf551f1e019c0328481022e104426d8f46806b3e7c1e8888f15ca02ac3b588730e3e074c01b4033805a215c44488bd1f3200cc07a929f02c602347cd403380363e3c15082db1eaa1bec037811708223d1c26d82f309023e4c6b18066800b21c445e9597000900b6061800080373df4019801b1f3600b43d88f98805b3df400080351a7204fc026802c8073104c03740359e8e00cc01a8f9500023e3c69c8c7d06563e4c7aa804108221c0403c40359efa054c0004033800203f4019832b1a7100ce7cb803d1ef900b679e80c5249900060008f75006600d47cc943f01fa00b479780011eea00d47cc943f1eaa00ec0198f7d1f1e006c7cd87bb1f3e22247ce86ff008500d601980391ef900ce01a8f47005a3cbc0008f751f1e053c18c831d1eaa3e6401d86fb007e23dc920803304ba3e741f7811701a6136c24c8f91009e3e5409e823101523cf2027c0011eea0c747cc83190f5e1f047cd80191f2d00fe0168f2f00023dd418c8f5500760c747cc8061017a00fa01ac02d1e5e00047ba8f8f006a0c6418e8f551f32104437d80cb007f3cf42d9813d1f2900d60008f751efa00d4a1f8f9900731ec43e18f9b00363e5a01acf7d005a3cbc01c80011eea09347c78f55066e10443b48035190200cc12a8f971f3a0a8428e8889110e1c940f5896e806b3e3c7aa8411126e2624032402d80023dd418d8323247a3df47cc80fd00321ec47cd4001806a00047be801b1f2e03f401f80350002006c14082ed000200d400d80fd06661c3c3b18f2f005a3e741248f7d1f1e1cac24d804f00a63d1c20a809311a205bc1eb89771f21014e029841f03061a5c0d9867900122522027c02d1f3a00d4000801b05da3e3c7c383fd0912024c005816f094e2d644bb402d85da000401a801b01fa09247c78dfb0e2600b40b7826105d21cac02783330ec600dc3f887e70fd23e1c244800b0a322a34104809300ee01d41fd86631e8e18c40dd404f800200d400d80fd1f2e3df401fc32b007b1f0c7cc402d805a3e6438580350ec6000400d8f7d1f1e0cac6918f2f1e8e02fcb1588f324f209dc7c7838b0e563cf43f8806d145d00b601a800100363df41768f8f0eee0cbc4f98d2307de10840c38f471f0e2b9c24481790716002c79e84a715de25dc4a6843312c60f2a000c035024a00f47cc803f1f2e1c7c0008705253e091c7cf87c5014e3e52000c03f1f2e00f47cc8125006a3e3c7ce86f700023d540168043882601e2000c71f18a61c2479782470b723e4c0518000807f00f47cc812505da3e3c3e08f95027a04e479e8f2f066a030401f85b91f264a941f7841f03363e1a01fc03d1f321f047ca813d1e7a030409c8f2f0f7e3e7c09280351f1e3d1c0c3962b0e7623cc27e92790172523c7c8403d829e049401a8f8f0ec60ca41938f2f1eaa02fc01d806111ee49040198f9d0e1600f47cb931d2d1e0804395804e807b54dcacb891a806b3e6c01e8f95007e1ebc3da8f991f2e0c9c01a403f807a3e540398f9a807b3e6c3ae82ed1f1e00fc7be8341007a051479e80cd01822534011939d24820e4c15087b10f761edc7cc8f9f1f2e0caca6d8f55005a215c0198f9c807b3df41768f2f065a02fc132895111f6018401e8f9312421edc7cb403f9f360bb409e81391e7a033479780c112a223ec030803b007a3d547c9832712423e643d58f96806b00b41768dfb00e6053c01a8f2f066a02fc3818061099a23cca5a8f66805b3d54021803f00763e4c7a38f2f18fa3e54179802d1f3600d4039c7bd1ef900d61948084803b3e3c7aa8f750e3e00d400d807304fe3e74061801d005e3cf419c83771f2212149e5894d24822ad40198f93007631f479740c38bfa3e52039cf7500363e3c7c384890016129c1bb92c7005e3e542ff84c280333d547cc801b0e3e26dc3b7836d24263cbc01a80191e7a176c2d98f948033006c4db8f2f1f321c7c07780bd00e604dc00c88652626028c383823500aa50d418686771012258201acf551f1e104c08b827f1f3900be00e8f3d1eaa006c38f8dfb1eea00bc01a83350e061d8c2668f67009e4b74150815f048e13f2027cf551f1e0fbc2098117006e) (ReplayFast.packedGroup 6 0x1a8c0068015002e00840348007112a004c292842d02ee19fc27288230006015c04f800900b2058c2bc89af01261fcc022400981e62f52002c00d013a002400a86130026504491580012e5a29bc02381ad0309000e3518009039a000c005803302fa00b404980052b0600943fe890f03e100560038028801b001c014867f0026018c0064013800e00a433f852501a21acc5f3800f828e0162006c895000e00a40078023003e14942fe80070052208c50a80b101660162003c177112a10b4006801d000e023c011802103b6135c2928671104622049c8823b030e28a451580d1024a275c7df89fd23c21cdc68b8ac700b2211c0528777028e1fcc049802b245626e2006c0130a4a015c4138007112a027c010823b007a511c0064013800e00840098525104608ec01e8bdf001b15cc02c800d0091004e00181db002a149404e817b1046024caa38049282219cc91593f70002011c9459532800f001c0098019005e008cb6e8057112a006c43781db0a4a22ec018939f11f200da00cc111003100be265802e8033012c34e8018805f0ce400f80428033051cb5a86b28027001c4378895011a01640098057005e006402080d117be1492017d54101de10647df8a2b28b21492009c059112a023400381db0866209c263804d00c6557c01780ef039e131c413804d00c64d4c2a0944710de2284514897513ae070c21981db0d660004292803127421d1c95c84430fe6061c39983c32a46021c01c842a800f001c0448057007e012c02c804f0046043c009404f89a20134031944701a1013644a867d0a2602aca23404b828e044460d86b2808717f42928b3d142a00de39980368083016404b8bd50a4900fe044805702c217f4011801f09a2149445d8b3d142a0eb4399803700b100f611d80d0801f1304007403b8a26381201bc51302c600da01ac15d006900e604c81b4806f14f402e4035820e4dca007c00f011d00ce0018014806300a42368056805f1204048400b88d2002a016c89b0015006e240808a8033120403d4017ae36002a00ac98b0015004e97b800a801f124c005400990ee002a003c207001500161ef800a800713cc0054001801e000c05180a1001208040008003014e0014009836f00120dc400180a701460284003946d0a91001e004800100260d9c19a805107a20dbc075824b013e0a3c003860f12c9003e00080130006029c0f28004800300043099501002e540c00186170026029c05180a1001212c426b805b232a1ce40c383a51c15000626b8013002a000c05380a30142002402d80010e1a004c00180a702c6028c0508009074a382ca02810104ea15740074001830e02b439c80fd040200041948371200604c481b40138006025404d801900c6029c0b183d109ae016c0118059012e009c1d68bd500ae004c04740198eee000c053809500c600645eb80228033000c0b18058802b006400180a301420254004826d030e08049b988e103de4d7412986d10029006600180a702c6028c050800900320e94705810104ea02bc002870d0936157430b800f801e014492680c70af9006600180a30142002417388e1039a072c14f86d103de00560e6805505e618ac66e812b04c5004e26087df122a075403d86992145003e02f832c800b002400c40038012000c035800507a2006419e8337065e051c07093131942037c430827523ce26fc94c921506f60fcc30f800780fa0082002c009000601ac2f585290eee1c343bd89f901ee004c00b801500a201543098639065a5944597805b0fe61004443875f012600140559053001e495425182ff09320bd400f8146800b001429192db0e5609d2001c0030e1a27e45c380f68007000c6bd8007074a000c4308893118e03d40c3873b029e0204004806b1f4a3d747e48413012633740568f96800f000c003815f05420f4400489f926261bbca19871116ca02d400d801d80461e34013401ba382466401c90c6800f000c1e88009028e049409c8129262627e43d3843b030e0cd451986d10da61c4414d91e72ad5000e1e8800900a201540018147024a053c09e81870f4e10ec26b873b01ea46648df90492032431c8458779016d000e0048051066a01540258015002e0f44001836706d20bfc1b583a5030e1cec040801b01ee2cbc13c96510126495405580070295006e02a804b00a2002438382b31e9a3d0c79b818f1edd000e0048051066a004c00186d30e22479c18b400380aa012c00b83d1073217ac29480f7165e09e4b28809300b602ac3f9873726e227ec362852d014a020c03f800280330cdc19780510175003e39b94491a5d000e00d8001064a3cbc1938f990b72003c7c940018006006c0168f9900323e6c3d587af1f2e3e540008f750636219411a931300aa5942000c02d1f3200647cd87af1f2a1eac7cb80031f3a3e3c7aa841300360e640008df91bfa0bb419a80d918fa3e4c55a8931126e49e44c485b50b561bc425b8155091a122c48486928033000c7ce8f8f005a3e647aa8413003600040188f9106ee057c150899d126e262425b848100323dd424485fd1f0e3e540178f9705ce1efc224801d1f3d006600d800100623e441bb815f005a3e6400c8f9705ce1efc66788a91f3d00c60018f9d1f1e00b47cc8f5508261bfc00d80010062057c150806e80633e3c00d836d06f23dd479e848524be)) (q (ReplayFast.packedGroup 3 0x2bb401487770042144c11d8cc3001d001e0008f4b004d001600088c5004d000e000802700ae565c02d8825000622e493a8f4b005200c402486a32bc21fccacb805b1c0a032428985eb0e6e391452140038002009cacb805b0006033c7a580488007000401d80268003004c2fe8007005219fc034800310de2254292842d000a27dc000808d00b20044a2c92d10b422f8451581870c923efc01a8afd00ae006c01093a3012624f402040018a4a22542168005137626845078007005219fc3598001104602cc0b1866d108e03e43f9972d00910016001886f11be191c6a589832b4e016401180572dba0082001c0050092) (ReplayFast.packedGroup 0 0x2878100060004013800700924b241e88bd31c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43730 : (runProg 6 (evenMask 217) (s43730,get4 s43730 0) p43730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2970,(R Z6995 u92 92),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3831,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1316,(R Z5002 u32 32),Z1316,Z1316⟩,⟨(R u112 Z2080 112),Z5998,(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨Z160,(R u109 Z3151 109),Z7272,Z160⟩,⟨Z960,Z4228,Z960,Z960⟩,⟨Z1466,(R Z5172 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R Z6366 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z323,Z3385,(R Z7601 u94 94),Z323⟩,⟨Z1071,(R Z4741 u32 32),Z1071,Z1071⟩,⟨Z1616,Z5372,Z1616,Z1616⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3585,(R Z7767 u92 92),(R u65 Z437 65)⟩,⟨Z1188,Z4875,Z1188,Z1188⟩,⟨Z1874,(R Z5545 u32 32),Z1874,Z1874⟩,⟨Z2787,Z6821,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2999,Z7081,(R u65 Z27 65)⟩,⟨Z724,Z3875,Z724,Z724⟩,⟨Z1342,(R Z5057 u78 78),Z1342,Z1342⟩,⟨Z2173,Z6074,Z2173,Z2173⟩⟩,⟨⟨Z181,Z3237,Z7429,Z181⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨Z1507,(R Z5213 u22 22),Z1507,Z1507⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6429,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z346,Z3454,(R Z7656 u94 94),Z346⟩,⟨Z1128,Z4770,Z1128,Z1128⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5424 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6682,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z484,Z3652,(R Z7793 u94 94),Z484⟩,⟨(R u56 Z1220 56),Z4921,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5608 u32 32),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2834 u120 120),(R Z6849 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3065,(R Z7141 u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4012 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1371,(R (R Z5088 u22 22) u78 78),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z6150,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u1 Z206 1),(R u112 Z3296 112),Z7474,(R u1 Z206 1)⟩,⟨Z1005,Z4552,Z1005,Z1005⟩,⟨Z1572,(R Z5270 u32 32),Z1572,Z1572⟩,⟨(R u49 Z2493 49),(R Z6498 u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3501,(R Z7694 u92 92),(R u16 Z362 16)⟩,⟨Z1152,(R Z4800 u22 22),Z1152,Z1152⟩,⟨Z1784,(R Z5458 u22 22),Z1784,Z1784⟩,⟨Z2662,Z6742,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z519 43),Z3712,Z7846,(R u43 Z519 43)⟩,⟨(R Z1253 u120 120),(R Z4942 u32 32),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u38 Z1967 38),(R Z5711 u32 32),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2852 56),Z6871,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3101 u92 92),Z7235,(R u1 Z99 1)⟩,⟨Z921,(R (R Z4130 u22 22) u78 78),Z921,Z921⟩,⟨Z1412,(R (R Z5117 u32 32) u78 78),Z1412,Z1412⟩,⟨(R u107 Z2240 107),Z6230,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z285,Z3333,(R Z7529 u92 92),Z285⟩,⟨(R Z1036 u92 92),(R Z4588 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1600,(R Z5321 u22 22),Z1600,Z1600⟩,⟨(R u113 Z2514 113),(R Z6554 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3555,(R (R Z7739 u92 92) u94 94),Z389⟩,⟨Z1168,(R Z4828 u32 32),Z1168,Z1168⟩,⟨Z1847,(R Z5507 u22 22),Z1847,Z1847⟩,⟨(R u49 Z2700 49),Z6793,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z573,Z3769,Z573,Z573⟩,⟨Z1293,Z4968,Z1293,Z1293⟩,⟨(R Z2043 u111 111),(R Z5778 u32 32),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u49 Z2902 49),Z6916,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2975,(R Z7000 u92 92),(R u1 Z9 1)⟩,⟨(R u109 Z663 109),Z3847,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1320,(R Z5012 u32 32),Z1320,Z1320⟩,⟨(R (R Z2098 u102 102) u120 120),Z6007,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩⟩,⟨⟨Z164,(R u126 Z3195 126),Z7283,Z164⟩,⟨Z969,(R Z4254 u22 22),Z969,Z969⟩,⟨Z1471,Z5194,Z1471,Z1471⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z330,Z3395,Z7631,Z330⟩,⟨Z1078,(R Z4752 u78 78),Z1078,Z1078⟩,⟨Z1620,(R Z5379 u32 32),Z1620,Z1620⟩,⟨(R u113 Z2552 113),Z6630,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3602,(R Z7773 u94 94),(R u65 Z449 65)⟩,⟨Z1192,(R Z4904 u78 78),Z1192,Z1192⟩,⟨Z1878,Z5553,Z1878,Z1878⟩,⟨(R u56 Z2794 56),Z6833,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3028 107),(R Z7109 u94 94),(R u65 Z31 65)⟩,⟨Z764,Z3883,Z764,Z764⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5067 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2178,Z6090,Z2178,Z2178⟩⟩,⟨⟨Z185,Z3246,Z7442,Z185⟩,⟨Z993,(R Z4430 u32 32),Z993,Z993⟩,⟨(R Z1514 u94 94),(R Z5221 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6442,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z350,Z3463,Z7664,Z350⟩,⟨Z1137,Z4778,Z1137,Z1137⟩,⟨Z1731,(R Z5431 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2613 113),Z6705,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3671,Z7809,Z495⟩,⟨Z1230,Z4925,Z1230,Z1230⟩,⟨(R Z1939 u102 102),(R Z5616 u32 32),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2838 u120 120),(R Z6853 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3074,Z7164,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4052 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1397,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z6182,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z226 65),(R u126 Z3303 126),Z7482,(R u65 Z226 65)⟩,⟨Z1009,(R Z4556 u32 32),Z1009,Z1009⟩,⟨Z1586,Z5279,Z1586,Z1586⟩,⟨(R u49 Z2497 49),Z6514,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3517,(R Z7703 u94 94),(R u16 Z367 16)⟩,⟨Z1156,(R Z4804 u22 22),Z1156,Z1156⟩,⟨(R u43 Z1801 43),(R (R Z5466 u22 22) u32 32),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2670,(R Z6755 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z545 107),Z3719,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1267,Z4951,Z1267,Z1267⟩,⟨Z2006,Z5722,Z2006,Z2006⟩,⟨(R u56 Z2856 56),Z6876,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3105,Z7246,(R u65 Z116 65)⟩,⟨Z926,(R (R Z4150 u32 32) u78 78),Z926,Z926⟩,⟨Z1421,(R Z5129 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2245 43),(R Z6310 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3351,(R Z7535 u94 94),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1040 u92 92),Z4652,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1604,Z5328,Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R Z6570 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z398,Z3563,(R Z7745 u92 92),Z398⟩,⟨Z1176,Z4843,Z1176,Z1176⟩,⟨Z1853,Z5512,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R Z6797 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3793,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1304,Z4973,Z1304,Z1304⟩,⟨(R Z2048 u111 111),(R Z5915 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2924 113),Z6966,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2983 126),Z7015,(R u65 Z19 65)⟩,⟨(R u16 Z682 16),Z3859,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1324,(R Z5020 u32 32),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6034,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z172,(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7291,Z172⟩,⟨Z980,(R Z4276 u32 32),Z980,Z980⟩,⟨Z1480,Z5201,Z1480,Z1480⟩,⟨(R u45 Z2311 45),Z6398,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z335,Z3417,(R (R Z7643 u92 92) u94 94),Z335⟩,⟨Z1090,(R Z4756 u78 78),Z1090,Z1090⟩,⟨Z1624,Z5402,Z1624,Z1624⟩,⟨(R u113 Z2556 113),Z6646,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z466,Z3608,(R Z7782 u94 94),Z466⟩,⟨Z1196,(R Z4908 u78 78),Z1196,Z1196⟩,⟨Z1883,Z5569,Z1883,Z1883⟩,⟨Z2807,(R Z6840 u92 92),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3037 107),(R (R Z7128 u92 92) u94 94),(R u1 Z36 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z3976,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5074 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2197,Z6114,Z2197,Z2197⟩⟩,⟨⟨Z189,(R Z3260 u111 111),(R Z7449 u92 92),Z189⟩,⟨Z997,(R Z4474 u32 32),Z997,Z997⟩,⟨Z1518,(R Z5237 u32 32),Z1518,Z1518⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6458 u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z354,Z3488,Z7675,Z354⟩,⟨Z1144,Z4785,Z1144,Z1144⟩,⟨Z1755,(R (R Z5444 u22 22) u32 32),Z1755,Z1755⟩,⟨Z2626,(R Z6722 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z505,Z3680,Z7826,Z505⟩,⟨Z1238,Z4931,Z1238,Z1238⟩,⟨(R u38 Z1956 38),Z5657,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2844 56),Z6859,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3078,Z7200,(R u65 Z68 65)⟩,⟨Z883,(R Z4082 u32 32),Z883,Z883⟩,⟨Z1401,(R (R Z5099 u22 22) u78 78),Z1401,Z1401⟩,⟨(R u107 Z2228 107),(R Z6198 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,(R Z7502 u92 92),(R u65 Z233 65)⟩,⟨Z1019,(R Z4564 u32 32),Z1019,Z1019⟩,⟨Z1590,Z5302,Z1590,Z1590⟩,⟨(R u113 Z2506 113),(R (R Z6533 u92 92) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3524,Z7718,(R u16 Z371 16)⟩,⟨Z1160,Z4813,Z1160,Z1160⟩,⟨(R u107 Z1819 107),(R Z5474 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2677 u120 120),Z6779,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3735,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1279,(R Z4955 u22 22),Z1279,Z1279⟩,⟨Z2021,(R Z5754 u32 32),Z2021,Z2021⟩,⟨(R u56 Z2860 56),Z6889,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 (R u109 Z3134 109) 126),(R Z7254 u92 92),(R u65 Z126 65)⟩,⟨Z932,(R Z4166 u78 78),Z932,Z932⟩,⟨Z1428,(R Z5142 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2252 43),Z6330,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z308,Z3357,Z7552,Z308⟩,⟨Z1057,Z4692,Z1057,Z1057⟩,⟨Z1608,Z5339,Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z6586 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3572,(R Z7754 u92 92),(R Z403 u80 80)⟩,⟨Z1180,Z4853,Z1180,Z1180⟩,⟨Z1862,Z5525,Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z6803,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3800,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1308,(R Z4981 u32 32),Z1308,Z1308⟩,⟨(R u38 Z2053 38),Z5974,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2942,Z6976,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2989 126),Z7028,(R u65 Z23 65)⟩,⟨(R u16 Z687 16),Z3863,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1328,Z5036,Z1328,Z1328⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6058,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z176,Z3232,Z7403,Z176⟩,⟨Z984,(R Z4382 u32 32),Z984,Z984⟩,⟨Z1503,(R Z5209 u22 22),Z1503,Z1503⟩,⟨(R u109 Z2324 109),(R Z6414 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z342,Z3437,(R Z7649 u92 92),Z342⟩,⟨Z1122,(R Z4765 u78 78),Z1122,Z1122⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5419 u22 22),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2576 49),Z6666,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,Z3632,(R Z7788 u94 94),Z475⟩,⟨Z1201,(R Z4912 u78 78),Z1201,Z1201⟩,⟨Z1887,(R Z5588 u32 32),Z1887,Z1887⟩,⟨Z2830,(R Z6844 u92 92),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3045 107),(R Z7134 u92 92),(R u1 Z40 1)⟩,⟨(R u16 Z779 16),Z3997,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1364,(R Z5079 u78 78),Z1364,Z1364⟩,⟨(R Z2204 u110 110),(R Z6130 u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z193,Z3264,(R Z7457 u94 94),Z193⟩,⟨Z1001,(R Z4516 u32 32),Z1001,Z1001⟩,⟨(R (R Z1542 u32 32) u62 62),Z5255,(R (R Z1542 u32 32) u62 62),(R (R Z1542 u32 32) u62 62)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6478,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u16 Z358 16),Z3495,Z7682,(R u16 Z358 16)⟩,⟨Z1148,Z4793,Z1148,Z1148⟩,⟨(R Z1779 u102 102),(R Z5453 u22 22),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2646 56),Z6730,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z509,Z3686,Z7835,Z509⟩,⟨(R Z1249 u120 120),Z4938,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u38 Z1962 38),(R Z5669 u32 32),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2848 56),Z6864,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨Z87,Z3092,(R Z7217 u92 92),Z87⟩,⟨(R Z906 u22 22),Z4112,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1408 u92 92),(R Z5109 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2233 107),Z6214,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z247,Z3322,Z7517,Z247⟩,⟨Z1027,(R Z4580 u32 32),Z1027,Z1027⟩,⟨(R Z1594 u32 32),(R Z5316 u22 22),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2510 113),(R Z6542 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z382,Z3546,(R (R Z7735 u92 92) u94 94),Z382⟩,⟨Z1164,Z4820,Z1164,Z1164⟩,⟨Z1833,(R Z5491 u22 22),Z1833,Z1833⟩,⟨Z2681,Z6785,Z2681,Z2681⟩⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,⟨Z1286,(R Z4960 u22 22),Z1286,Z1286⟩,⟨Z2029,(R Z5768 u32 32),Z2029,Z2029⟩,⟨(R u56 Z2865 56),Z6911,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3143 109),(R Z7261 u94 94),Z139⟩,⟨Z941,Z4212,Z941,Z941⟩,⟨(R Z1435 u32 32),(R (R Z5154 u32 32) u78 78),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2272 107),Z6350,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z318,Z3376,Z7565,Z318⟩,⟨(R Z1065 u22 22),(R Z4736 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1612,Z5352,Z1612,Z1612⟩,⟨(R u49 Z2528 49),(R Z6598 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3579,(R Z7761 u92 92),(R u1 Z414 1)⟩,⟨Z1184,(R Z4862 u32 32),Z1184,Z1184⟩,⟨Z1867,Z5536,Z1867,Z1867⟩,⟨(R u56 (R u38 Z2746 38) 56),Z6811,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3827,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1312,(R Z4992 u32 32),Z1312,Z1312⟩,⟨(R u56 (R u38 Z2061 38) 56),(R Z5989 u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨Z2960,Z6987,Z2960,Z2960⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2971 u62 62),(R Z6996 u92 92),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3842,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1317,Z5006,Z1317,Z1317⟩,⟨Z2082,Z6002,Z2082,Z2082⟩⟩,⟨⟨Z161,(R u126 Z3185 126),Z7273,Z161⟩,⟨Z962,Z4232,Z962,Z962⟩,⟨Z1467,(R Z5180 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z6370,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z326,Z3386,Z7607,Z326⟩,⟨Z1072,Z4745,Z1072,Z1072⟩,⟨Z1617,(R Z5373 u32 32),Z1617,Z1617⟩,⟨(R u113 Z2549 113),Z6614,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3591,(R Z7770 u94 94),(R u65 Z440 65)⟩,⟨Z1189,Z4883,Z1189,Z1189⟩,⟨Z1875,(R Z5548 u32 32),Z1875,Z1875⟩,⟨(R u56 Z2790 56),Z6823,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z3005 43),(R Z7086 u94 94),(R u65 Z28 65)⟩,⟨(R u16 Z729 16),Z3880,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1343,(R (R Z5058 u22 22) u78 78),Z1343,Z1343⟩,⟨Z2175,Z6082,Z2175,Z2175⟩⟩,⟨⟨Z182,Z3239,(R Z7434 u92 92),Z182⟩,⟨Z990,Z4412,Z990,Z990⟩,⟨Z1509,(R Z5215 u22 22),Z1509,Z1509⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6430,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨Z347,Z3455,(R Z7657 u94 94),Z347⟩,⟨Z1131,Z4771,Z1131,Z1131⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5425 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6685,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z485,Z3653,(R Z7795 u94 94),Z485⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z4922 u22 22),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u109 Z1930 109),(R Z5610 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2835 u120 120),(R Z6850 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3067,(R Z7142 u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4026,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1383,(R (R Z5089 u22 22) u78 78),Z1383,Z1383⟩,⟨(R u43 Z2214 43),Z6158,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3297,Z7475,(R u1 Z213 1)⟩,⟨Z1006,(R Z4553 u32 32),Z1006,Z1006⟩,⟨Z1583,(R Z5271 u32 32),Z1583,Z1583⟩,⟨(R u49 Z2494 49),Z6502,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z363,Z3503,(R Z7695 u92 92),Z363⟩,⟨Z1153,(R Z4801 u22 22),Z1153,Z1153⟩,⟨(R u43 Z1789 43),(R Z5461 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z6743,Z2663,Z2663⟩⟩,⟨⟨(R u43 Z522 43),Z3713,Z7847,(R u43 Z522 43)⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨(R u38 Z1968 38),(R Z5714 u32 32),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u56 Z2853 56),Z6872,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3102 u92 92),Z7237,(R u1 Z100 1)⟩,⟨Z922,(R (R Z4131 u22 22) u78 78),Z922,Z922⟩,⟨Z1415,(R Z5124 u78 78),Z1415,Z1415⟩,⟨(R (R u107 Z2241 107) u111 111),Z6294,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z294 u78 78),Z3335,(R Z7530 u92 92),(R Z294 u78 78)⟩,⟨(R Z1037 u92 92),Z4596,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1601,(R Z5324 u22 22),Z1601,Z1601⟩,⟨(R u113 Z2515 113),(R Z6558 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3557,(R (R Z7740 u92 92) u94 94),Z391⟩,⟨Z1172,Z4832,Z1172,Z1172⟩,⟨Z1849,Z5509,Z1849,Z1849⟩,⟨(R u113 Z2708 113),Z6794,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3771,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1296,(R Z4969 u32 32),Z1296,Z1296⟩,⟨(R Z2044 u111 111),(R Z5787 u32 32),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u49 Z2908 49),(R Z6936 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2976,(R Z7004 u94 94),(R u1 Z11 1)⟩,⟨(R u109 Z664 109),Z3849,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1321,(R Z5014 u32 32),Z1321,Z1321⟩,⟨Z2102,Z6010,Z2102,Z2102⟩⟩,⟨⟨Z165,(R u126 (R Z3205 u110 110) 126),Z7284,Z165⟩,⟨Z970,(R Z4256 u22 22),Z970,Z970⟩,⟨Z1474,Z5197,Z1474,Z1474⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z331,Z3412,Z7638,Z331⟩,⟨Z1082,(R (R Z4753 u22 22) u78 78),Z1082,Z1082⟩,⟨Z1621,(R Z5381 u32 32),Z1621,Z1621⟩,⟨(R u113 Z2553 113),Z6634,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3603,(R Z7776 u94 94),Z455⟩,⟨Z1193,(R Z4905 u78 78),Z1193,Z1193⟩,⟨Z1879,Z5556,Z1879,Z1879⟩,⟨(R u56 Z2795 56),Z6834,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3031 107),Z7110,(R u65 Z32 65)⟩,⟨Z767,Z3884,Z767,Z767⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5070 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2179,Z6094,Z2179,Z2179⟩⟩,⟨⟨Z186,Z3252,Z7443,Z186⟩,⟨Z994,(R Z4431 u32 32),Z994,Z994⟩,⟨(R Z1515 u94 94),Z5224,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6446,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z351,Z3464,Z7672,Z351⟩,⟨Z1140,Z4781,Z1140,Z1140⟩,⟨(R u38 Z1742 38),(R (R Z5433 u22 22) u32 32),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2614 113),Z6713,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,Z3672,Z7812,Z499⟩,⟨Z1232,Z4926,Z1232,Z1232⟩,⟨(R u38 Z1949 38),Z5622,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u56 Z2841 56),(R Z6855 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3075,Z7191,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4056,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1398,(R (R Z5093 u22 22) u78 78),Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z6186,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 (R u112 Z3306 112) 126),Z7483,(R u65 Z227 65)⟩,⟨Z1014,(R Z4561 u32 32),Z1014,Z1014⟩,⟨Z1587,Z5282,Z1587,Z1587⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3519,(R Z7704 u94 94),(R u16 Z368 16)⟩,⟨Z1157,(R Z4807 u22 22),Z1157,Z1157⟩,⟨(R u43 Z1802 43),(R (R Z5467 u22 22) u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2674,Z6758,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z547 107),Z3721,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1275,(R Z4952 u22 22),Z1275,Z1275⟩,⟨Z2017,Z5732,Z2017,Z2017⟩,⟨(R u56 Z2857 56),Z6877,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3117 45),Z7247,(R u65 Z117 65)⟩,⟨Z927,(R (R Z4152 u32 32) u78 78),Z927,Z927⟩,⟨Z1422,(R Z5132 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2246 43),(R Z6314 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3352,(R Z7536 u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1041 u92 92),Z4664,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1605,Z5329,Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R Z6574 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3564,(R Z7747 u92 92),(R Z400 u80 80)⟩,⟨Z1177,Z4846,Z1177,Z1177⟩,⟨Z1856,Z5521,Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z6798,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z589,Z3794,Z589,Z589⟩,⟨Z1305,Z4976,Z1305,Z1305⟩,⟨Z2049,Z5954,Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z6972 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z2984 126),Z7017,(R u65 Z20 65)⟩,⟨(R u16 Z683 16),Z3860,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1325,Z5023,Z1325,Z1325⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6046,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z173,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7399,Z173⟩,⟨Z981,(R (R Z4330 u22 22) u32 32),Z981,Z981⟩,⟨Z1481,Z5205,Z1481,Z1481⟩,⟨(R u45 Z2312 45),Z6402,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z336,Z3432,(R Z7646 u92 92),Z336⟩,⟨Z1091,(R Z4757 u78 78),Z1091,Z1091⟩,⟨Z1660,Z5405,Z1660,Z1660⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z469,Z3610,(R Z7783 u94 94),Z469⟩,⟨Z1197,(R Z4909 u78 78),Z1197,Z1197⟩,⟨Z1884,Z5571,Z1884,Z1884⟩,⟨Z2813,(R Z6841 u92 92),Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3041 107),(R Z7129 u92 92),(R u1 Z37 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z3980 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1360,(R Z5076 u78 78),Z1360,Z1360⟩,⟨Z2201,Z6118,Z2201,Z2201⟩⟩,⟨⟨Z190,(R Z3261 u111 111),(R Z7450 u92 92),Z190⟩,⟨Z998,(R Z4476 u32 32),Z998,Z998⟩,⟨Z1525,Z5244,Z1525,Z1525⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6462,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u16 Z355 16),Z3489,Z7678,(R u16 Z355 16)⟩,⟨(R Z1145 u94 94),(R Z4789 u32 32),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1771,(R Z5447 u22 22),Z1771,Z1771⟩,⟨Z2628,Z6723,Z2628,Z2628⟩⟩,⟨⟨(R Z506 u78 78),Z3682,Z7831,(R Z506 u78 78)⟩,⟨Z1239,Z4934,Z1239,Z1239⟩,⟨(R u38 Z1959 38),(R Z5663 u32 32),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2845 56),Z6860,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3080,Z7201,(R u65 Z69 65)⟩,⟨Z898,(R Z4084 u32 32),Z898,Z898⟩,⟨Z1403,(R (R Z5101 u22 22) u78 78),Z1403,Z1403⟩,⟨(R u107 Z2229 107),Z6202,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3319,(R Z7503 u94 94),(R u65 Z237 65)⟩,⟨Z1021,(R Z4566 u32 32),Z1021,Z1021⟩,⟨Z1591,(R Z5313 u22 22),Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3525,Z7723,(R u16 Z373 16)⟩,⟨Z1161,Z4814,Z1161,Z1161⟩,⟨(R u107 Z1827 107),(R Z5475 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2678,Z6781,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z556 107),Z3737,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1281,(R (R Z4956 u22 22) u32 32),Z1281,Z1281⟩,⟨Z2025,(R Z5755 u32 32),Z2025,Z2025⟩,⟨(R u56 Z2861 56),(R Z6891 u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 (R u109 Z3137 109) 126),(R Z7255 u92 92),(R u65 Z127 65)⟩,⟨Z933,(R Z4168 u78 78),Z933,Z933⟩,⟨Z1429,(R (R Z5148 u32 32) u78 78),Z1429,Z1429⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6334,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z309,Z3372,Z7553,Z309⟩,⟨Z1062,Z4728,Z1062,Z1062⟩,⟨Z1609,(R Z5342 u32 32),Z1609,Z1609⟩,⟨(R u49 Z2524 49),(R Z6589 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3574,(R Z7755 u92 92),(R Z404 u80 80)⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨Z1863,Z5529,Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z6806,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3818,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1309,Z4982,Z1309,Z1309⟩,⟨(R u56 Z2055 56),Z5978,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2946,Z6977,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2990 126),Z7029,(R u65 Z24 65)⟩,⟨Z688,Z3864,Z688,Z688⟩,⟨Z1330,Z5044,Z1330,Z1330⟩,⟨Z2155,(R Z6062 u92 92),Z2155,Z2155⟩⟩,⟨⟨Z177,Z3234,Z7406,Z177⟩,⟨Z985,(R Z4383 u32 32),Z985,Z985⟩,⟨Z1504,(R Z5210 u22 22),Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z6418,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z343,Z3439,(R Z7651 u92 92),Z343⟩,⟨Z1124,(R Z4767 u78 78),Z1124,Z1124⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5420 u22 22),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z477,Z3633,(R Z7790 u94 94),Z477⟩,⟨Z1207,(R Z4915 u78 78),Z1207,Z1207⟩,⟨Z1888,(R Z5598 u32 32),Z1888,Z1888⟩,⟨Z2831,(R Z6845 u92 92),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3047,(R Z7135 u92 92),(R u1 Z41 1)⟩,⟨(R u16 Z782 16),(R Z4009 u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1365,(R Z5082 u78 78),Z1365,Z1365⟩,⟨(R Z2206 u110 110),(R Z6134 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z194,(R u56 Z3269 56),(R Z7459 u94 94),Z194⟩,⟨Z1002,Z4528,Z1002,Z1002⟩,⟨(R (R (R Z1543 u22 22) u32 32) u62 62),(R Z5258 u32 32),(R (R (R Z1543 u22 22) u32 32) u62 62),(R (R (R Z1543 u22 22) u32 32) u62 62)⟩,⟨(R u49 Z2490 49),Z6482,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3496,Z7686,Z359⟩,⟨Z1149,Z4796,Z1149,Z1149⟩,⟨(R Z1780 u102 102),(R (R Z5454 u22 22) u32 32),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 Z2647 56),Z6736,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3707,Z7836,(R Z510 u78 78)⟩,⟨(R Z1250 u120 120),Z4939,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u38 Z1964 38),(R Z5671 u32 32),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2849 56),Z6866,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨Z88,Z3095,Z7225,Z88⟩,⟨Z907,Z4120,Z907,Z907⟩,⟨(R Z1409 u92 92),(R Z5112 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2234 107),Z6218,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u38 Z262 38),Z3324,(R (R Z7522 u92 92) u94 94),(R u38 Z262 38)⟩,⟨Z1028,(R Z4585 u32 32),Z1028,Z1028⟩,⟨(R Z1595 u32 32),(R (R Z5317 u22 22) u32 32),(R Z1595 u32 32),(R Z1595 u32 32)⟩,⟨(R u113 Z2511 113),(R Z6546 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z383,Z3547,(R (R Z7736 u92 92) u94 94),Z383⟩,⟨Z1165,Z4823,Z1165,Z1165⟩,⟨Z1837,(R Z5493 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z6787,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨Z1287,(R Z4963 u22 22),Z1287,Z1287⟩,⟨Z2032,(R Z5771 u32 32),Z2032,Z2032⟩,⟨(R u56 Z2866 56),Z6912,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨Z141,(R u109 Z3145 109),(R Z7262 u94 94),Z141⟩,⟨Z957,(R Z4214 u32 32),Z957,Z957⟩,⟨(R Z1436 u32 32),(R (R Z5156 u32 32) u78 78),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6354,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z320,Z3378,(R Z7569 u94 94),Z320⟩,⟨(R Z1067 u22 22),Z4737,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1613,(R Z5353 u32 32),Z1613,Z1613⟩,⟨(R u49 Z2529 49),Z6602,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3581,(R Z7762 u92 92),(R u1 Z420 1)⟩,⟨Z1185,(R Z4865 u32 32),Z1185,Z1185⟩,⟨Z1869,Z5539,Z1869,Z1869⟩,⟨(R u126 Z2769 126),Z6812,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,⟨Z1313,Z4996,Z1313,Z1313⟩,⟨(R u38 Z2062 38),(R Z5990 u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2961,(R (R Z6992 u92 92) u94 94),Z2961,Z2961⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2972 u62 62),(R Z6997 u92 92),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z3843,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1318,Z5009,Z1318,Z1318⟩,⟨(R u112 Z2084 112),Z6005,(R u112 Z2084 112),(R u112 Z2084 112)⟩⟩,⟨⟨Z162,(R u126 Z3186 126),Z7276,Z162⟩,⟨Z967,Z4244,Z967,Z967⟩,⟨Z1468,(R Z5182 u78 78),Z1468,Z1468⟩,⟨(R u107 Z2278 107),Z6374,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z328,Z3388,Z7618,Z328⟩,⟨Z1076,Z4748,Z1076,Z1076⟩,⟨Z1618,(R Z5375 u32 32),Z1618,Z1618⟩,⟨(R u113 Z2550 113),Z6618,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3598,(R Z7771 u94 94),(R u65 Z443 65)⟩,⟨Z1190,Z4891,Z1190,Z1190⟩,⟨Z1876,(R Z5550 u32 32),Z1876,Z1876⟩,⟨(R u56 Z2791 56),Z6824,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u43 Z3009 43),Z7094,(R u65 Z29 65)⟩,⟨(R u16 Z732 16),Z3881,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1353,(R Z5060 u78 78),Z1353,Z1353⟩,⟨Z2176,Z6086,Z2176,Z2176⟩⟩,⟨⟨Z183,Z3242,(R Z7435 u94 94),Z183⟩,⟨Z991,Z4420,Z991,Z991⟩,⟨Z1510,(R Z5216 u22 22),Z1510,Z1510⟩,⟨(R u45 Z2336 45),Z6434,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z348,Z3458,Z7662,Z348⟩,⟨Z1133,Z4772,Z1133,Z1133⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5428 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6687,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z3654,(R Z7796 u94 94),Z488⟩,⟨Z1228,Z4923,Z1228,Z1228⟩,⟨(R u109 Z1931 109),(R Z5611 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2836 u120 120),(R Z6851 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3070,Z7149,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4028,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1384,(R (R Z5090 u22 22) u78 78),Z1384,Z1384⟩,⟨(R u43 Z2216 43),Z6174,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z3300 112),Z7476,(R u65 Z221 65)⟩,⟨Z1007,(R Z4554 u32 32),Z1007,Z1007⟩,⟨Z1584,(R Z5274 u32 32),Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z6506,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3505,(R Z7696 u92 92),(R u16 Z364 16)⟩,⟨Z1154,(R Z4802 u22 22),Z1154,Z1154⟩,⟨(R u43 Z1792 43),(R Z5463 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2664,Z6750,Z2664,Z2664⟩⟩,⟨⟨(R u43 Z531 43),Z3715,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1255,Z4946,Z1255,Z1255⟩,⟨(R u38 Z1969 38),(R Z5716 u32 32),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2854 56),Z6873,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3103 u92 92),(R Z7238 u92 92),(R u1 Z101 1)⟩,⟨Z923,(R Z4136 u78 78),Z923,Z923⟩,⟨Z1416,(R Z5126 u78 78),Z1416,Z1416⟩,⟨Z2242,Z6298,Z2242,Z2242⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3337,(R Z7532 u94 94),(R (R Z295 u78 78) u102 102)⟩,⟨Z1038,Z4612,Z1038,Z1038⟩,⟨Z1602,(R Z5326 u22 22),Z1602,Z1602⟩,⟨(R u113 Z2516 113),(R Z6562 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z392,Z3559,(R Z7743 u92 92),Z392⟩,⟨Z1173,Z4835,Z1173,Z1173⟩,⟨Z1850,Z5510,Z1850,Z1850⟩,⟨(R u113 Z2712 113),Z6795,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3773,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1301,Z4970,Z1301,Z1301⟩,⟨(R Z2046 u111 111),Z5842,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u49 Z2911 49),(R Z6949 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z2978 126),(R Z7005 u94 94),(R u1 Z12 1)⟩,⟨(R Z665 u78 78),Z3854,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1322,(R Z5015 u32 32),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6014,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z166,(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7286,Z166⟩,⟨Z971,Z4260,Z971,Z971⟩,⟨Z1475,(R Z5198 u32 32),Z1475,Z1475⟩,⟨(R u45 Z2307 45),Z6390,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z332,Z3413,Z7639,Z332⟩,⟨Z1083,(R Z4754 u78 78),Z1083,Z1083⟩,⟨Z1622,Z5387,Z1622,Z1622⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3604,(R Z7777 u94 94),Z459⟩,⟨Z1194,(R (R Z4906 u22 22) u78 78),Z1194,Z1194⟩,⟨Z1880,Z5558,Z1880,Z1880⟩,⟨(R u56 Z2796 56),Z6838,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3033 107),Z7113,(R u65 Z34 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z3885,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1357 u92 92),(R Z5072 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2195,Z6102,Z2195,Z2195⟩⟩,⟨⟨Z187,Z3255,(R (R Z7444 u92 92) u94 94),Z187⟩,⟨Z995,(R Z4432 u32 32),Z995,Z995⟩,⟨(R Z1516 u94 94),(R Z5225 u32 32),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6450,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z352,Z3465,Z7673,Z352⟩,⟨(R Z1142 u94 94),Z4783,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u38 Z1743 38),(R Z5437 u22 22),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2616 113),Z6719,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3674,Z7816,Z500⟩,⟨Z1233,(R Z4927 u32 32),Z1233,Z1233⟩,⟨(R u38 Z1953 38),(R Z5653 u32 32),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u56 Z2842 56),Z6857,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3076,(R Z7192 u92 92),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4060,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1399,(R (R Z5095 u22 22) u78 78),Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z6190,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z3309 112),Z7484,(R u65 Z231 65)⟩,⟨Z1016,(R Z4562 u32 32),Z1016,Z1016⟩,⟨Z1588,Z5292,Z1588,Z1588⟩,⟨(R u49 Z2502 49),Z6522,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z369,Z3521,Z7707,Z369⟩,⟨Z1158,(R Z4810 u22 22),Z1158,Z1158⟩,⟨(R u107 Z1815 107),(R (R Z5470 u22 22) u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2675 u120 120),Z6759,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3722,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1276,(R Z4953 u22 22),Z1276,Z1276⟩,⟨Z2018,Z5740,Z2018,Z2018⟩,⟨(R u56 Z2858 56),Z6882,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3119 45),(R (R Z7248 u92 92) u94 94),(R u65 Z118 65)⟩,⟨Z930,(R Z4156 u78 78),Z930,Z930⟩,⟨Z1423,(R Z5135 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2250 43),Z6318,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3353,(R Z7537 u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨Z1042,Z4672,Z1042,Z1042⟩,⟨Z1606,(R Z5330 u32 32),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6578 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3569,(R Z7748 u92 92),(R Z401 u80 80)⟩,⟨Z1178,Z4848,Z1178,Z1178⟩,⟨Z1858,(R Z5522 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6800,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,Z3797,Z593,Z593⟩,⟨Z1306,Z4978,Z1306,Z1306⟩,⟨(R u38 Z2050 38),Z5958,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u113 Z2934 113),(R Z6973 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2985 126),Z7022,(R u65 Z21 65)⟩,⟨(R u16 Z685 16),Z3861,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1326,Z5026,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6050,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z174,Z3211,(R Z7401 u92 92),Z174⟩,⟨Z982,(R (R Z4332 u22 22) u32 32),Z982,Z982⟩,⟨Z1489,Z5207,Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z6406,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z340,Z3433,(R Z7647 u92 92),Z340⟩,⟨Z1093,(R (R Z4758 u32 32) u78 78),Z1093,Z1093⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5416,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z3613,(R Z7784 u94 94),Z471⟩,⟨Z1198,(R Z4910 u78 78),Z1198,Z1198⟩,⟨Z1885,Z5574,Z1885,Z1885⟩,⟨Z2827,(R Z6842 u92 92),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3042 107),(R Z7131 u92 92),(R u1 Z38 1)⟩,⟨(R Z776 u111 111),Z3984,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1361,(R Z5077 u78 78),Z1361,Z1361⟩,⟨(R Z2202 u110 110),Z6122,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z191,(R Z3262 u111 111),(R Z7451 u92 92),Z191⟩,⟨Z999,Z4488,Z999,Z999⟩,⟨(R (R Z1540 u22 22) u32 32),(R Z5248 u32 32),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6466,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z356,Z3491,Z7679,Z356⟩,⟨(R Z1146 u94 94),Z4790,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1772,(R Z5448 u22 22),Z1772,Z1772⟩,⟨(R u56 Z2633 56),Z6725,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z507 u78 78),Z3683,Z7833,(R Z507 u78 78)⟩,⟨Z1241,Z4936,Z1241,Z1241⟩,⟨(R u38 Z1960 38),(R Z5665 u32 32),(R u38 Z1960 38),(R u38 Z1960 38)⟩,⟨(R u56 Z2846 56),Z6862,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3083,(R Z7206 u94 94),(R u65 Z70 65)⟩,⟨(R Z904 u22 22),Z4088,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1404,(R Z5104 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6206,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3320,Z7506,(R u65 Z239 65)⟩,⟨Z1022,(R Z4568 u32 32),Z1022,Z1022⟩,⟨Z1592,(R Z5314 u22 22),Z1592,Z1592⟩,⟨(R u113 Z2508 113),(R (R Z6535 u92 92) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z376,Z3540,Z7724,Z376⟩,⟨Z1162,Z4815,Z1162,Z1162⟩,⟨(R u107 Z1828 107),(R Z5478 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u120 120),(R Z6783 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3738,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1283,(R Z4957 u22 22),Z1283,Z1283⟩,⟨Z2026,(R Z5758 u32 32),Z2026,Z2026⟩,⟨(R u56 Z2863 56),(R Z6892 u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u109 Z3139 109) 126),(R Z7256 u92 92),(R u65 Z128 65)⟩,⟨Z934,(R Z4180 u78 78),Z934,Z934⟩,⟨Z1433,(R (R Z5150 u32 32) u78 78),Z1433,Z1433⟩,⟨(R u107 Z2270 107),Z6338,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z310,Z3373,Z7554,Z310⟩,⟨(R Z1063 u22 22),(R Z4733 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1610,Z5343,Z1610,Z1610⟩,⟨(R u49 Z2526 49),(R Z6590 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3575,(R Z7759 u92 92),(R Z405 u80 80)⟩,⟨Z1182,(R Z4859 u32 32),Z1182,Z1182⟩,⟨Z1864,(R Z5532 u32 32),Z1864,Z1864⟩,⟨Z2731,(R Z6808 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z615 u92 92),Z3823,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1310,Z4988,Z1310,Z1310⟩,⟨Z2056,Z5982,Z2056,Z2056⟩,⟨Z2949,Z6979,Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2991 126),Z7030,(R u65 Z25 65)⟩,⟨Z691,Z3866,Z691,Z691⟩,⟨Z1333,Z5046,Z1333,Z1333⟩,⟨Z2170,(R Z6066 u94 94),Z2170,Z2170⟩⟩,⟨⟨Z178,Z3235,(R Z7424 u92 92),Z178⟩,⟨Z986,(R Z4384 u32 32),Z986,Z986⟩,⟨Z1505,(R Z5211 u22 22),Z1505,Z1505⟩,⟨(R u109 Z2326 109),Z6422,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z344,Z3451,(R Z7654 u94 94),Z344⟩,⟨Z1125,Z4768,Z1125,Z1125⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5421 u22 22) u32 32),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2588 49),Z6677,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,Z3635,(R Z7791 u94 94),Z478⟩,⟨(R u56 Z1208 56),(R Z4918 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,Z5605,Z1889,Z1889⟩,⟨Z2832,(R Z6846 u92 92),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3052,(R Z7136 u92 92),(R u1 Z42 1)⟩,⟨(R u16 Z788 16),(R Z4010 u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1368,(R Z5085 u78 78),Z1368,Z1368⟩,⟨(R u43 Z2211 43),Z6138,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R u112 Z3293 112) 126),(R Z7460 u94 94),(R u1 Z195 1)⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨(R (R Z1544 u22 22) u62 62),Z5262,(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3498,(R (R Z7688 u92 92) u94 94),Z360⟩,⟨Z1150,Z4798,Z1150,Z1150⟩,⟨Z1781,(R Z5455 u22 22),Z1781,Z1781⟩,⟨Z2648,(R Z6738 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R Z511 u78 78),Z3708,Z7837,(R Z511 u78 78)⟩,⟨(R Z1251 u120 120),Z4940,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u38 Z1965 38),(R Z5708 u32 32),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u56 Z2850 56),Z6869,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3099,Z7233,(R u1 Z89 1)⟩,⟨(R Z908 u22 22),(R Z4124 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1410 u92 92),(R Z5114 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z6222,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z268 u22 22),Z3325,(R Z7526 u92 92),(R Z268 u22 22)⟩,⟨Z1031,(R Z4586 u32 32),Z1031,Z1031⟩,⟨(R Z1597 u32 32),(R Z5318 u22 22),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u113 Z2512 113),(R Z6549 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3550,(R (R Z7737 u92 92) u94 94),Z385⟩,⟨Z1166,Z4825,Z1166,Z1166⟩,⟨Z1840,(R Z5496 u22 22),Z1840,Z1840⟩,⟨(R u49 Z2694 49),Z6788,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3765,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1290,(R Z4965 u22 22),Z1290,Z1290⟩,⟨Z2038,(R Z5773 u32 32),Z2038,Z2038⟩,⟨Z2893,Z6914,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z158,(R u109 Z3147 109),(R Z7263 u94 94),Z158⟩,⟨Z958,(R Z4216 u32 32),Z958,Z958⟩,⟨Z1437,(R Z5159 u78 78),Z1437,Z1437⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6358,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z321,Z3380,(R Z7594 u92 92),Z321⟩,⟨Z1068,Z4738,Z1068,Z1068⟩,⟨Z1614,(R Z5363 u32 32),Z1614,Z1614⟩,⟨(R u49 Z2530 49),Z6606,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3582,(R Z7763 u92 92),(R u1 Z423 1)⟩,⟨Z1186,(R Z4867 u32 32),Z1186,Z1186⟩,⟨Z1870,(R Z5542 u32 32),Z1870,Z1870⟩,⟨(R u126 Z2778 126),(R Z6819 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u45 Z622 45),Z3829,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1314,Z4999,Z1314,Z1314⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z5991 u92 92),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z2962,(R Z6993 u92 92),Z2962,Z2962⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z2973 126),(R Z6998 u92 92),(R u1 Z8 1)⟩,⟨(R u109 Z660 109),Z3845,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1319,Z5011,Z1319,Z1319⟩,⟨(R u112 Z2093 112),Z6006,(R u112 Z2093 112),(R u112 Z2093 112)⟩⟩,⟨⟨Z163,(R u126 Z3189 126),Z7278,Z163⟩,⟨Z968,Z4252,Z968,Z968⟩,⟨Z1470,(R Z5193 u22 22),Z1470,Z1470⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z329,Z3394,Z7624,Z329⟩,⟨Z1077,Z4750,Z1077,Z1077⟩,⟨Z1619,(R Z5376 u32 32),Z1619,Z1619⟩,⟨(R u113 Z2551 113),Z6622,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3601,(R Z7772 u94 94),(R u65 Z446 65)⟩,⟨Z1191,Z4893,Z1191,Z1191⟩,⟨Z1877,Z5552,Z1877,Z1877⟩,⟨(R u56 Z2793 56),(R Z6829 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3018 43),(R Z7098 u94 94),(R u65 Z30 65)⟩,⟨Z750,Z3882,Z750,Z750⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5063 u32 32) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2177,Z6089,Z2177,Z2177⟩⟩,⟨⟨Z184,Z3244,Z7441,Z184⟩,⟨Z992,(R Z4429 u32 32),Z992,Z992⟩,⟨(R Z1513 u94 94),(R Z5219 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6438,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨Z349,Z3460,Z7663,Z349⟩,⟨Z1134,(R Z4774 u32 32),Z1134,Z1134⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5430 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),Z6690,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3656,Z7808,Z489⟩,⟨Z1229,Z4924,Z1229,Z1229⟩,⟨(R u109 Z1936 109),(R Z5614 u32 32),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2837 u120 120),(R Z6852 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3073,Z7151,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4040,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1385,(R (R Z5091 u22 22) u78 78),Z1385,Z1385⟩,⟨(R u43 Z2222 43),Z6178,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z225 65),(R u126 (R u112 Z3302 112) 126),Z7480,(R u65 Z225 65)⟩,⟨Z1008,(R Z4555 u32 32),Z1008,Z1008⟩,⟨Z1585,(R Z5276 u32 32),Z1585,Z1585⟩,⟨(R u49 Z2496 49),Z6510,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z365,Z3512,(R Z7701 u94 94),Z365⟩,⟨Z1155,(R (R Z4803 u22 22) u32 32),Z1155,Z1155⟩,⟨(R u43 Z1793 43),(R (R Z5464 u22 22) u32 32),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2668,(R Z6754 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u107 Z542 107),Z3716,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1258,Z4949,Z1258,Z1258⟩,⟨Z1996,Z5719,Z1996,Z1996⟩,⟨(R u56 Z2855 56),Z6875,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3104 u92 92),(R Z7239 u94 94),(R u65 Z115 65)⟩,⟨Z924,(R Z4148 u78 78),Z924,Z924⟩,⟨Z1417,(R (R Z5128 u32 32) u78 78),Z1417,Z1417⟩,⟨(R u43 Z2244 43),Z6306,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z296 u102 102),Z3339,(R Z7534 u94 94),(R Z296 u102 102)⟩,⟨(R Z1039 u92 92),Z4620,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1603,Z5327,Z1603,Z1603⟩,⟨(R u113 Z2517 113),(R Z6566 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z395,Z3560,(R Z7744 u92 92),Z395⟩,⟨Z1175,(R Z4839 u32 32),Z1175,Z1175⟩,⟨Z1851,(R Z5511 u32 32),Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R Z6796 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z579,Z3774,Z579,Z579⟩,⟨Z1302,Z4972,Z1302,Z1302⟩,⟨(R Z2047 u111 111),Z5907,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2921 113),Z6954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2979 126),Z7011,(R u1 Z18 1)⟩,⟨Z677,Z3858,Z677,Z677⟩,⟨Z1323,(R Z5018 u32 32),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6018,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z167,(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7287,Z167⟩,⟨Z979,(R Z4274 u32 32),Z979,Z979⟩,⟨Z1477,Z5199,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6394,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z334,Z3415,Z7640,Z334⟩,⟨Z1089,(R Z4755 u78 78),Z1089,Z1089⟩,⟨Z1623,Z5400,Z1623,Z1623⟩,⟨(R u113 Z2555 113),Z6642,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z463,Z3606,(R Z7778 u94 94),Z463⟩,⟨Z1195,(R Z4907 u78 78),Z1195,Z1195⟩,⟨Z1882,Z5566,Z1882,Z1882⟩,⟨(R u56 Z2797 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3035 107),Z7115,Z35⟩,⟨(R (R Z773 u80 80) u111 111),Z3886,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1358 u94 94),(R (R Z5073 u22 22) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩⟩,⟨⟨Z188,(R Z3258 u111 111),(R Z7448 u92 92),Z188⟩,⟨Z996,Z4444,Z996,Z996⟩,⟨(R Z1517 u94 94),Z5228,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 Z2478 112),(R Z6454 u92 92),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z353,Z3472,Z7674,Z353⟩,⟨(R Z1143 u94 94),(R Z4784 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u38 Z1744 38),(R Z5443 u22 22),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u113 Z2617 113),(R Z6721 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3675,Z7818,Z501⟩,⟨Z1235,Z4928,Z1235,Z1235⟩,⟨(R u38 Z1955 38),Z5654,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2843 56),Z6858,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3077,(R Z7193 u94 94),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4068,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1400,(R (R Z5096 u22 22) u78 78),Z1400,Z1400⟩,⟨(R u107 Z2226 107),(R Z6194 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,(R Z7492 u94 94),(R u65 Z232 65)⟩,⟨Z1018,(R Z4563 u32 32),Z1018,Z1018⟩,⟨Z1589,Z5300,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z6530,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3522,Z7709,(R u16 Z370 16)⟩,⟨Z1159,(R Z4812 u22 22),Z1159,Z1159⟩,⟨(R u107 Z1818 107),(R (R Z5472 u22 22) u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2676 u120 120),Z6763,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3733,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1278,(R Z4954 u22 22),Z1278,Z1278⟩,⟨Z2020,Z5742,Z2020,Z2020⟩,⟨(R u56 Z2859 56),Z6883,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z3121 45),(R Z7252 u92 92),(R u65 Z125 65)⟩,⟨Z931,(R Z4164 u78 78),Z931,Z931⟩,⟨Z1427,(R (R Z5138 u32 32) u78 78),Z1427,Z1427⟩,⟨(R u43 Z2251 43),Z6326,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z300,Z3355,Z7541,Z300⟩,⟨Z1056,Z4684,Z1056,Z1056⟩,⟨Z1607,Z5331,Z1607,Z1607⟩,⟨Z2522,(R Z6582 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z402,Z3570,(R Z7750 u92 92),Z402⟩,⟨Z1179,(R Z4849 u32 32),Z1179,Z1179⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3799,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨(R u56 (R u38 Z2052 38) 56),Z5962,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R u113 Z2937 113),Z6974,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2987,Z7027,(R u65 Z22 65)⟩,⟨(R u16 Z686 16),Z3862,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1327,Z5028,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6054,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z175,Z3220,(R Z7402 u94 94),Z175⟩,⟨Z983,Z4372,Z983,Z983⟩,⟨Z1490,(R Z5208 u22 22),Z1490,Z1490⟩,⟨(R u109 Z2323 109),(R Z6410 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z341,Z3434,(R Z7648 u92 92),Z341⟩,⟨Z1094,(R Z4762 u78 78),Z1094,Z1094⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5418 u22 22),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2575,Z6662,Z2575,Z2575⟩⟩,⟨⟨Z472,Z3620,(R Z7787 u94 94),Z472⟩,⟨Z1200,(R (R Z4911 u32 32) u78 78),Z1200,Z1200⟩,⟨Z1886,Z5576,Z1886,Z1886⟩,⟨Z2828,(R Z6843 u92 92),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3044 107),(R Z7132 u92 92),(R u1 Z39 1)⟩,⟨(R u16 Z778 16),Z3996,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1362,(R (R Z5078 u32 32) u78 78),Z1362,Z1362⟩,⟨(R Z2203 u110 110),Z6126,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z192,(R Z3263 u111 111),(R Z7456 u94 94),Z192⟩,⟨Z1000,(R Z4514 u32 32),Z1000,Z1000⟩,⟨(R (R (R Z1541 u22 22) u32 32) u62 62),Z5252,(R (R (R Z1541 u22 22) u32 32) u62 62),(R (R (R Z1541 u22 22) u32 32) u62 62)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z6470,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z357,Z3493,Z7681,Z357⟩,⟨(R Z1147 u94 94),Z4792,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1778 u102 102),(R Z5451 u22 22),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2645 56),Z6726,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3684,Z7834,(R Z508 u78 78)⟩,⟨Z1244,(R Z4937 u22 22),Z1244,Z1244⟩,⟨(R u38 Z1961 38),(R Z5666 u32 32),(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R u56 Z2847 56),Z6863,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3089,Z7213,(R u65 Z71 65)⟩,⟨(R Z905 u22 22),Z4096,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1407 u92 92),(R (R Z5105 u32 32) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2232 107),Z6210,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z244,Z3321,Z7507,Z244⟩,⟨Z1025,(R Z4578 u32 32),Z1025,Z1025⟩,⟨(R Z1593 u32 32),(R Z5315 u22 22),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2509 113),(R Z6538 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3545,Z7727,Z380⟩,⟨Z1163,(R Z4816 u32 32),Z1163,Z1163⟩,⟨(R u107 Z1830 107),(R Z5480 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2680 u120 120),(R Z6784 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3739,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1284,(R Z4959 u22 22),Z1284,Z1284⟩,⟨Z2028,(R Z5760 u32 32),Z2028,Z2028⟩,⟨(R u56 Z2864 56),Z6896,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R u109 Z3141 109) 126),(R Z7260 u94 94),(R u65 Z130 65)⟩,⟨Z936,(R Z4188 u78 78),Z936,Z936⟩,⟨(R Z1434 u32 32),(R (R Z5151 u32 32) u78 78),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2271 107),Z6346,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z315,Z3375,Z7558,Z315⟩,⟨(R Z1064 u22 22),Z4735,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1611,Z5349,Z1611,Z1611⟩,⟨(R u49 Z2527 49),(R Z6594 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3578,(R Z7760 u92 92),Z406⟩,⟨Z1183,(R Z4861 u32 32),Z1183,Z1183⟩,⟨Z1866,Z5533,Z1866,Z1866⟩,⟨Z2734,Z6810,Z2734,Z2734⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3826,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1311,Z4990,Z1311,Z1311⟩,⟨(R u56 Z2059 56),Z5986,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2950,(R Z6982 u92 92),Z2950,Z2950⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2996,(R Z7072 u92 92),(R u65 Z26 65)⟩,⟨Z696,Z3868,Z696,Z696⟩,⟨Z1341,Z5055,Z1341,Z1341⟩,⟨Z2172,Z6070,Z2172,Z2172⟩⟩,⟨⟨Z179,Z3236,(R Z7425 u94 94),Z179⟩,⟨Z988,Z4388,Z988,Z988⟩,⟨Z1506,(R (R Z5212 u22 22) u32 32),Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z6426,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z345,Z3452,(R Z7655 u94 94),Z345⟩,⟨Z1127,(R Z4769 u22 22),Z1127,Z1127⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5422 u22 22),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2602 113),Z6678,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,Z3641,(R Z7792 u94 94),Z480⟩,⟨(R u56 Z1211 56),(R Z4920 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1890,Z5607,Z1890,Z1890⟩,⟨Z2833,(R Z6847 u92 92),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3063,(R Z7140 u94 94),(R u1 Z43 1)⟩,⟨(R (R (R u16 Z802 16) u32 32) u48 48),(R Z4011 u32 32),(R (R (R u16 Z802 16) u32 32) u48 48),(R (R (R u16 Z802 16) u32 32) u48 48)⟩,⟨Z1369,(R Z5087 u78 78),Z1369,Z1369⟩,⟨(R u43 Z2212 43),Z6149,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u1 Z200 1),(R u126 Z3294 126),Z7463,(R u1 Z200 1)⟩,⟨Z1004,Z4544,Z1004,Z1004⟩,⟨(R (R (R Z1545 u22 22) u32 32) u62 62),(R Z5268 u32 32),(R (R (R Z1545 u22 22) u32 32) u62 62),(R (R (R Z1545 u22 22) u32 32) u62 62)⟩,⟨(R u49 Z2492 49),(R Z6494 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3500,(R Z7692 u92 92),(R u16 Z361 16)⟩,⟨Z1151,(R Z4799 u22 22),Z1151,Z1151⟩,⟨(R Z1782 u102 102),(R Z5457 u22 22),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2652,(R Z6739 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z512,Z3710,Z7843,Z512⟩,⟨(R Z1252 u120 120),Z4941,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u38 Z1966 38),(R Z5710 u32 32),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2851 56),Z6870,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3100 u92 92),Z7234,(R u1 Z91 1)⟩,⟨Z920,(R Z4128 u78 78),Z920,Z920⟩,⟨(R Z1411 u92 92),(R Z5115 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),Z6226,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z276,Z3328,(R Z7528 u92 92),Z276⟩,⟨Z1034,(R Z4587 u32 32),Z1034,Z1034⟩,⟨Z1599,(R Z5320 u22 22),Z1599,Z1599⟩,⟨(R u113 Z2513 113),(R Z6550 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3553,(R (R Z7738 u92 92) u94 94),Z386⟩,⟨Z1167,Z4826,Z1167,Z1167⟩,⟨Z1841,(R Z5498 u22 22),Z1841,Z1841⟩,⟨(R u49 Z2699 49),Z6790,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3767,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1292,Z4967,Z1292,Z1292⟩,⟨Z2041,(R Z5776 u32 32),Z2041,Z2041⟩,⟨(R u49 Z2898 49),Z6915,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨Z159,(R u109 Z3150 109),(R Z7264 u94 94),Z159⟩,⟨Z959,Z4220,Z959,Z959⟩,⟨(R Z1439 u32 32),(R Z5162 u78 78),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6362 u92 92),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z322,Z3382,(R Z7600 u94 94),Z322⟩,⟨Z1070,Z4740,Z1070,Z1070⟩,⟨Z1615,Z5364,Z1615,Z1615⟩,⟨(R u49 Z2531 49),Z6609,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3583,(R Z7764 u92 92),(R u65 Z434 65)⟩,⟨Z1187,Z4873,Z1187,Z1187⟩,⟨Z1873,(R Z5544 u32 32),Z1873,Z1873⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6820 u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u45 Z628 45),Z3830,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1315,Z5001,Z1315,Z1315⟩,⟨(R u56 Z2068 56),(R Z5994 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2968 u62 62),(R Z6994 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43730 ok43730)
