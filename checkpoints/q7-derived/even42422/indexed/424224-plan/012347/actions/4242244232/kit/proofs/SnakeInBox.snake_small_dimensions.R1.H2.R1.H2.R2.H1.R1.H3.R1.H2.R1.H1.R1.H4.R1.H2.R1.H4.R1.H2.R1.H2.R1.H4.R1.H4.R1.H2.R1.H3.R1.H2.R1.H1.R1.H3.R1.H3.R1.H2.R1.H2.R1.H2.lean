import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26476 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 12530072972332) (lf 3589) (lf 3589)) (node (lf 8033879178167428) (lf 8737290388000798) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471207455) (lf 6273007517968396) (lf 8471207455) (lf 8471207455)) (node (lf 29152811) (lf 12254361707558) (lf 29152811) (lf 29152811))) (node (node (lf 22722978441) (lf 6765864145661968) (lf 22722978441) (lf 22722978441)) (node (lf 16103487915146) (lf 12530044394540) (lf 16103487915146) (lf 16103487915146)) (node (lf 61710027) (lf 7331837223405580) (lf 61710027) (lf 61710027)) (node (lf 31779433) (lf 8390122004863024) (lf 31779433) (lf 31779433))) (node (node (lf 28093784719) (lf 20416313368) (lf 28093784719) (lf 28093784719)) (node (lf 5444222897855679502) (lf 8739904949361718) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 16796195850388) (lf 8174888844025876) (lf 16796195850388) (lf 16796195850388)) (lf 197927)) (node (node (lf 14864921996436) (lf 13215362726940) (lf 14864921996436) (lf 14864921996436)) (node (lf 8470160935) (lf 31730751544) (lf 8470160935) (lf 8470160935)) (node (lf 30255718560) (lf 15968193531964) (lf 30255718560) (lf 30255718560)) (lf 213369))) (node (node (node (lf 6836920372497540) (lf 33328787502) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15829951136902) (lf 6767927609027614) (lf 15829951136902) (lf 15829951136902)) (node (lf 13288409751712) (lf 5992632050796556) (lf 13288409751712) (lf 13288409751712)) (node (lf 62772943) (lf 7330466860392490) (lf 62772943) (lf 62772943))) (node (node (lf 44899979) (lf 5921851526102032) (lf 44899979) (lf 44899979)) (node (lf 8200149517) (lf 13766999700524) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485732934) (lf 8314800894396430) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64346813) (lf 8387373494208562) (lf 64346813) (lf 64346813))) (node (node (lf 39660179) (lf 11565285265432) (lf 39660179) (lf 39660179)) (node (lf 17064465) (lf 17070915889210) (lf 17064465) (lf 17064465)) (node (lf 102039) (lf 11704364717092) (lf 102039) (lf 102039)) (lf 213303)) (node (node (lf 81439) (lf 23100676124) (lf 81439) (lf 81439)) (node (lf 17068599) (lf 11291504691208) (lf 17068599) (lf 17068599)) (node (lf 100003) (lf 6626091413294116) (lf 100003) (lf 100003)) (lf 21917349912))) (node (node (node (lf 51718789) (lf 30115938362) (lf 51718789) (lf 51718789)) (node (lf 14107824677) (lf 8739489411272734) (lf 14107824677) (lf 14107824677)) (node (lf 101959) (lf 11701116228620) (lf 101959) (lf 101959)) (node (lf 53841) (lf 6909079025907754) (lf 53841) (lf 53841))) (node (node (lf 10615537167) (lf 7470925982226448) (lf 10615537167) (lf 10615537167)) (node (lf 25413638821) (lf 8740315924047916) (lf 25413638821) (lf 25413638821)) (node (lf 25469519) (lf 8175712672446478) (lf 25469519) (lf 25469519)) (node (lf 51571114048) (lf 7331843665856572) (lf 51571114048) (lf 51571114048))) (node (node (lf 20440228996) (lf 13214557428760) (lf 20440228996) (lf 20440228996)) (node (lf 16654588003474) (lf 8740320487450702) (lf 16654588003474) (lf 16654588003474)) (node (lf 65385173) (lf 12117486886954) (lf 65385173) (lf 65385173)) (lf 209221)) (node (node (lf 13078081645710) (lf 13218583964700) (lf 13078081645710) (lf 13078081645710)) (node (lf 16257413657) (lf 11425701448712) (lf 16257413657) (lf 16257413657)) (node (lf 64342725) (lf 8174890991509540) (lf 64342725) (lf 64342725)) (lf 42759196))) (node (node (node (lf 9804456457) (lf 14595415386184) (lf 9804456457) (lf 9804456457)) (node (lf 31319216777) (lf 22563806248) (lf 31319216777) (lf 31319216777)) (node (lf 5912387943877871624) (lf 12250872046604) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65399509) (lf 13080339181616) (lf 65399509) (lf 65399509))) (node (node (lf 10876100109) (lf 17061789070352) (lf 10876100109) (lf 10876100109)) (node (lf 6589011471) (lf 17070110579758) (lf 6589011471) (lf 6589011471)) (node (lf 30253879953) (lf 6274108103346196) (lf 30253879953) (lf 30253879953)) (lf 214297)) (node (node (lf 48049799) (lf 7261195211407384) (lf 48049799) (lf 48049799)) (node (lf 14961173) (lf 14523474927652) (lf 14961173) (lf 14961173)) (node (lf 108235) (lf 12943194355762) (lf 108235) (lf 108235)) (lf 210263)) (node (node (lf 15418974875792) (lf 17068231524380) (lf 15418974875792) (lf 15418974875792)) (node (lf 8202770973) (lf 12937530994696) (lf 8202770973) (lf 8202770973)) (node (lf 31773257) (lf 16789594468388) (lf 31773257) (lf 31773257)) (lf 14178131155998)))) (node (node (node (node (lf 75397) (lf 14594746656812) (lf 75397) (lf 75397)) (node (lf 7394316839) (lf 6767240414255134) (lf 7394316839) (lf 7394316839)) (node (lf 50691743) (lf 8595176093132812) (lf 50691743) (lf 50691743)) (node (lf 62772939) (lf 14315952304166) (lf 62772939) (lf 62772939))) (node (node (lf 7047339141565572) (lf 8736188997316624) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149547) (lf 14179318127660) (lf 8200149547) (lf 8200149547)) (node (lf 54892173) (lf 6273007786403854) (lf 54892173) (lf 54892173)) (node (lf 31765049) (lf 15966836650034) (lf 31765049) (lf 31765049))) (node (node (lf 23798817421) (lf 14588952197144) (lf 23798817421) (lf 23798817421)) (node (lf 12869165) (lf 13769684058170) (lf 12869165) (lf 12869165)) (node (lf 60999) (lf 6626913899537428) (lf 60999) (lf 60999)) (lf 214313)) (node (node (lf 79387) (lf 15414394371100) (lf 79387) (lf 79387)) (node (lf 5588619561984091158) (lf 5779876012365832) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 124645) (lf 16243339876414) (lf 124645) (lf 124645)) (lf 201607))) (node (node (node (lf 9703941) (lf 13426115510326) (lf 9703941) (lf 9703941)) (node (lf 5513169417) (lf 13765120652318) (lf 5513169417) (lf 5513169417)) (node (lf 101059) (lf 6625950753114124) (lf 101059) (lf 101059)) (node (lf 56941) (lf 12254898578474) (lf 56941) (lf 56941))) (node (node (lf 72205) (lf 6766276462525456) (lf 72205) (lf 72205)) (node (lf 14645746213) (lf 7050091661656108) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853350202382) (lf 6626363338413070) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64084156) (lf 15968178829368) (lf 64084156) (lf 64084156))) (node (node (lf 47001235) (lf 8737289582694424) (lf 47001235) (lf 47001235)) (node (lf 25950509713) (lf 7895069038252096) (lf 25950509713) (lf 25950509713)) (node (lf 25473621) (lf 12941315307556) (lf 25473621) (lf 25473621)) (lf 212283)) (node (node (lf 10069198377856014) (lf 14591636559900) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8739122729) (lf 12940772145160) (lf 8739122729) (lf 8739122729)) (node (lf 27576869) (lf 6274522567693348) (lf 27576869) (lf 27576869)) (lf 26212332568))) (node (node (node (lf 10228231) (lf 13770118172736) (lf 10228231) (lf 10228231)) (node (lf 14105727497) (lf 7895889108576286) (lf 14105727497) (lf 14105727497)) (node (lf 54365831) (lf 7330050516997132) (lf 54365831) (lf 54365831)) (node (lf 12955422593949744) (lf 8386822664648746) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 21378702983) (lf 13213483686928) (lf 21378702983) (lf 21378702983)) (node (lf 31859237549) (lf 15417615608878) (lf 31859237549) (lf 31859237549)) (node (lf 13040390673) (lf 11291507836948) (lf 13040390673) (lf 13040390673)) (node (lf 208131) (lf 8389848737566780) (lf 208131) (lf 208131))) (node (node (lf 28494080644) (lf 12527361092632) (lf 28494080644) (lf 28494080644)) (node (lf 14968357) (lf 14525079255052) (lf 14968357) (lf 14968357)) (node (lf 59093657) (lf 13491876431914) (lf 59093657) (lf 59093657)) (lf 216393)) (node (node (lf 25946308241) (lf 15417615608860) (lf 25946308241) (lf 25946308241)) (node (lf 8202774059) (lf 6204150064894984) (lf 8202774059) (lf 8202774059)) (node (lf 27577895) (lf 12254093272100) (lf 27577895) (lf 27577895)) (lf 27700010012))) (node (node (node (lf 4758337232222555140) (lf 15421659725908) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15965644998792) (lf 6767928951204904) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325522569) (lf 8597237677450252) (lf 31325522569) (lf 31325522569)) (node (lf 31780407) (lf 16791205081136) (lf 31780407) (lf 31780407))) (node (node (lf 6581131785) (lf 7894512839983120) (lf 6581131785) (lf 6581131785)) (node (lf 8468585999) (lf 13218583966774) (lf 8468585999) (lf 8468585999)) (node (lf 108227) (lf 8314801699702804) (lf 108227) (lf 108227)) (lf 212253)) (node (node (lf 9855475836790792) (lf 7472851201331224) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 30702117) (lf 16795915315236) (lf 30702117) (lf 30702117)) (node (lf 25475613) (lf 16241729263666) (lf 25475613) (lf 25475613)) (lf 207763)) (node (node (lf 22051) (lf 17069305270300) (lf 22051) (lf 22051)) (node (lf 16013853) (lf 7331286930716680) (lf 16013853) (lf 16013853)) (node (lf 6489412817325690920) (lf 8175715625236516) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 11842341328936)))) (node (node (node (node (lf 75399) (lf 17068647837740) (lf 75399) (lf 75399)) (node (lf 5299825683971458054) (lf 8737565265909790) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17070649) (lf 12116139466764) (lf 17070649) (lf 17070649)) (node (lf 121453) (lf 7331290957248550) (lf 121453) (lf 121453))) (node (node (lf 7048439728771716) (lf 12526286288912) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6051088909) (lf 12530045447212) (lf 6051088909) (lf 6051088909)) (node (lf 54889101) (lf 21512089614) (lf 54889101) (lf 54889101)) (node (lf 17144231350488) (lf 8597929972496434) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28093784713) (lf 10878090492952) (lf 28093784713) (lf 28093784713)) (node (lf 12869137) (lf 17068231524410) (lf 12869137) (lf 12869137)) (node (lf 111315) (lf 12939141607444) (lf 111315) (lf 111315)) (lf 220463)) (node (node (lf 41760403) (lf 12529507520540) (lf 41760403) (lf 41760403)) (node (lf 25683650199) (lf 6905775927597064) (lf 25683650199) (lf 25683650199)) (node (lf 124647) (lf 16386415975528) (lf 124647) (lf 124647)) (lf 11221713563664))) (node (node (node (lf 37032581) (lf 17066900647990) (lf 37032581) (lf 37032581)) (node (lf 14105727527) (lf 17063668118558) (lf 14105727527) (lf 14105727527)) (node (lf 11406618186253316) (lf 8314800625960972) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 56913) (lf 8315766725174314) (lf 56913) (lf 56913))) (node (node (lf 38083205) (lf 6063276210278416) (lf 38083205) (lf 38083205)) (node (lf 23801976461) (lf 8738941534502956) (lf 23801976461) (lf 23801976461)) (node (lf 32132404879) (lf 8174888038719502) (lf 32132404879) (lf 32132404879)) (node (lf 126142) (lf 16243326221368) (lf 126142) (lf 126142))) (node (node (lf 7612947) (lf 6767239608948760) (lf 7612947) (lf 7612947)) (node (lf 23801712784) (lf 8739906291539008) (lf 23801712784) (lf 23801712784)) (node (lf 25473609) (lf 15964972306468) (lf 25473609) (lf 25473609)) (lf 213313)) (node (node (lf 25677872791) (lf 15227932) (lf 25677872791) (lf 25677872791)) (node (lf 17068585) (lf 5992631513925640) (lf 17068585) (lf 17068585)) (node (lf 26511909) (lf 7330053738222628) (lf 26511909) (lf 26511909)) (lf 14590446446616))) (node (node (node (lf 52236935) (lf 14594751899712) (lf 52236935) (lf 52236935)) (node (lf 22726658697) (lf 6415398032922664) (lf 22726658697) (lf 22726658697)) (node (lf 14114132549) (lf 6274931663331340) (lf 14114132549) (lf 14114132549)) (node (lf 125557) (lf 8177090820087850) (lf 125557) (lf 125557))) (node (node (lf 7258857692533894) (lf 12526287350800) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6626779844921484) (lf 30089966638) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 59089615) (lf 21513662484) (lf 59089615) (lf 59089615)) (lf 206095)) (node (node (lf 14433815) (lf 7893826718952472) (lf 14433815) (lf 14433815)) (node (lf 16016917) (lf 14523739169812) (lf 16016917) (lf 16016917)) (node (lf 47691) (lf 16790411339818) (lf 47691) (lf 47691)) (lf 215375)) (node (node (lf 30241272465) (lf 27669328924) (lf 30241272465) (lf 30241272465)) (node (lf 5660817894048293914) (lf 8174474916549640) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 61198023) (lf 8175028430464036) (lf 61198023) (lf 61198023)) (lf 33328787484))) (node (node (node (lf 20573393543) (lf 17072537792608) (lf 20573393543) (lf 20573393543)) (node (lf 7931189803) (lf 15415736562728) (lf 7931189803) (lf 7931189803)) (node (lf 7614145052117128) (lf 16786373242892) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65400551) (lf 8175717235849264) (lf 65400551) (lf 65400551))) (node (node (lf 9575653213215756) (lf 8739899849088016) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14910510631) (lf 7050093003833398) (lf 14910510631) (lf 14910510631)) (node (lf 15725791765) (lf 6204151675507732) (lf 15725791765) (lf 15725791765)) (lf 210207)) (node (node (lf 9857679021582344) (lf 8739900922829848) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 10844766130431012) (lf 28364533802) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 48671) (lf 26348652600) (lf 48671) (lf 48671)) (lf 217441)) (node (node (lf 91811) (lf 15421642156060) (lf 91811) (lf 91811)) (node (lf 8740697655) (lf 5780013988191244) (lf 8740697655) (lf 8740697655)) (node (lf 31332864681) (lf 8599302482993188) (lf 31332864681) (lf 31332864681)) (lf 22591337512)))) (node (node (node (node (lf 83595) (lf 26222821422) (lf 83595) (lf 83595)) (node (lf 12529537205382) (lf 14589757512734) (lf 12529537205382) (lf 12529537205382)) (node (lf 25954181793) (lf 13490529011724) (lf 25954181793) (lf 25954181793)) (node (lf 62245549) (lf 12117459623978) (lf 62245549) (lf 62245549))) (node (node (lf 40704651) (lf 14175560022032) (lf 40704651) (lf 40704651)) (node (lf 14641550861) (lf 7471616935095340) (lf 14641550861) (lf 14641550861)) (node (lf 27970341004) (lf 6203738553337870) (lf 27970341004) (lf 27970341004)) (node (lf 33484820696) (lf 8316592432643122) (lf 33484820696) (lf 33484820696))) (node (node (lf 7330463521249416) (lf 7469964983286808) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 12868113) (lf 14596199980090) (lf 12868113) (lf 12868113)) (node (lf 108231) (lf 16787446984724) (lf 108231) (lf 108231)) (lf 214325)) (node (node (lf 9998687764228108) (lf 15415736553500) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16930540709030) (lf 6624438387743752) (lf 16930540709030) (lf 16930540709030)) (node (lf 120515) (lf 5992772710976548) (lf 120515) (lf 120515)) (lf 13426105548816))) (node (node (node (lf 39131781) (lf 27700010042) (lf 39131781) (lf 39131781)) (node (lf 7663276581) (lf 7894514719031326) (lf 7663276581) (lf 7663276581)) (node (lf 52791941) (lf 6626088192068620) (lf 52791941) (lf 52791941)) (node (lf 28627505) (lf 15965762908202) (lf 28627505) (lf 28627505))) (node (node (lf 73231) (lf 6415394811697168) (lf 73231) (lf 73231)) (node (lf 31855040165) (lf 7473266202549292) (lf 31855040165) (lf 31855040165)) (node (lf 16383071587470) (lf 12938336301070) (lf 16383071587470) (lf 16383071587470)) (node (lf 62049) (lf 16248963387448) (lf 62049) (lf 62049))) (node (node (lf 7612933) (lf 7893139524179992) (lf 7612933) (lf 7612933)) (node (lf 91699) (lf 7473269960645704) (lf 91699) (lf 91699)) (node (lf 23368217) (lf 22322114598) (lf 23368217) (lf 23368217)) (lf 222127)) (node (node (lf 11016497343630) (lf 28476202012) (lf 11016497343630) (lf 11016497343630)) (node (lf 31748649) (lf 6907425195051016) (lf 31748649) (lf 31748649)) (node (lf 61196965) (lf 6274934884556836) (lf 61196965) (lf 61196965)) (lf 21918923804))) (node (node (node (lf 43855495) (lf 15419385626688) (lf 43855495) (lf 43855495)) (node (lf 31317118601) (lf 7470929203451944) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872708) (lf 8174887770284044) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65399539) (lf 6697286402335792) (lf 65399539) (lf 65399539))) (node (node (lf 14177456166022) (lf 8738250581634064) (lf 14177456166022) (lf 14177456166022)) (node (lf 8316454338906252) (lf 14594320924718) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 30253883025) (lf 16239310198804) (lf 30253883025) (lf 30253883025)) (lf 216337)) (node (node (lf 48050839) (lf 14588952212504) (lf 48050839) (lf 48050839)) (node (lf 30696981) (lf 28366684210) (lf 30696981) (lf 30696981)) (node (lf 42523) (lf 15966582919216) (lf 42523) (lf 42523)) (lf 212309)) (node (node (lf 15414813339792) (lf 13769684058140) (lf 15414813339792) (lf 15414813339792)) (node (lf 8740173357) (lf 7330462296989704) (lf 8740173357) (lf 8740173357)) (node (lf 62770855) (lf 13078728568868) (lf 62770855) (lf 62770855)) (lf 21918938142))) (node (node (node (lf 20573393541) (lf 5569595485728784) (lf 20573393541) (lf 20573393541)) (node (lf 31586604683) (lf 7894516061208616) (lf 31586604683) (lf 31586604683)) (node (lf 8177645701662856) (lf 8175712404011020) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 126647) (lf 8176266991667248) (lf 126647) (lf 126647))) (node (node (lf 23794622093) (lf 10878086297624) (lf 23794622093) (lf 23794622093)) (node (lf 14914706983) (lf 8738942876680246) (lf 14914706983) (lf 14914706983)) (node (lf 32939281045) (lf 8315214016566292) (lf 32939281045) (lf 32939281045)) (lf 218399)) (node (node (lf 29165431433) (lf 11566088993820) (lf 29165431433) (lf 29165431433)) (node (lf 93751) (lf 28366630962) (lf 93751) (lf 93751)) (node (lf 59093200) (lf 32791128120) (lf 59093200) (lf 59093200)) (lf 201065)) (node (node (lf 23264053893) (lf 11566090571806) (lf 23264053893) (lf 23264053893)) (node (lf 8740695583) (lf 11015017211916) (lf 8740695583) (lf 8740695583)) (node (lf 16042568028328) (lf 12116922753062) (lf 16042568028328) (lf 16042568028328)) (lf 15419379335208))))) (node (node (node (node (node (lf 4650039322884967428) (lf 23128208428) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15690632610948) (lf 11840968480798) (lf 15690632610948) (lf 15690632610948)) (node (lf 8470158879) (lf 10189287729164) (lf 8470158879) (lf 8470158879)) (node (lf 62773995) (lf 8175028698899494) (lf 62773995) (lf 62773995))) (node (node (lf 27017945737) (lf 7258445358575632) (lf 27017945737) (lf 27017945737)) (node (lf 31451858058) (lf 23100677164) (lf 31451858058) (lf 31451858058)) (node (lf 61707915) (lf 8176262159829004) (lf 61707915) (lf 61707915)) (node (lf 31779385) (lf 12943168139314) (lf 31779385) (lf 31779385))) (node (node (lf 28097979023) (lf 13214557419544) (lf 28097979023) (lf 28097979023)) (node (lf 90673) (lf 7895892329801782) (lf 90673) (lf 90673)) (node (lf 45639) (lf 8315626333429780) (lf 45639) (lf 45639)) (lf 200999)) (node (node (lf 14863981684872) (lf 13765120637980) (lf 14863981684872) (lf 14863981684872)) (node (lf 8470160919) (lf 32804497464) (lf 8470160919) (lf 8470160919)) (node (lf 6381115388755739682) (lf 16243071440956) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 215971))) (node (node (node (lf 68101) (lf 33337176110) (lf 68101) (lf 68101)) (node (lf 86569) (lf 7471615056047134) (lf 86569) (lf 86569)) (node (lf 25953919136) (lf 6203738284902412) (lf 25953919136) (lf 25953919136)) (node (lf 62770895) (lf 8174891796815914) (lf 62770895) (lf 62770895))) (node (node (lf 44906123) (lf 10877016751120) (lf 44906123) (lf 44906123)) (node (lf 14645748269) (lf 14591636567084) (lf 14645748269) (lf 14645748269)) (node (lf 6020121941324106766) (lf 6626088460504078) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 125164) (lf 8319478650687538) (lf 125164) (lf 125164))) (node (node (lf 40708755) (lf 11565288411160) (lf 40708755) (lf 40708755)) (node (lf 5478632320136138768) (lf 17072526508090) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 126615) (lf 12116681580580) (lf 126615) (lf 126615)) (lf 214327)) (node (node (lf 10069194215795726) (lf 13217241782300) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 14970409) (lf 11703821554696) (lf 14970409) (lf 14970409)) (node (lf 8530729332999330) (lf 8174203796737060) (lf 8530729332999330) (lf 8530729332999330)) (lf 11841667356696))) (node (node (node (lf 51726981) (lf 33328787514) (lf 51726981) (lf 51726981)) (node (lf 14103628297) (lf 7473264323501086) (lf 14103628297) (lf 14103628297)) (node (lf 20746823) (lf 6626363069977612) (lf 20746823) (lf 20746823)) (node (lf 53809) (lf 7331291494119466) (lf 53809) (lf 53809))) (node (node (lf 4865508142411944966) (lf 8737563386861584) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23801973389) (lf 8741140557774892) (lf 23801973389) (lf 23801973389)) (node (lf 13040393745) (lf 8386818906552334) (lf 13040393745) (lf 13040393745)) (node (lf 197891) (lf 8176268602279996) (lf 197891) (lf 197891))) (node (node (lf 28494080658) (lf 14588952206360) (lf 28494080658) (lf 28494080658)) (node (lf 32527697042) (lf 8741145121177678) (lf 32527697042) (lf 32527697042)) (node (lf 56994457) (lf 12254925841450) (lf 56994457) (lf 56994457)) (lf 211273)) (node (node (lf 21650813585) (lf 13768341875740) (lf 21650813585) (lf 21650813585)) (node (lf 16255308313) (lf 6626087655197704) (lf 16255308313) (lf 16255308313)) (node (lf 64342693) (lf 8315628480913444) (lf 64342693) (lf 64342693)) (lf 51147804))) (node (node (node (lf 9808650761) (lf 14596229081166) (lf 9808650761) (lf 9808650761)) (node (lf 12117354301576) (lf 13216704912424) (lf 12117354301576) (lf 12117354301576)) (node (lf 31327621831) (lf 6626912825795596) (lf 31327621831) (lf 31327621831)) (node (lf 64342741) (lf 14317294481456) (lf 64342741) (lf 64342741))) (node (node (lf 6581132809) (lf 7050087903559696) (lf 6581132809) (lf 6581132809)) (node (lf 14911036971) (lf 15421642156078) (lf 14911036971) (lf 14911036971)) (node (lf 15421268398224) (lf 11289873106964) (lf 15421268398224) (lf 15421268398224)) (lf 217369)) (node (node (lf 78361) (lf 7472301445513240) (lf 78361) (lf 78361)) (node (lf 30700069) (lf 14523743364132) (lf 30700069) (lf 30700069)) (node (lf 104091) (lf 13080633310258) (lf 104091) (lf 104091)) (lf 214359)) (node (node (lf 83491) (lf 14183076237340) (lf 83491) (lf 83491)) (node (lf 17070637) (lf 15961199505416) (lf 17070637) (lf 17070637)) (node (lf 31773225) (lf 6697971986495524) (lf 31773225) (lf 31773225)) (lf 14182426123294)))) (node (node (node (node (lf 83589) (lf 15416291016748) (lf 83589) (lf 83589)) (node (lf 7394315783) (lf 7048715393062942) (lf 7394315783) (lf 7394315783)) (node (lf 50163359) (lf 11291505739788) (lf 50163359) (lf 50163359)) (node (lf 62772907) (lf 15965226037286) (lf 62772907) (lf 62772907))) (node (node (lf 7048438653193348) (lf 10877012555792) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6588487181) (lf 14591636560940) (lf 6588487181) (lf 6588487181)) (node (lf 62232261) (lf 10189556164622) (lf 62232261) (lf 62232261)) (node (lf 6777679273082794040) (lf 16241715605554) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 28093784717) (lf 15413589063704) (lf 28093784717) (lf 28093784717)) (node (lf 12869161) (lf 14182002491450) (lf 12869161) (lf 12869161)) (node (lf 36375) (lf 7330601346556948) (lf 36375) (lf 36375)) (lf 199979)) (node (node (lf 8141339) (lf 17063668104220) (lf 8141339) (lf 8141339)) (node (lf 5588619561984085014) (lf 5990982246471688) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 117443) (lf 16244145182788) (lf 117443) (lf 117443)) (lf 213919))) (node (node (node (lf 18092549) (lf 14182432414774) (lf 18092549) (lf 18092549)) (node (lf 14103629349) (lf 14177439085598) (lf 14103629349) (lf 14103629349)) (node (lf 102083) (lf 6907425731921932) (lf 102083) (lf 102083)) (node (lf 29153841) (lf 6626916852327466) (lf 29153841) (lf 29153841))) (node (node (lf 6047408653) (lf 7047751441333264) (lf 6047408653) (lf 6047408653)) (node (lf 14641547789) (lf 7261197895761964) (lf 14641547789) (lf 14641547789)) (node (lf 32132931275) (lf 12113701527566) (lf 32132931275) (lf 32132931275)) (node (lf 64084156) (lf 16380497262648) (lf 64084156) (lf 64084156))) (node (node (lf 47003283) (lf 11840163174424) (lf 47003283) (lf 47003283)) (node (lf 25950507665) (lf 8739493974675520) (lf 25950507665) (lf 25950507665)) (node (lf 23374409) (lf 13078754262052) (lf 23374409) (lf 23374409)) (lf 219451)) (node (node (lf 5155429569463331854) (lf 15416273426460) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8739122713) (lf 15964429144072) (lf 8739122713) (lf 8739122713)) (node (lf 30726757) (lf 11704337454116) (lf 30726757) (lf 30726757)) (lf 13216056901656))) (node (node (node (lf 10231303) (lf 14182024780864) (lf 10231303) (lf 10231303)) (node (lf 14107824649) (lf 8740314044999710) (lf 14107824649) (lf 14107824649)) (node (lf 8106588688450694) (lf 8174475453420556) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64349875) (lf 8316591358901290) (lf 64349875) (lf 64349875))) (node (node (lf 27821153927) (lf 14587878464528) (lf 27821153927) (lf 27821153927)) (node (lf 31856089741) (lf 17066889341998) (lf 31856089741) (lf 31856089741)) (node (lf 21271057) (lf 11703824700436) (lf 21271057) (lf 21271057)) (node (lf 222127) (lf 8389851421921360) (lf 222127) (lf 222127))) (node (node (lf 77335) (lf 6767926803721240) (lf 77335) (lf 77335)) (node (lf 14968341) (lf 14519711049742) (lf 14968341) (lf 14968341)) (node (lf 65385161) (lf 14316510158890) (lf 65385161) (lf 65385161)) (lf 221513)) (node (node (lf 30241275537) (lf 17066889341980) (lf 30241275537) (lf 30241275537)) (node (lf 8471209515) (lf 6626362533106696) (lf 8471209515) (lf 8471209515)) (node (lf 29150759) (lf 6626916047021092) (lf 29150759) (lf 29150759)) (lf 28496930844))) (node (node (node (lf 4758337233296296964) (lf 15421668114516) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15966585310344) (lf 7893828866436136) (lf 15966585310344) (lf 15966585310344)) (node (lf 31329723081) (lf 12938067865612) (lf 31329723081) (lf 31329723081)) (node (lf 31247927) (lf 6697973597108272) (lf 31247927) (lf 31247927))) (node (node (lf 10876099081) (lf 8738937776406544) (lf 10876099081) (lf 10876099081)) (node (lf 14911036943) (lf 14592978744374) (lf 14911036943) (lf 14911036943)) (node (lf 124627) (lf 8596276678510612) (lf 124627) (lf 124627)) (lf 215325)) (node (node (lf 9857674860046344) (lf 8739488605966360) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 30702101) (lf 14523475451942) (lf 30702101) (lf 30702101)) (node (lf 24422941) (lf 16791485081650) (lf 24422941) (lf 24422941)) (lf 211297)) (node (node (lf 84643) (lf 14596199980060) (lf 84643) (lf 84643)) (node (lf 50690733) (lf 8175711867140104) (lf 50690733) (lf 50690733)) (node (lf 33481412265) (lf 8316453114640420) (lf 33481412265) (lf 33481412265)) (lf 13423427475496)))) (node (node (node (node (lf 83591) (lf 24470383662) (lf 83591) (lf 83591)) (node (lf 24606232199) (lf 12528165346334) (lf 24606232199) (lf 24606232199)) (node (lf 11263474171670576) (lf 12253578421260) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 121579) (lf 8175715893671974) (lf 121579) (lf 121579))) (node (node (lf 11278859) (lf 19342571536) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 6767929488075820) (lf 14641550885) (lf 14641550885)) (node (lf 62235277) (lf 12940773718030) (lf 62235277) (lf 62235277)) (node (lf 33484826856) (lf 6909217538604082) (lf 33484826856) (lf 33484826856))) (node (node (lf 28097979017) (lf 6414433812757528) (lf 28097979017) (lf 28097979017)) (node (lf 12868137) (lf 14595394670650) (lf 12868137) (lf 12868137)) (node (lf 111303) (lf 14313536385044) (lf 111303) (lf 111303)) (lf 201009)) (node (node (lf 41760395) (lf 22563803164) (lf 41760395) (lf 41760395)) (node (lf 33199842983) (lf 7327988395808776) (lf 33199842983) (lf 33199842983)) (node (lf 118467) (lf 16798732839016) (lf 118467) (lf 118467)) (lf 11841665259536))) (node (node (node (lf 39129733) (lf 17068650459190) (lf 39129733) (lf 39129733)) (node (lf 7661178377) (lf 7050089782607902) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 8385169370662924) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 56881) (lf 8597241703982122) (lf 56881) (lf 56881))) (node (node (lf 45425293) (lf 11564211523600) (lf 45425293) (lf 45425293)) (node (lf 31856089771) (lf 7472853885685804) (lf 31856089771) (lf 31856089771)) (node (lf 32132402831) (lf 8315625528123406) (lf 32132402831) (lf 32132402831)) (node (lf 122046) (lf 15970863194168) (lf 122046) (lf 122046))) (node (node (lf 7614997) (lf 7048714587756568) (lf 7614997) (lf 7614997)) (node (lf 25816291472) (lf 7895893671979072) (lf 25816291472) (lf 25816291472)) (node (lf 31769177) (lf 16239850215460) (lf 31769177) (lf 31769177)) (lf 215361)) (node (node (lf 25677872783) (lf 25786604572) (lf 25677872783) (lf 25677872783)) (node (lf 17068569) (lf 6203737748031496) (lf 17068569) (lf 17068569)) (node (lf 62247653) (lf 8174478674646052) (lf 62247653) (lf 62247653)) (lf 15415080173592))) (node (node (node (lf 39657095) (lf 15418957791267) (lf 39657095) (lf 39657095)) (node (lf 31317118629) (lf 11842313803816) (lf 31317118629) (lf 31317118629)) (node (lf 10890807817) (lf 12113433092108) (lf 10890807817) (lf 10890807817)) (node (lf 30729813) (lf 8389846321647658) (lf 30729813) (lf 30729813))) (node (node (lf 14175577117830) (lf 6767925729979408) (lf 14175577117830) (lf 14175577117830)) (node (lf 8316454742348964) (lf 33317483566) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 54894225) (lf 12940775290900) (lf 54894225) (lf 54894225)) (lf 211217)) (node (node (lf 40185491) (lf 8738251655375896) (lf 40185491) (lf 40185491)) (node (lf 30702131) (lf 28358766612) (lf 30702131) (lf 30702131)) (node (lf 63069) (lf 12255731147824) (lf 63069) (lf 63069)) (lf 216399)) (node (node (lf 30249665177) (lf 28476208156) (lf 30249665177) (lf 30249665177)) (node (lf 5660817894048289818) (lf 12112896221192) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 61197991) (lf 8315765919867940) (lf 61197991) (lf 61197991)) (lf 33337176092))) (node (node (node (lf 22720877191) (lf 17072526508099) (lf 22720877191) (lf 22720877191)) (node (lf 7931188747) (lf 17065010295848) (lf 7931188747) (lf 7931188747)) (node (lf 8177095005538440) (lf 6697968765270028) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65400503) (lf 8316454725253168) (lf 65400503) (lf 65400503))) (node (node (lf 9575653213215752) (lf 7895887229528080) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8468059663) (lf 7261199237939254) (lf 8468059663) (lf 8468059663)) (node (lf 6128138514200037396) (lf 6274520420209684) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 213279)) (node (node (lf 20574972553) (lf 7895888303269912) (lf 20574972553) (lf 20574972553)) (node (lf 10844766130430996) (lf 14523746509872) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 115297) (lf 27959271480) (lf 115297) (lf 115297)) (lf 220075)) (node (node (lf 84517) (lf 17070915889180) (lf 84517) (lf 84517)) (node (lf 8740697647) (lf 5991120222297100) (lf 8740697647) (lf 8740697647)) (node (lf 33481396905) (lf 6274522836128806) (lf 33481396905) (lf 33481396905)) (lf 13216730873896)))) (node (node (node (node (lf 99979) (lf 28496930862) (lf 99979) (lf 99979)) (node (lf 15829951401634) (lf 15414394379294) (lf 15829951401634) (lf 15829951401634)) (node (lf 25953657505) (lf 15964430192652) (lf 25953657505) (lf 25953657505)) (node (lf 121517) (lf 6626779413372970) (lf 121517) (lf 121517))) (node (node (lf 44898955) (lf 14587878455312) (lf 44898955) (lf 44898955)) (node (lf 8200149541) (lf 7893829403307052) (lf 8200149541) (lf 8200149541)) (node (lf 31730013324) (lf 11289067800590) (lf 31730013324) (lf 31730013324)) (node (lf 33484296408) (lf 7331842323679282) (lf 33484296408) (lf 33484296408))) (node (node (lf 7330465535301768) (lf 7892177451498520) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8737018385) (lf 15420836846650) (lf 8737018385) (lf 8737018385)) (node (lf 126675) (lf 8597925945964564) (lf 126675) (lf 126675)) (lf 219445)) (node (node (lf 9998691925767188) (lf 17065010286620) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16930540709014) (lf 5780425768183816) (lf 16930540709014) (lf 16930540709014)) (node (lf 120483) (lf 6203878945082404) (lf 120483) (lf 120483)) (lf 14182422453264))) (node (node (node (lf 43326085) (lf 28496930874) (lf 43326085) (lf 43326085)) (node (lf 6587435529) (lf 8738939655454750) (lf 6587435529) (lf 6587435529)) (node (lf 28641168005) (lf 8314938064915468) (lf 28641168005) (lf 28641168005)) (node (lf 55889) (lf 16240641863722) (lf 55889) (lf 55889))) (node (node (lf 6316368399) (lf 11839092578320) (lf 6316368399) (lf 6316368399)) (node (lf 25412589197) (lf 7895478670761004) (lf 25412589197) (lf 25412589197)) (node (lf 107089) (lf 14312731078670) (lf 107089) (lf 107089)) (node (lf 62017) (lf 16799258171448) (lf 62017) (lf 62017))) (node (node (lf 22297109) (lf 8737564460603416) (lf 22297109) (lf 22297109)) (node (lf 15494707) (lf 8740319682144328) (lf 15494707) (lf 15494707)) (node (lf 31765017) (lf 12941583743014) (lf 31765017) (lf 31765017)) (lf 198981)) (node (node (lf 13078217176214) (lf 30089960476) (lf 13078217176214) (lf 13078217176214)) (node (lf 31748633) (lf 8174062599686152) (lf 31748633) (lf 31748633)) (node (lf 64346853) (lf 12116654317604) (lf 64346853) (lf 64346853)) (lf 23128201244))) (node (node (node (lf 52252295) (lf 17068242825280) (lf 52252295) (lf 52252295)) (node (lf 23800924809) (lf 7893141671663656) (lf 23800924809) (lf 23800924809)) (node (lf 5911824443228325896) (lf 8315625259687948) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33484564181) (lf 8315767530480688) (lf 33484564181) (lf 33484564181))) (node (node (lf 74257) (lf 13213483693072) (lf 74257) (lf 74257)) (node (lf 8316454742345868) (lf 15418957791278) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 59089609) (lf 16789066016788) (lf 59089609) (lf 59089609)) (lf 220433)) (node (node (lf 41758355) (lf 15413589079064) (lf 41758355) (lf 41758355)) (node (lf 16020005) (lf 55394360) (lf 16020005) (lf 16020005)) (node (lf 63051) (lf 16241460828208) (lf 63051) (lf 63051)) (lf 214357)) (node (node (lf 15418974878872) (lf 14182002491420) (lf 15418974878872) (lf 15418974878872)) (node (lf 8740173341) (lf 8174887233413128) (lf 8740173341) (lf 8740173341)) (node (lf 64868007) (lf 14315683868708) (lf 64868007) (lf 64868007)) (lf 26213905438))) (node (node (node (lf 22720877189) (lf 10464699887632) (lf 22720877189) (lf 22720877189)) (node (lf 23130358922) (lf 8738940997632040) (lf 23130358922) (lf 23130358922)) (node (lf 106187) (lf 8316449893414924) (lf 106187) (lf 106187)) (node (lf 64868023) (lf 8177091625394224) (lf 64868023) (lf 64868023))) (node (node (lf 28089589389) (lf 11840162641944) (lf 28089589389) (lf 28089589389)) (node (lf 14910508559) (lf 7895067696074806) (lf 14910508559) (lf 14910508559)) (node (lf 16796599297220) (lf 8596688995374100) (lf 16796599297220) (lf 16796599297220)) (lf 220447)) (node (node (lf 29167530633) (lf 11840967949340) (lf 29167530633) (lf 29167530633)) (node (lf 8470687283) (lf 16795918985266) (lf 8470687283) (lf 8470687283)) (node (lf 30255718560) (lf 13081975487548) (lf 30255718560) (lf 30255718560)) (lf 207209)) (node (node (lf 30781297317) (lf 6766965536346142) (lf 30781297317) (lf 30781297317)) (node (lf 8740691487) (lf 5780426305054732) (lf 8740691487) (lf 8740691487)) (node (lf 8741766846058664) (lf 6626778876502054) (lf 8741766846058664) (lf 8741766846058664)) (lf 17065021599784))))) (node (node (node (node (node (lf 69253) (lf 13767023562796) (lf 69253) (lf 69253)) (node (lf 15691169481860) (lf 6415396690745374) (lf 15691169481860) (lf 15691169481860)) (node (lf 25954184863) (lf 6624851241478156) (lf 25954184863) (lf 25954184863)) (node (lf 62248651) (lf 12941557526566) (lf 62248651) (lf 62248651))) (node (node (lf 27022140041) (lf 7469551592681488) (lf 27022140041) (lf 27022140041)) (node (lf 88621) (lf 13217241783340) (lf 88621) (lf 88621)) (node (lf 54892229) (lf 8177086793555980) (lf 54892229) (lf 54892229)) (node (lf 16271069753) (lf 13080607617074) (lf 16271069753) (lf 16271069753))) (node (node (lf 21647137417) (lf 13764315330584) (lf 21647137417) (lf 21647137417)) (node (lf 8737021485) (lf 8740317266225206) (lf 8737021485) (lf 8737021485)) (node (lf 61017) (lf 8597101312237588) (lf 61017) (lf 61017)) (lf 202023)) (node (node (lf 14864921996424) (lf 14177439071260) (lf 14864921996424) (lf 14864921996424)) (node (lf 5586648824694721558) (lf 15971293122640) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 118501) (lf 16380510395452) (lf 118501) (lf 118501)) (lf 221561))) (node (node (node (lf 3412485) (lf 26220196918) (lf 3412485) (lf 3412485)) (node (lf 6587436581) (lf 8738252460682270) (lf 6587436581) (lf 6587436581)) (node (lf 25953394848) (lf 6274107029604364) (lf 25953394848) (lf 25953394848)) (node (lf 32139496654) (lf 8315629286219818) (lf 32139496654) (lf 32139496654))) (node (node (lf 53302923) (lf 6414432739015696) (lf 53302923) (lf 53302923)) (node (lf 14642600461) (lf 15416273433644) (lf 14642600461) (lf 14642600461)) (node (lf 6020685853485732878) (lf 6204150870201358) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 125116) (lf 8600953629495346) (lf 125116) (lf 125116))) (node (node (lf 47000211) (lf 6766964731039768) (lf 47000211) (lf 47000211)) (node (lf 25950509737) (lf 7261750335934528) (lf 25950509737) (lf 25950509737)) (node (lf 16934037458070) (lf 12254120535076) (lf 16934037458070) (lf 16934037458070)) (lf 219447)) (node (node (lf 10069198377858070) (lf 13766999693340) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 14970393) (lf 12116138418184) (lf 14970393) (lf 14970393)) (node (lf 28627557) (lf 8314941286140964) (lf 28627557) (lf 28627557)) (lf 13423423281176))) (node (node (node (lf 6907426824589445) (lf 33337176122) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7663276553) (lf 7895476791712798) (lf 7663276553) (lf 7663276553)) (node (lf 54366919) (lf 6696731814679564) (lf 54366919) (lf 54366919)) (node (lf 27566641) (lf 8175716430542890) (lf 27566641) (lf 27566641))) (node (node (lf 21378702987) (lf 12526286298128) (lf 21378702987) (lf 21378702987)) (node (lf 31856089765) (lf 24442858542) (lf 31856089765) (lf 31856089765)) (node (lf 21274129) (lf 8175850111400974) (lf 21274129) (lf 21274129)) (node (lf 203659) (lf 8177093236006972) (lf 203659) (lf 203659))) (node (node (lf 14588969297028) (lf 15413589072920) (lf 14588969297028) (lf 14588969297028)) (node (lf 16654588003474) (lf 8741145926484052) (lf 16654588003474) (lf 16654588003474)) (node (lf 59093705) (lf 22858985514) (lf 59093705) (lf 59093705)) (lf 213321)) (node (node (lf 25946308249) (lf 14180660309020) (lf 25946308249) (lf 25946308249)) (node (lf 8471737907) (lf 8174200038640648) (lf 8471737907) (lf 8471737907)) (node (lf 60132005) (lf 8385997225615396) (lf 60132005) (lf 60132005)) (lf 25812566044))) (node (node (node (lf 9808654857) (lf 15420862808142) (lf 9808654857) (lf 9808654857)) (node (lf 15966585310372) (lf 15415736556584) (lf 15966585310372) (lf 15966585310372)) (node (lf 31325523593) (lf 6697281570497548) (lf 31325523593) (lf 31325523593)) (node (lf 17075377129684) (lf 15966568214576) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 10876100105) (lf 7261194137665552) (lf 10876100105) (lf 10876100105)) (node (lf 6589009423) (lf 17070915889198) (lf 6589009423) (lf 6589009423)) (node (lf 43603) (lf 6625951826855956) (lf 43603) (lf 43603)) (lf 220441)) (node (node (lf 7656975881) (lf 7894513913724952) (lf 7656975881) (lf 7656975881)) (node (lf 30700053) (lf 28362960932) (lf 30700053) (lf 30700053)) (node (lf 55153818) (lf 14317583900722) (lf 55153818) (lf 55153818)) (lf 217431)) (node (node (lf 18979) (lf 14595394670620) (lf 18979) (lf 18979)) (node (lf 17070621) (lf 16236078460936) (lf 17070621) (lf 17070621)) (node (lf 27562537) (lf 6909078220601380) (lf 27562537) (lf 27562537)) (lf 14590448019486)))) (node (node (node (node (lf 99973) (lf 15419380383788) (lf 99973) (lf 99973)) (node (lf 13838868007) (lf 7470927861274654) (lf 13838868007) (lf 13838868007)) (node (lf 25819966622) (lf 11428944694284) (lf 25819966622) (lf 25819966622)) (node (lf 61707947) (lf 16240104992806) (lf 61707947) (lf 61707947))) (node (node (lf 7048439726935172) (lf 11839088900112) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14642600491) (lf 15416273427500) (lf 14642600491) (lf 14642600491)) (node (lf 62232205) (lf 11291506264078) (lf 62232205) (lf 62232205)) (node (lf 33485089513) (lf 16791473516594) (lf 33485089513) (lf 33485089513))) (node (node (lf 28097979021) (lf 17062862796824) (lf 28097979021) (lf 28097979021)) (node (lf 8737021457) (lf 14594320924730) (lf 8737021457) (lf 8737021457)) (node (lf 60951) (lf 8315763772384276) (lf 60951) (lf 60951)) (lf 203051)) (node (node (lf 15481371) (lf 11842310131740) (lf 15481371) (lf 15481371)) (node (lf 5588619561848556566) (lf 6202088480577544) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 117411) (lf 16795511613520) (lf 117411) (lf 117411)) (lf 211867))) (node (node (node (lf 9705989) (lf 15417633194038) (lf 9705989) (lf 9705989)) (node (lf 7663276583) (lf 14589757518878) (lf 7663276583) (lf 7663276583)) (node (lf 104131) (lf 7329638200133644) (lf 104131) (lf 104131)) (node (lf 56937) (lf 6697285597029418) (lf 56937) (lf 56937))) (node (node (lf 38083211) (lf 7469963909544976) (lf 38083211) (lf 38083211)) (node (lf 14645746189) (lf 7472304129867820) (lf 14645746189) (lf 14645746189)) (node (lf 32132931271) (lf 6626775655276558) (lf 32132931271) (lf 32132931271)) (node (lf 64872127) (lf 16792815695928) (lf 64872127) (lf 64872127))) (node (node (lf 7400970914441363) (lf 6415395885439000) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 13217941246096) (lf 7473268886903872) (lf 13217941246096) (lf 13217941246096)) (node (lf 31765077) (lf 13491071125540) (lf 31765077) (lf 31765077)) (lf 209815)) (node (node (lf 21650814607) (lf 17065547159580) (lf 21650814607) (lf 21650814607)) (node (lf 7664849433) (lf 16239307053064) (lf 7664849433) (lf 7664849433)) (node (lf 28625477) (lf 6626366291203108) (lf 28625477) (lf 28625477)) (lf 13426107645976))) (node (node (node (lf 37556871) (lf 14182435036224) (lf 37556871) (lf 37556871)) (node (lf 5335924988247821348) (lf 8741138678726686) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 102985) (lf 8315212942824460) (lf 102985) (lf 102985)) (node (lf 64874163) (lf 7331841249937450) (lf 64874163) (lf 64874163))) (node (node (lf 27824824975) (lf 15412515331088) (lf 27824824975) (lf 27824824975)) (node (lf 25412586125) (lf 25786610734) (lf 25412586125) (lf 25412586125)) (node (lf 25469457) (lf 12116141563924) (lf 25469457) (lf 25469457)) (node (lf 198921) (lf 8390129521055848) (lf 198921) (lf 198921))) (node (node (lf 8139287) (lf 7260508016634904) (lf 8139287) (lf 8139287)) (node (lf 30700083) (lf 28361959444) (lf 30700083) (lf 30700083)) (node (lf 56988313) (lf 15965777612842) (lf 56988313) (lf 56988313)) (lf 210255)) (node (node (lf 30249665183) (lf 25786610716) (lf 30249665183) (lf 30249665183)) (node (lf 5658706694147429402) (lf 6907837511914504) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 62771943) (lf 6697284791723044) (lf 62771943) (lf 62771943)) (lf 30107549724))) (node (node (node (lf 4758337233298133510) (lf 17070935568468) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15966585309320) (lf 8738253802859560) (lf 15966585309320) (lf 15966585309320)) (node (lf 31327621769) (lf 13075507343372) (lf 31327621769) (lf 31327621769)) (node (lf 65400563) (lf 6909079831214128) (lf 65400563) (lf 65400563))) (node (node (lf 10884489741) (lf 7472850127589392) (lf 10884489741) (lf 10884489741)) (node (lf 8468059687) (lf 15417615610934) (lf 8468059687) (lf 8468059687)) (node (lf 108179) (lf 6274245542300692) (lf 108179) (lf 108179)) (lf 217373)) (node (node (lf 9857679021583380) (lf 7473263518194712) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 30689813) (lf 14525086070822) (lf 30689813) (lf 30689813)) (node (lf 49759) (lf 25274906680) (lf 49759) (lf 49759)) (lf 213345)) (node (node (lf 85667) (lf 15420836846620) (lf 85667) (lf 85667)) (node (lf 50428588) (lf 8316449356544008) (lf 50428588) (lf 50428588)) (node (lf 31333388969) (lf 8386821859342372) (lf 31333388969) (lf 31333388969)) (lf 22591331368)))) (node (node (node (node (lf 99975) (lf 42759214) (lf 99975) (lf 99975)) (node (lf 31052354215) (lf 21221628958) (lf 31052354215) (lf 31052354215)) (node (lf 25954187953) (lf 21511565324) (lf 25954187953) (lf 25954187953)) (node (lf 62248621) (lf 8386822127777830) (lf 62248621) (lf 62248621))) (node (node (lf 11279883) (lf 13213483677712) (lf 11279883) (lf 11279883)) (node (lf 8199099917) (lf 7049404466883628) (lf 8199099917) (lf 8199099917)) (node (lf 62229133) (lf 15964430716942) (lf 62229133) (lf 62229133)) (node (lf 33484826840) (lf 7331430006815794) (lf 33484826840) (lf 33484826840))) (node (node (lf 28097987217) (lf 10878093638680) (lf 28097987217) (lf 28097987217)) (node (lf 8737020433) (lf 15420031537210) (lf 8737020433) (lf 8737020433)) (node (lf 126681) (lf 15962810118164) (lf 126681) (lf 126681)) (lf 211253)) (node (node (lf 21247108234) (lf 13216704909340) (lf 21247108234) (lf 21247108234)) (node (lf 25683644055) (lf 8172413332232200) (lf 25683644055) (lf 25683644055)) (node (lf 118435) (lf 16386952846444) (lf 118435) (lf 118435)) (lf 13423421184016))) (node (node (node (lf 43324037) (lf 25812566074) (lf 43324037) (lf 43324037)) (node (lf 14107824679) (lf 7261196016713758) (lf 14107824679) (lf 14107824679)) (node (lf 11406619796866052) (lf 8596275604768780) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 55913) (lf 12942094397482) (lf 55913) (lf 55913))) (node (node (lf 45423237) (lf 6766963657297936) (lf 45423237) (lf 45423237)) (node (lf 25412589221) (lf 7895066353897516) (lf 25412589221) (lf 25412589221)) (node (lf 16383207118022) (lf 12251140482062) (lf 16383207118022) (lf 16383207118022)) (node (lf 64609470) (lf 16245742149688) (lf 64609470) (lf 64609470))) (node (node (lf 11416121877) (lf 7259820821862424) (lf 11416121877) (lf 11416121877)) (node (lf 25816289424) (lf 8740318608402496) (lf 25816289424) (lf 25816289424)) (node (lf 25473561) (lf 16789606033444) (lf 25473561) (lf 25473561)) (lf 217409)) (node (node (lf 25677346447) (lf 26862443548) (lf 25677346447) (lf 25677346447)) (node (lf 31752761) (lf 11288262494216) (lf 31752761) (lf 31752761)) (node (lf 64344805) (lf 8315216164049956) (lf 64344805) (lf 64344805)) (lf 15419375140888))) (node (node (node (lf 43851399) (lf 15418975371328) (lf 43851399) (lf 43851399)) (node (lf 23800925833) (lf 6767241756432424) (lf 23800925833) (lf 23800925833)) (node (lf 14112033289) (lf 6626775386841100) (lf 14112033289) (lf 14112033289)) (node (lf 31779413) (lf 12255703884848) (lf 31779413) (lf 31779413))) (node (node (lf 14177456430730) (lf 7471613176998928) (lf 14177456430730) (lf 14177456430730)) (node (lf 8315629705185420) (lf 13769684058158) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 30253883081) (lf 14315164835860) (lf 30253883081) (lf 30253883081)) (lf 213265)) (node (node (lf 41759383) (lf 13214557434904) (lf 41759383) (lf 41759383)) (node (lf 13388309) (lf 28363014180) (lf 13388309) (lf 13388309)) (node (lf 47643) (lf 23664291888) (lf 47643) (lf 47643)) (lf 221519)) (node (node (lf 30249665169) (lf 30089966620) (lf 30249665169) (lf 30249665169)) (node (lf 96829) (lf 6626774849970184) (lf 96829) (lf 96829)) (node (lf 64872167) (lf 8597240898675748) (lf 64872167) (lf 64872167)) (lf 11841668929566))) (node (node (node (lf 22722974343) (lf 17072546181216) (lf 22722974343) (lf 22722974343)) (node (lf 14376787499) (lf 7261197358891048) (lf 14376787499) (lf 14376787499)) (node (lf 8177644761352328) (lf 6909074999375884) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 126707) (lf 8386823469955120) (lf 126707) (lf 126707))) (node (node (lf 19499129481) (lf 8740312165951504) (lf 19499129481) (lf 19499129481)) (node (lf 14914706987) (lf 7472305472045110) (lf 14914706987) (lf 14914706987)) (node (lf 6128983214411523092) (lf 11702189970452) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 215327)) (node (node (lf 21649239689) (lf 8740313239693336) (lf 21649239689) (lf 21649239689)) (node (lf 10844766128850964) (lf 28366106672) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 12391577405141072) (lf 31180509240) (lf 12391577405141072) (lf 12391577405141072)) (lf 202083)) (node (node (lf 11817509) (lf 17072526508060) (lf 11817509) (lf 11817509)) (node (lf 8740697631) (lf 6202226456402956) (lf 8740697631) (lf 8740697631)) (node (lf 17073763371208) (lf 11704605889574) (lf 17073763371208) (lf 17073763371208)) (lf 13426111840296)))) (node (node (node (node (lf 83603) (lf 30107549742) (lf 83603) (lf 83603)) (node (lf 15828072088710) (lf 17063668112414) (lf 15828072088710) (lf 15828072088710)) (node (lf 25953925296) (lf 16239308101644) (lf 25953925296) (lf 25953925296)) (node (lf 122479) (lf 6697148158074922) (lf 122479) (lf 122479))) (node (node (lf 53287563) (lf 15412515321872) (lf 53287563) (lf 53287563)) (node (lf 6588484109) (lf 8738254339730476) (lf 6588484109) (lf 6588484109)) (node (lf 31728437388) (lf 6625951021549582) (lf 31728437388) (lf 31728437388)) (node (lf 32302651) (lf 8176267260102706) (lf 32302651) (lf 32302651))) (node (node (lf 75283) (lf 8736602387921944) (lf 75283) (lf 75283)) (node (lf 17064489) (lf 17070110579770) (lf 17064489) (lf 17064489)) (node (lf 108183) (lf 8599300335509524) (lf 108183) (lf 108183)) (lf 220469)) (node (node (lf 9998691925767180) (lf 23097530396) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 16929599868054) (lf 6273006981097480) (lf 16929599868054) (lf 16929599868054)) (node (lf 124611) (lf 6274247689784356) (lf 124611) (lf 124611)) (lf 14590444349456))) (node (node (node (lf 51714693) (lf 28505319482) (lf 51714693) (lf 51714693)) (node (lf 14105727525) (lf 7261745772531742) (lf 14105727525) (lf 14105727525)) (node (lf 60140229) (lf 6204150601765900) (lf 60140229) (lf 60140229)) (node (lf 55857) (lf 16790399774762) (lf 55857) (lf 55857))) (node (node (lf 10611335695) (lf 6767238535206928) (lf 10611335695) (lf 10611335695)) (node (lf 31859235499) (lf 8739903607184428) (lf 31859235499) (lf 31859235499)) (node (lf 21274185) (lf 15962004811790) (lf 21274185) (lf 21274185)) (node (lf 31769153) (lf 8316593774820412) (lf 31769153) (lf 31769153))) (node (node (lf 28628560531) (lf 12527360039960) (lf 28628560531) (lf 28628560531)) (node (lf 24474633362) (lf 8741144315871304) (lf 24474633362) (lf 24474633362)) (node (lf 59093717) (lf 15965240741926) (lf 59093717) (lf 59093717)) (lf 200005)) (node (node (lf 13078217176206) (lf 33317477404) (lf 13078217176206) (lf 13078217176206)) (node (lf 8739115545) (lf 8314800089090056) (lf 8739115545) (lf 8739115545)) (node (lf 62245573) (lf 6626778608066596) (lf 62245573) (lf 62245573)) (lf 26217568284))) (node (node (node (lf 70153) (lf 17068653080640) (lf 70153) (lf 70153)) (node (lf 31319216805) (lf 8737566608087080) (lf 31319216805) (lf 31319216805)) (node (lf 5912387393181747208) (lf 8385994004389900) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 64349909) (lf 8597242509288496) (lf 64349909) (lf 64349909))) (node (node (lf 2285640201) (lf 14587878470672) (lf 2285640201) (lf 2285640201)) (node (lf 6589011495) (lf 17068231524398) (lf 6589011495) (lf 6589011495)) (node (lf 54891153) (lf 5992633124538388) (lf 54891153) (lf 54891153)) (lf 211225)) (node (node (lf 41758343) (lf 17062862812184) (lf 41758343) (lf 41758343)) (node (lf 16019989) (lf 31730778220) (lf 16019989) (lf 16019989)) (node (lf 38427) (lf 16378899782704) (lf 38427) (lf 38427)) (lf 218453)) (node (node (lf 15418974878864) (lf 14594320924700) (lf 15418974878864) (lf 15418974878864)) (node (lf 16021037) (lf 6626912288924680) (lf 16021037) (lf 16021037)) (node (lf 60657319) (lf 15964957601828) (lf 60657319) (lf 60657319)) (lf 13216058474526))) (node (node (node (lf 27015844485) (lf 6414020422152208) (lf 27015844485) (lf 27015844485)) (node (lf 31452124834) (lf 7895890450753576) (lf 31452124834) (lf 31452124834)) (node (lf 120523) (lf 8386818638116876) (lf 120523) (lf 120523)) (node (lf 127609) (lf 8319478382252080) (lf 127609) (lf 127609))) (node (node (lf 28089589385) (lf 20413167640) (lf 28089589385) (lf 28089589385)) (node (lf 5442533085787212814) (lf 8739492632498230) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 14872050501780) (lf 6274932737073172) (lf 14872050501780) (lf 14872050501780)) (lf 207141)) (node (node (lf 11015690987656) (lf 21218475036) (lf 11015690987656) (lf 11015690987656)) (node (lf 7664854567) (lf 28369254456) (lf 7664854567) (lf 7664854567)) (node (lf 59093152) (lf 13494292351036) (lf 59093152) (lf 59093152)) (lf 216433)) (node (node (lf 11842341913732) (lf 7259546749259806) (lf 11842341913732) (lf 11842341913732)) (node (lf 8471211567) (lf 5991532539160588) (lf 8471211567) (lf 8471211567)) (node (lf 17073763356840) (lf 8174891259944998) (lf 17073763356840) (lf 17073763356840)) (lf 23128202284))))) (node (node (node (node (node (lf 71301) (lf 14591657289772) (lf 71301) (lf 71301)) (node (lf 85543) (lf 11840971626526) (lf 85543) (lf 85543)) (node (lf 50691767) (lf 8313701114325004) (lf 50691767) (lf 50691767)) (node (lf 62248619) (lf 13078997004326) (lf 62248619) (lf 62248619))) (node (node (lf 27022144137) (lf 7891764060893200) (lf 27022144137) (lf 27022144137)) (node (lf 6588487205) (lf 13766999694380) (lf 6588487205) (lf 6588487205)) (node (lf 62235339) (lf 8390117173024780) (lf 62235339) (lf 62235339)) (node (lf 31773241) (lf 14317562916914) (lf 31773241) (lf 31773241))) (node (node (lf 23794621065) (lf 14176633763864) (lf 23794621065) (lf 23794621065)) (node (lf 6589012497) (lf 8741141899952182) (lf 6589012497) (lf 6589012497)) (node (lf 45591) (lf 12251945788436) (lf 45591) (lf 45591)) (lf 207143)) (node (node (lf 14864921995400) (lf 14589757504540) (lf 14864921995400) (lf 14864921995400)) (node (lf 5588619561984091174) (lf 11013942417416) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 120549) (lf 16792827258940) (lf 120549) (lf 120549)) (lf 199555))) (node (node (node (lf 5509637) (lf 13218609922102) (lf 5509637) (lf 5509637)) (node (lf 7661178405) (lf 13215362741278) (lf 7661178405) (lf 7661178405)) (node (lf 35395) (lf 11288799365132) (lf 35395) (lf 35395)) (node (lf 29153897) (lf 8597104265027626) (lf 29153897) (lf 29153897))) (node (node (lf 7118946179815563) (lf 10877019896848) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8199096845) (lf 17065547166764) (lf 8199096845) (lf 8199096845)) (node (lf 6020685853485730830) (lf 11701384664078) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 121020) (lf 14318905096248) (lf 121020) (lf 121020))) (node (node (lf 40709779) (lf 7892864646271000) (lf 40709779) (lf 40709779)) (node (lf 23801975441) (lf 7472856570040384) (lf 23801975441) (lf 23801975441)) (node (lf 111193) (lf 22053679140) (lf 111193) (lf 111193)) (lf 210235)) (node (node (lf 10069198377858062) (lf 14179318126620) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 31748663) (lf 21510516744) (lf 31748663) (lf 31748663)) (node (lf 27576901) (lf 6204153822991396) (lf 27576901) (lf 27576901)) (lf 12528862129176))) (node (node (node (lf 3936775) (lf 13769707917376) (lf 3936775) (lf 3936775)) (node (lf 14107828777) (lf 8739901728136222) (lf 14107828777) (lf 14107828777)) (node (lf 52792967) (lf 6907838048785420) (lf 52792967) (lf 52792967)) (node (lf 41521) (lf 8316453919946794) (lf 41521) (lf 41521))) (node (node (lf 27821153931) (lf 19342580752) (lf 27821153931) (lf 27821153931)) (node (lf 25413638797) (lf 13218583964718) (lf 25413638797) (lf 25413638797)) (node (lf 25469513) (lf 8389842563551246) (lf 25469513) (lf 25469513)) (node (lf 206083) (lf 8388199470112828) (lf 206083) (lf 206083))) (node (node (lf 28493292676) (lf 17062862806040) (lf 28493292676) (lf 28493292676)) (node (lf 16020019) (lf 15961199519240) (lf 16020019) (lf 16020019)) (node (lf 65389273) (lf 12942120613930) (lf 65389273) (lf 65389273)) (lf 214345)) (node (node (lf 30241275545) (lf 14592978742300) (lf 30241275545) (lf 30241275545)) (node (lf 8471737899) (lf 8314937528044552) (lf 8471737899) (lf 8471737899)) (node (lf 118375) (lf 8597103459721252) (lf 118375) (lf 118375)) (lf 26222821404))) (node (node (node (lf 4758336132710927364) (lf 17070130262094) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8174891678910600) (lf 17065010289704) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31327621829) (lf 8315762698642444) (lf 31327621829) (lf 31327621829)) (node (lf 126583) (lf 16241447170096) (lf 126583) (lf 126583))) (node (node (lf 10884489743) (lf 7472300371771408) (lf 10884489743) (lf 10884489743)) (node (lf 14911036967) (lf 17072526508078) (lf 14911036967) (lf 14911036967)) (node (lf 109267) (lf 7329639273875476) (lf 109267) (lf 109267)) (lf 211229)) (node (node (lf 7656974857) (lf 8738938850148376) (lf 7656974857) (lf 7656974857)) (node (lf 16009749) (lf 14525085546532) (lf 16009749) (lf 16009749)) (node (lf 25475669) (lf 15966851354674) (lf 25475669) (lf 25475669)) (lf 221527)) (node (node (lf 20003) (lf 15420031537180) (lf 20003) (lf 20003)) (node (lf 8740166173) (lf 6909074462504968) (lf 8740166173) (lf 8740166173)) (node (lf 16267907625) (lf 7331290688813092) (lf 16267907625) (lf 16267907625)) (lf 15419376713758)))) (node (node (node (node (lf 71303) (lf 17065558470700) (lf 71303) (lf 71303)) (node (lf 5299825134215644166) (lf 7893140329486366) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 98881) (lf 11703822603276) (lf 98881) (lf 98881)) (node (lf 16386972554410) (lf 6697972254930982) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 7048439728771718) (lf 19339425808) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8199099941) (lf 17065547160620) (lf 8199099941) (lf 8199099941)) (node (lf 62235333) (lf 11703823127566) (lf 62235333) (lf 62235333)) (node (lf 33484559065) (lf 8175717504284722) (lf 33484559065) (lf 33484559065))) (node (node (lf 23798817417) (lf 6062590089247768) (lf 23798817417) (lf 23798817417)) (node (lf 17064495) (lf 15418957791290) (lf 17064495) (lf 17064495)) (node (lf 6165082517612825622) (lf 8597238751192084) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 216367)) (node (node (lf 15482395) (lf 22560657436) (lf 15482395) (lf 15482395)) (node (lf 25683650215) (lf 6624300948789256) (lf 25683650215) (lf 25683650215)) (node (lf 120551) (lf 16248977021032) (lf 120551) (lf 120551)) (lf 203137))) (node (node (node (lf 18106885) (lf 15419383005238) (lf 18106885) (lf 18106885)) (node (lf 6587436553) (lf 15414394385438) (lf 6587436553) (lf 6587436553)) (node (lf 100933) (lf 8174063136557068) (lf 100933) (lf 100933)) (node (lf 29151793) (lf 8175029235770410) (lf 29151793) (lf 29151793))) (node (node (lf 45423243) (lf 8736601314180112) (lf 45423243) (lf 45423243)) (node (lf 25413638827) (lf 7894516598079532) (lf 25413638827) (lf 25413638827)) (node (lf 32132931215) (lf 6697144399978510) (lf 32132931215) (lf 32132931215)) (node (lf 126190) (lf 15968447265848) (lf 126190) (lf 126190))) (node (node (lf 76309) (lf 11840166320152) (lf 76309) (lf 76309)) (node (lf 25816291496) (lf 7895481355115584) (lf 25816291496) (lf 25816291496)) (node (lf 23374361) (lf 14315704852516) (lf 23374361) (lf 23374361)) (lf 211265)) (node (node (lf 25677872795) (lf 24441805852) (lf 25677872795) (lf 25677872795)) (node (lf 16255315481) (lf 5851894024521736) (lf 16255315481) (lf 16255315481)) (node (lf 28625445) (lf 6696735035905060) (lf 28625445) (lf 28625445)) (lf 14182424550424))) (node (node (node (lf 43848327) (lf 14594341644352) (lf 43848327) (lf 43848327)) (node (lf 23800925861) (lf 11842310658088) (lf 23800925861) (lf 23800925861)) (node (lf 9816541705) (lf 8596687921632268) (lf 9816541705) (lf 9816541705)) (node (lf 16937804211378) (lf 8176266186360874) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 10877042234502) (lf 17061789064208) (lf 10877042234502) (lf 10877042234502)) (node (lf 31855037069) (lf 28476208174) (lf 31855037069) (lf 31855037069)) (node (lf 54894281) (lf 12253580518420) (lf 54894281) (lf 54894281)) (lf 208137)) (node (node (lf 14430743) (lf 7471614250740760) (lf 14430743) (lf 14430743)) (node (lf 16016933) (lf 14522665423892) (lf 16016933) (lf 16016933)) (node (lf 65385113) (lf 16240655521834) (lf 65385113) (lf 65385113)) (lf 213327)) (node (node (lf 25946305169) (lf 26862449692) (lf 25946305169) (lf 25946305169)) (node (lf 5660817894048293930) (lf 7330049980126216) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 64869095) (lf 7330603494040612) (lf 64869095) (lf 64869095)) (lf 30115938332))) (node (node (node (lf 4758337233298133508) (lf 17072526508067) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 87595) (lf 13216704918568) (lf 87595) (lf 87595)) (node (lf 8177645701663940) (lf 16236615331852) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 127735) (lf 7331292299425840) (lf 127735) (lf 127735))) (node (node (lf 10884489737) (lf 7473262444452880) (lf 10884489737) (lf 10884489737)) (node (lf 6319525391) (lf 17066889344054) (lf 6319525391) (lf 6319525391)) (node (lf 109141) (lf 11427312061460) (lf 109141) (lf 109141)) (lf 220445)) (node (node (lf 9857679021583368) (lf 7895475986406424) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 10840917301282836) (lf 14523744937002) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 48719) (lf 25543343160) (lf 48719) (lf 48719)) (lf 215393)) (node (node (lf 87715) (lf 17070110579740) (lf 87715) (lf 87715)) (node (lf 97855) (lf 11014211902476) (lf 97855) (lf 97855)) (node (lf 33481411241) (lf 8597928093448228) (lf 33481411241) (lf 33481411241)) (lf 12529536101416)))) (node (node (node (node (lf 75403) (lf 25812566062) (lf 75403) (lf 75403)) (node (lf 31052353159) (lf 13215362735134) (lf 31052353159) (lf 31052353159)) (node (lf 25954187937) (lf 12940773193740) (lf 25954187937) (lf 25954187937)) (node (lf 121573) (lf 6274935689863210) (lf 121573) (lf 121573))) (node (node (lf 37558923) (lf 13763241588752) (lf 37558923) (lf 37558923)) (node (lf 14645746219) (lf 7260510700989484) (lf 14645746219) (lf 14645746219)) (node (lf 31730013380) (lf 5992632319232014) (lf 31730013380) (lf 31730013380)) (node (lf 17144231350488) (lf 8175854943239218) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6203464102779016) (lf 6766277536267288) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 17064493) (lf 17069305270330) (lf 17064493) (lf 17064493)) (node (lf 111255) (lf 16237689073684) (lf 111255) (lf 111255)) (lf 212277)) (node (node (lf 9996488740972556) (lf 13766462820380) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 13081309170838) (lf 8313150821636104) (lf 13081309170838) (lf 13081309170838)) (node (lf 124651) (lf 16799269709932) (lf 124651) (lf 124651)) (lf 13216054804496))) (node (node (node (lf 51712645) (lf 26222821434) (lf 51712645) (lf 51712645)) (node (lf 14103629321) (lf 7472302250819614) (lf 14103629321) (lf 14103629321)) (node (lf 55939781) (lf 6203875723856908) (lf 55939781) (lf 55939781)) (node (lf 28627537) (lf 13079533875242) (lf 28627537) (lf 28627537))) (node (node (lf 11839114384516) (lf 11839089432592) (lf 11839114384516) (lf 11839114384516)) (node (lf 23264578189) (lf 8739491290320940) (lf 23264578189) (lf 23264578189)) (node (lf 14321487285390) (lf 8175025477673998) (lf 14321487285390) (lf 14321487285390)) (node (lf 64609470) (lf 16795500060728) (lf 64609470) (lf 64609470))) (node (node (lf 22295061) (lf 7470927055968280) (lf 22295061) (lf 22295061)) (node (lf 13217941246096) (lf 8741143242129472) (lf 13217941246096) (lf 13217941246096)) (node (lf 31765065) (lf 11704633152550) (lf 31765065) (lf 31765065)) (lf 219457)) (node (node (lf 25677344399) (lf 27669322780) (lf 25677344399) (lf 25677344399)) (node (lf 14963225) (lf 6625950216243208) (lf 14963225) (lf 14963225)) (node (lf 61196997) (lf 8596691142857764) (lf 61196997) (lf 61196997)) (lf 17068642594840))) (node (node (node (lf 52240007) (lf 15418957792832) (lf 52240007) (lf 52240007)) (node (lf 31319216807) (lf 7048716735240232) (lf 31319216807) (lf 31319216807)) (node (lf 14114132489) (lf 6908250365648908) (lf 14114132489) (lf 14114132489)) (node (lf 30722645) (lf 6626917657633840) (lf 30722645) (lf 30722645))) (node (node (lf 14177456430726) (lf 7893825645210640) (lf 14177456430726) (lf 14177456430726)) (node (lf 8316454742348940) (lf 14182002491438) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 28105872017) (lf 15964432289812) (lf 28105872017) (lf 28105872017)) (lf 215313)) (node (node (lf 40185479) (lf 13764315345944) (lf 40185479) (lf 40185479)) (node (lf 30696997) (lf 28364587050) (lf 30696997) (lf 30696997)) (node (lf 42571) (lf 12942925920304) (lf 42571) (lf 42571)) (lf 211285)) (node (node (lf 13215790084240) (lf 33317483548) (lf 13215790084240) (lf 13215790084240)) (node (lf 17070651) (lf 6908249828777992) (lf 17070651) (lf 17070651)) (node (lf 62770887) (lf 12941289091108) (lf 62770887) (lf 62770887)) (lf 13423424854046))) (node (node (node (lf 27017941639) (lf 10464695169040) (lf 27017941639) (lf 27017941639)) (node (lf 5372023466279846922) (lf 7472303592996904) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177645701663880) (lf 7331287467587596) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 126695) (lf 7331842055243824) (lf 126695) (lf 126695))) (node (node (lf 21647138445) (lf 8741136799678480) (lf 21647138445) (lf 21647138445)) (node (lf 14910510607) (lf 7894517940256822) (lf 14910510607) (lf 14910510607)) (node (lf 32940337813) (lf 6626364143719444) (lf 32940337813) (lf 32940337813)) (lf 217375)) (node (node (lf 21649238665) (lf 8741137873420312) (lf 21649238665) (lf 21649238665)) (node (lf 10844766130423828) (lf 14525088692272) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 30255981217) (lf 31717382200) (lf 30255981217) (lf 30255981217)) (lf 207203)) (node (node (lf 5263725831013024772) (lf 6063278089326622) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740695599) (lf 6624438924614668) (lf 8740695599) (lf 8740695599)) (node (lf 17073763371176) (lf 6626366559638566) (lf 17073763371176) (lf 17073763371176)) (lf 15415754145832)))) (node (node (node (node (lf 99987) (lf 30115938350) (lf 99987) (lf 99987)) (node (lf 8104935117636742) (lf 12528166399006) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25953925280) (lf 5851894561392652) (lf 25953925280) (lf 25953925280)) (node (lf 29138479) (lf 6908254392180778) (lf 29138479) (lf 29138479))) (node (node (lf 40705675) (lf 17061789054992) (lf 40705675) (lf 40705675)) (node (lf 14642600485) (lf 13217241789484) (lf 14642600485) (lf 14642600485)) (node (lf 31730010252) (lf 8174063404992526) (lf 31730010252) (lf 31730010252)) (node (lf 32298555) (lf 8317004749506610) (lf 32298555) (lf 32298555))) (node (node (lf 13380115) (lf 6063277284020248) (lf 13380115) (lf 13380115)) (node (lf 12866065) (lf 15421642156090) (lf 12866065) (lf 12866065)) (node (lf 126663) (lf 11429486808100) (lf 126663) (lf 126663)) (lf 210231)) (node (node (lf 9998691925764108) (lf 12530044393500) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16930540702870) (lf 6624850704607240) (lf 16930540702870) (lf 16930540702870)) (node (lf 124579) (lf 11429459545124) (lf 124579) (lf 124579)) (lf 14594739316752))) (node (node (node (lf 43330181) (lf 30107549754) (lf 43330181) (lf 43330181)) (node (lf 7661177353) (lf 7472852006637598) (lf 7661177353) (lf 7661177353)) (node (lf 8036632260609156) (lf 6274519346467852) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28615217) (lf 6697972791801898) (lf 28615217) (lf 28615217))) (node (node (lf 10615529999) (lf 7259819748120592) (lf 10615529999) (lf 10615529999)) (node (lf 31855040141) (lf 7895890987624492) (lf 31855040141) (lf 31855040141)) (node (lf 10892382737) (lf 7331287736023054) (lf 10892382737) (lf 10892382737)) (node (lf 49729) (lf 8386962519522364) (lf 49729) (lf 49729))) (node (node (lf 28628560517) (lf 20416322584) (lf 28628560517) (lf 28628560517)) (node (lf 32528492194) (lf 7895895551027278) (lf 32528492194) (lf 32528492194)) (node (lf 56994505) (lf 16240118650918) (lf 56994505) (lf 56994505)) (lf 206149)) (node (node (lf 13078217174158) (lf 24442858524) (lf 13078217174158) (lf 13078217174158)) (node (lf 16257413673) (lf 6203875186985992) (lf 16257413673) (lf 16257413673)) (node (lf 62245541) (lf 7330466055086116) (lf 62245541) (lf 62245541)) (lf 24470383644))) (node (node (node (lf 5509489161) (lf 14183106911304) (lf 5509489161) (lf 5509489161)) (node (lf 31317117577) (lf 12529507523624) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877872648) (lf 8597100238495756) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65399525) (lf 12942899703856) (lf 65399525) (lf 65399525))) (node (node (lf 6581132813) (lf 15412515337232) (lf 6581132813) (lf 6581132813)) (node (lf 8468586027) (lf 14596199980078) (lf 8468586027) (lf 8468586027)) (node (lf 59089553) (lf 6203739358644244) (lf 59089553) (lf 59089553)) (lf 213273)) (node (node (lf 48053911) (lf 7050088977301528) (lf 48053911) (lf 48053911)) (node (lf 30702137) (lf 14522669618212) (lf 30702137) (lf 30702137)) (node (lf 63003) (lf 23932727346) (lf 63003) (lf 63003)) (lf 221525)) (node (node (lf 7894515137982608) (lf 15418957791260) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 16021021) (lf 6697281033626632) (lf 16021021) (lf 16021021)) (node (lf 119401) (lf 16239836557348) (lf 119401) (lf 119401)) (lf 13426109218846))) (node (node (node (lf 22722974341) (lf 10464703033360) (lf 22722974341) (lf 22722974341)) (node (lf 16103487915146) (lf 8741140020903976) (lf 16103487915146) (lf 16103487915146)) (node (lf 104075) (lf 8597924872222732) (lf 104075) (lf 104075)) (node (lf 16271600185) (lf 8389847126954032) (lf 16271600185) (lf 16271600185))) (node (node (lf 23798817423) (lf 12527360030744) (lf 23798817423) (lf 23798817423)) (node (lf 5444222897855681550) (lf 7895480012938294) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 16796599297172) (lf 12114506833940) (lf 16796599297172) (lf 16796599297172)) (lf 208165)) (node (node (lf 7610840062175368) (lf 21221620764) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8470687271) (lf 31193878584) (lf 8470687271) (lf 8470687271)) (node (lf 59089056) (lf 14318926078012) (lf 59089056) (lf 59089056)) (lf 218023)) (node (node (lf 15691170269858) (lf 7892865451577374) (lf 15691170269858) (lf 15691170269858)) (node (lf 8471211551) (lf 6202638773266444) (lf 8471211551) (lf 8471211551)) (node (lf 17073762832552) (lf 8315628749348902) (lf 17073762832552) (lf 17073762832552)) (lf 26217569324))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e80417facce634a5fe728582d57f8c0c20b543ff2dc83fd264ca622648ae97f7c7a219c873537dce7237d5fdb6b69b0e1b19a517f5c9be2bd5fd33c18e457f3cede7f1cf063705f9f3388cda2d154af2878dba3c68ec134dd31a34d8cde34a8a8e52d8ada2a7923e2a594ae2638a8252c8ace5299f0a3b68f16374831a7f19f9e0cd5f872b6831e2ba8ed63c6829a2009f857e2df8a3785fcb29a8ada0c79fa20d25f9f3378d361ea8d567e78d5d7f1ccde34d8d2a2a78a8248f826a52c5fc317b9ce97efc9ce27f49f721b89f57eec9a623d89317edc9ce27d5fb30c687b60cd5faf0cd9fab7c98dbd7e9c3160a69f1a0d25fa377582d9048c29a7da411f047800a0485f9f34a8d262a59f7b2e69f3f2d98bf13f5cbbe34c4d3734d94b62a38cde7cf8fd23f58d4e3578c067cb8b9a34c4d3734d9f7735f94a934dccde34d93ee3adc8123584d374c69f7652987be7de831e2b88d363288eb652d8a527e6c2767d15f6f09a9f472729f4534ddf6e34d9f731f79af73378d6134ddf3e7dc93ee7e694aa34d9af61f2931934dcfd220594a252986761eb8d357e6df3e204883d34dcd366b05f737dc94aa5298cde7cf8fd232c8d6220394a219f86764c687be6b05f737dd9f720c593197e5ca9e0c05f732949f722728ca24c687ca09d9f457e4ca52272829a09b834a7d289e97e3c74a1c45f8b3c68ed57e1cde20d25f833338d317dfca9e7cd5f7b2b59f757d9c32606283713acc7663ac5f5329789ca7d451637d389e939bcee639b4eb32728a5e0a6826e0b68dba36f8f1a3c58de23ac834a2aa89e93adc3162b589ca0ea9f660e9916248f8a5e0a689ea3ac8eb63c58f063798dbe37583460b5833306e83317cfdf3e7ddccc252c5f732b39f6f75c94b57dacae21fa831e0d25f4319d86e57cfc7aa32887da7cf94b67d093ee0e69d717d0d31a7d98ad627283167d089ea297923e0e99d717d9ca8e09a923e7d8c3a62be5f3f4c68ad62728ca22949f3e7d7c27627a5f3f1f6931a2b587aa3ad8f063759f5e4fb9f3e1ea83360c694a57cfc25e09a923e2a79f3d7d7ceb63c18dd62b583167d6c2760cd5f573c18eb57d4c9ea0b69f4f3ac8f1636f5f4b3ac8f163795f4727a9f433ad8f0637583357cfc38a0aa83017cecb9a3575f370ac83017ccc17a0795f2f32c8cbe2d15f2b3b98df17c9cf163745f233788f1a3975f1f0c59db67c6c3367c5cde23c68dcd7c4c9062b25f0f2a08d297c2ca6a2ba5f070c983750fbc05e0fb5f0321b89f97bfcbba2ed8a497beccf235846872cb8b3609586857bdcb362c7809e10e5ef32d98bed7bbcb6a2fb45030f7813615d85017bac1f205b457f303813615f85017b9c1462b25ee32a58a497b7ca9e0c15e4f2ec8c1679384417b6cc9a34a5ed72d98ba612b8bed7b4c3e21a25ecf2e984ae7a05ecb3259ea17b1c24a19ec3e219e5ec304a85de13b5ebf0f8871e10d5ebb3398a962f98d2d7adc14213f486b213886939fced239f5eb32468ac97abc24a01c8281158c5621405eab22380417a9c84e27888657a8c24a7a7c3e21a15e9b29f8a497a5cb6a2fc577302089f20a34d37325867d349cd2628a8d35386cb727984d8b3868d8a78b4d8736180050dbc36e0674dcb0f59771245c9162b24d973658dc97a4c0ae2925e8f02d8a497a2cb9a2fc5e870f5807616683f97a0c0aa10e5e7f2e19e7b0f583fd79dc0220a34e033c38e01382c3d60218b8a1014d8b3628e09302c85602b89662eb88951a0cc0a2b2442f2d1804210b8b460108cf60b0873d102c3d62e18c9610280121a05e3b0f59e3979cce06385cf123855e6f2e19e6b0f5800e1025e672e19e5f0f59e5d798c3d61025e5f01d8409796cc0e13e5e370f59e35795c8520218b8a21f5e533038501793c01e13f5e4b2a688ed791c3d60218b8a1005e43306814a1405e3f325868578ecb86325868600484093bacd8a3ba8b0578dc67a19f80122c4840978cca7a2bd5e2f0f48096177841d78acda6789cf1a37841af2e68be906ac1aa00781ad788c0922e4841d787d4ba2f2956d786c14a2b25e170508c0e1415e133bf8e912ffca8a2708af52fecbfe2c28bf9783c9ce29e8a4975cca8e2be4c8b2688c7f23d896d31bcc6e3228c7e75c4c6f7328c6e7335dcb772838223cc32601048e723c8a262395e0b3048ac9781c9022b25e032a6830577fca9a0c25dfb3b69df73c58eb177ccad20cc8aea3748f163b65def0f583da1345deb2a289aa2bc5de722288f6267896d778c9b62bc5ddf5df97a611a97b5776cc161415dd73788f1a36e5dd32a783090c3c31a1ef87a10bec30e28b82f9773c1461405dcb0ad83220e05dc72da8be9770cc2676fcc2e2d15dbb76e93aa1ec935576ec7b61f3954976dcae20c59da176ccc2a30c8b4576bc7421f89dab19d8711769c6761eb86e5768c7f26155d9f76787661d295f1767d2ce1d092a5615c2a20d2413b04c813a2b2577301f84095c8c24a1a0405b5dc805a01497215dcd8560129771) (ReplayFast.packedGroup 6 0xf784f913fc3de13f467f0f8867d5c8c3e25c860ab0ac9dd12bdca8a2bd457f0f7857d7b3c3da7b35e430f79e41829cbbe34949ff2a089fd828c3462ae8945827c88a26b88ed823c0220a2607323d89357f2c29a7f26047088811d7ceccee7ce60372228a49807c3020c2827a52d5f472328a492bdc9b62bd5de33378d31615ce8a36f82d6285829a22f9412265a0353a3cca23494e1f0ac83051dec18a06480411d4c13e0ca46377eb82d102fc68a2ff87523a3863602f8a822a38a961de40bf18d9af619787de3a387522ff868a1d8863a02f87b67d14dc33488d462ef8c2232449ff3308d2902fc762497954a27f8af21f288263998f0637080bd18dce8e1d48bfe1a2a08e80786363878d765618a8a29e9855387cd7649d46372ff868a18e8e8e1d48d7649d95862be8af218d83ae270822208a8bfa55b9e1e03297b518dce8e561839619b8635378cae20a6834918dce8e561868a2ff8752823839618d91851dfcad609a9fb11d4cbfe1d48a9e2a48d7e82743ff0f583fd1d4cbfe1a287521df87b61f6863a1d8865e72f477f337877e5518ad635f954a80ca0665038ca20c587ca7e69de229595411dfccc281947532ff868a35fa0720c6a0a61df8752561953a18e8afa33c838e0e88af23588d5e811918625d87de30e8ae2828951e0d38de237b8f1a3bf8da638781e61198601829cbfe81c87b60c68d7e1a2863a8278afa0e383a28118ae21fa88263978f1a378834e35da0a34618176547609f35d958581ccbfe807cd7655340bf0b480be03291762709541458c9a624b4e8f35f8bfd39bcf063a3477b55a954a55f9272032877a45849ff097826a27f954537ccdf239b88257d1c7da72f5f0b8208825377ce72377585755b958203291632b5826a0b49faa7ec4e931ea8d492ffcbfe615955e2a39de2615955e2ff8a8e3a492621a295520328cde3579f0a1db91617c2cd467de8d21615c68a54f8bfe3a492622b9831a7d19552615952682583b6542865e1f686161ef9aad615ca6a2b48ada1d6829e8078dba3708f1a3c18de23b798567c29412260899a5559ff245e5f472b48ada2639f0a374cdd23b64e932ff953e0c68a9e337a072557a0663288cc255687be3a48ad67789f46295955181ccbfe3378a9e54f831a2b48d2a3288cc255687be3a48a527d1603b3398d313a4c25e09d89fe5564bff1a2956282792621e18d725578bc63a494122ff917a19ba07218f8a8a80e4bff1a295621e183962bf8bfe5548bfa03297c6089950a1859cc9374cf16374a009827e09e50495621a28d725578a922be8af20e8897645e863e268955605ea0227789551808c0c6808609f826a032557609b35c9561825c8167be60930588041279c9ca279608f1df877a49d608b2b59ddd820df263986053301923d808e0220798e8e3c18dad3a4d2620a683162b8834229da05236e8dc63c68efe3788e920d287de4988a762f1a082821ca2a35860834988afa2bc83ae25d89c226c955255580ca81fc88622f607b3bf8e1e18060773a68da581cc68a45e863e19b9cca7788bf981bca8227f606b2b59f45819ca9e34a606334c8ba2292605f3378d29615cae27dc9855363c0063b48d8d816cb662d160570a682d9814c29a1e1a01d813c2b277f604b2b888066154ee77c98da93aecee63ae60475088d765044db739c8db5810dfc636b4e9b3c68e9918dc68a18da03a80fca8a778603b1a2811e5e980be0319265794c13a018816d0b8c3de79442d30b88a0e0b451633288cc255682662728ad629791620b860370e5917980cc38e4c6602f2af8aa60cd602b7f18e6527fc9ce27f60272728a5a09d8caa2b589e927dc9ce27d5f032739f01808cbce29b80c6221897e22f4efb3bf8ef97d7ca2e2918d2977ecad22b68cc255689ca2949f5e77e8ae97d7cca23309f5e5565ddf0999f5127fccc227f54b329794b138fdbfa1259ddd1c5c71638f8f1a36ea01f09982d9388ce72388601b1048715391cefe387468b1a294aa39160177ea82d9804cca2352600f2f088bd802c31a1ef82660cd600723d8ac91ccc2762b58caa7d1472f1cb8a461cc60030a69f517ffc9be2bf5ff725781a952ec10677f4f0377d8f0152dc0f2038804152accf22038d61529c7121e88e42394cf1639454a33c68e3d4fbc676742531b2a48af93b0cf1a3b08a1d48fccea33b8b453a9c69e6934d373bf8ea51a2d4a24c6868a39194aa4fb9ff652d83a648f8d3652e875e29d82a20c58ae25295ffb03082dd7fdcd3635c94b9529c26652954ab34d94ba0e68d7252d4e4752a8d3635d94b91a2d4a21a28e464fb54a70b68dba3c68de261587fe52954b309a82d9391d31a34d94ba0a883162b894a61ff985637a8f063918fd3334874e76a468b4c68d3652e94a21a28fd252d8a9229e923e52c829e1d79f772b5826a527ccaa7d44fd328a8eb67dd468b7fd881252994a23f48d622918cea0dd949e0c887fa1a286766b15ff77dd8afa52d430f19d830d7fcc19a7795fef)) (q (ReplayFast.packedGroup 6 0x230955a4989346227917a557899a8088ede29a8cc227d9552030a09d2ffc29e1d794b1230d55e82692625578a6a4d1826a2b4889e45e899a8088eda77d89e621789ea3288ede7f18e6e23092622ff9f867ae80ba549829e0b548c355480c22308bbe3a360eb52b926229a8a765579d72558609f39b9fc682760cf7b084d9829c29a05e82d67f9dfc683249e3221817a278a0c9615e0ce27a49e339b88bd230c8c222f89e27f94e8f4988a5e7d58e8e27a54af615a0a625d889e45e926226d89a255495560308a7222194ae5588bc222f8e96365934609987760b460c309a8ad683082d152bd8568298aee52b955a3309fb624787da35554af498a0a64d1826661589b655489a255588862b78a72227917a03089ca83a8cce33995260a794ad83ae0a64d18ad6498826661589b6554889e45e80c22bba0e9841c29a793c17a7936103044a0ff008828183aca7234a8d323288bbe83a89e983ecd3637b60f77e988e9615d2628299c125588a76227917a4d183ae8318af25568a8a2b5826a554a0960308bc254998560a7875e54f9f267d4831a328a0f33a4833583bc07205b4a1f2879e1222f54af52b82d583addf661560e700b8281837ce9a25360cb37a8ea279360a722783c1827ca8281b8cc20979fb60b5885e28588b56c6c8fe24c42df0a7875e0b7550b221894533fcb7634b489f6c68cfe25d8afe33f89766c69c12558a0ca4988a766c68396504829a4d18cfe25d889e09a950a0b5600f0a683160d15b1b829955e33f8bfe263898255495560428a962f9a09d33fdb1a26f8cfd7e6ca7a2be5f93221a00d6c6d55e35c9b197dbc2b60105b1b557926233f95626c68eda7db93456c6e0ba2b3955a66aca823309fb62478d4533fccfe2bf92627e499aa1dd956166accfe7e49f9a556a0de66a8a823309fb66c680820a0869a0929ac9838cbbe34b60df4989f921dd825e7e6955a81b95617e6d55e2b39f99836c8f625a60d730f894d807caba2515f9333f9ae5096c2b609659772ec84413b1de0a3124d8f3088d5533fe01e33f4b073638b0533fd26265d95621dd8ec64d18cfe65d95620e59412498829a29d950a0b74ec74989976558955e1dd92624d1a0223b79fc633f82660b44cff4d199765589f920e59412832889f498829a0c58ae229d89ca2b5826a54294b21d7952683495528358de23798df677d89e627a889e33f8ec5835c7de7be60d32a28af1542c31636e9e265425f9349893467e4955d7dbdf262b49f6d833df4e0b560cb556a0c729e8af17c0ca7e7c060c334189e9829e09a55760a30218b8a79860232b4a0b965dd976807e01e26f955d807d3464989f932b49f917e9ca3e34c59774d199768078a822b49fa5807d9762a09f9a7e9caf25575f9b4d19f92498597765d9346498955a2b589be5579f9382e8eda7c99f6f802953d65ddf6e65d9346498955a09a8ad62978bfe82e8eda3b79df639b9fc627a82d63288a160a795267ae955282988bd7e1ca962f988ea28f8d2d542c34a542880254f59774d19262556826a2b58a5e65d89be26e89a655783b6554955682e88863b69df627a8ca27e4829e5498ce67e15f9309a8ad6297a0ba3b69df627a8ca23b58ada2728ec23339f876bd8d2a0d78d46288890e2b2597765d9f6f5579c132a38af165dd346498955a09a8a5e65d81523c3831a54f59774d1926209a8a5e2b5a0ba3b69df62798bfe02e885e7db955222a889e3b88efa3b58e9a2b983b624f8c227e482ca0a795263399d667e1823265d860612b8c9254285f67045f934d192622b58a5e82e8ee23be8ed63a68ae60ed8ada2728ec23339f8608c86063248c3a3575f8705c819a0d995562538c3a35a5f6f2f988e52ffcbfe4d15ec3019806e27e40a30288a49796c87a7ed5e4f2b7a0a1788ca868075df32b39f91769c97e8084f1b2b59f993c5cae27e94f132b59f6d3c3cada77c4f0729a9f853accae23ac4eff1d09da5264cada26443ef2d883ed3bbc3da7964ed30f79e59158c3de1584ecf0f39ec13b2cb5a21a4e830f79e4d39cc46e788434f2b8834d107c3ce10744ef0f484ed218c84e21848672138865251cade25149eb27289e90d5cae20d543472b883450d4cae20d449532b78951253cade25349432b78941252cade2524e3b39c8e3939ecf1239e4db33bf8db1364cf063644e133c18e1138ccf0638c4e2f3c58e2d393cf1a3934e5b3968e81368ced23684d873c38d852c1ceee2c14a1f3b28a1d3b1cece2874d933b18a1d001cd9200144230f3842182fc2a20d2cae20d260bb29a8aeb2b68ae982dc4fa2cb84f682cc02e7a749f729f89f582bc2aa0dd5da32b89da180eca9e80e5eb70f79eb57a0c3da7a05e170f79e1578fc3e278f5ddb0f79dd9101c3d6101487f214887d327c9d63275dcf0f79dcd096c9da09644030f584010fec3d60fe443f0f6843d110c3da11044f70f784f510ec3da10e44370f6843510cc3da10c4a032738a0127ec9ce27e48972158895141c3de14144fb) (ReplayFast.packedGroup 6 0x867c2a286761af7ca8e49869c182861e1860d561a3669869e664619f1ff8fd17e8c2a27e8a0bd235c886235619b27a9c4f38986e562fd8be1489c4d865c7fa1389c5985be16e866a19670d854e61e619b143853a14d9885865c51e14898a985be16e6de984614a9b4d85be16e61085426d66183143853e14d9c8d85fc51e1499ce585bc5161449851627c50e14e989d859cb22332608f002a08d855c07e83ccb8679860a71ff9ac5800cace800604f32a96057d4c29a7e88de1235c0c282948c723588c62924ba32e88b9e2925f431ee9f41775cb86332552f2daa18154acb7e1679e61527c19a0dc4ebb0a782d938dc29a5124e273ae8e35385ce163895183043a04d446c26685b4faf7c983390a4df8a50442870a480120a14fab1d794093c9e09e2534e8f2e984412f8c89e2f88e8e49b8f2652a95313c9c3aa460a03e5598a72030839a506900e404954256095460b79dd652b4f0300381113a3c89e2f8911a52a8e8d0ccc29a0c58a5e09a8ad661589ea3ab8ebe7898dde0cc83453a3cf264968f4a3d1954249d8a5a80f92662f0a02632a8f023a34f2709a8ad60e68f263ea8fae502829e55094221d7949d3c9ca5e09a8ad60ea83160a68f2633ea0f27d4952e54a80c26158ca23418d4a1ea86357d4c29a0c5826a2b5875e7d48bfd83cc26a2b5a19e8689f537d49f4b7d28dbd54bca8a54b5f4b3289f2683c4f270a68a5e09a8f267d2953a80f956e03082d636e9e2652b954d7d2c29a0c58a5e09a8ad66bda1961f78ca23cac34a7d289e93c9c3aa3c98f2a46195432a3a15554be03e2bc952a25d89a2030952e221a0a52f8d11a2278be255fa17255f8ad249b94aa863954254c9546506a166373554380295452f8c89e52a8be1001ce5a0014e8b01d816d2f8d54237f911a2f8927235c92752f8c89e3a2839285fa19e86c826a2b58d722669022407953a2048d62504829e1d68d6628a8a3e33a8eda3b7a19a1a29df67f189ea0b58ca20308d5655b8c062f8617f09a8ad685f9536561829e527617f35c953a461829e266a17d3a2c89e0ec81b63a2a1a686ba1b354d875e56161af35ca1ab1d29539869c26a2b582da7d48dba36f8ca27899f26869941e54d83168129519869cd7235294221eaa125868d1722ff9185866cede7f18eda7c9826a2b587aa0cd831a866619f45c875e461619b5538bfe54855434468dfe22794aa8639541860cb6635555432b583b206da1963288cbe550927254d826a3a2a181550d54248783163c687be49755432b5826a3a289ea6159f523ab9df67898eda2ba898e3238cde6bd954220c8a9634c9f3a2f9868a10d9e7a119847e6cd61976bd882e35261931958839863c8126bd618b18881e5861e0fa25361831d29f5185fc2da7f3941185ec26e85bc74a0b6555f5288db9504cace2ba511b22794120ea839a44692f647d9352297955e4d6a03e4d280c285ba17752a933d85bc2de36e9e2652b9341557ca5e0e692f60a683aa4469c1225d826e80f934a03082d636e89a27898e9a557934d855ccde6bd8d5e20ba05e34c8d4e32f8cb22e69551504d356227941247da16e855617335c958185bd3524d28ace2639af620493424ce8f064bd616b18881760795543505952a52b9541859de2652b61632e68b6a2d1615f20181760d454135048a96856d356855cd724d661130c79563200834d504c89e4d58ada35c91f64d4935a6bd8cde1f7881234a93424bd8ca20c79df12f8d4122f68be22d155572dd8cc9554cc062d1526305e9262252553f2f98d31549cbe61a2541302e82ce54f534705e83453a2c29e0a691720e4940937fcdfe49b8a6a55f4dff2978a5249c4df73968dfd227ce8a2278a9237d8af945ecc463108b453a3ccd21d38d1537dc89e3a293460e394120c58ae20e8917a2a4a03e2bc955225d89a2555888605e8df65588a6e8528cce33ca1565494df72278e8a0e394120e8917a2a48af2268955605ea03e554888625da1122538eaa37d8e8d855c2a283283463648dee2ab8d36251614b3578d6230e87de852894d854c3160d2614f2258a49852ceaa37d834d556d55a0d16147789834d850c7da353613f23e8c1d84ec8fe24e6137023800584cc12e05b612f7d99e2184addc235161270c58335848c0ea0ab9edd847ca460c0609b21f8b7a24d5e4f02a8441557c8867934e8b5578e8a8265dfb7e28ae93a2d55e2278a9e3a295522639dfa4d1611b7ce8bf1845c1020be611330ea10f3378d5d842c1020c25dfb77ea05d83acbde2d160c3291830954fd53e279609f34d8ee17e1c2aa0c25ebb27a9df63b68ae9556ca16251553f21788e93a2d55e4d180be826889e2a68e8952bc7fe0c7a0bd498caba0d14e8f6bd87de0d3831e54f4e8b2f99de1230c09e132489f23094ae227917a3a289962bd95513a2c8c252b9f9a52b88c275c956283a9262227917a4d1955a3a395520308bc22bf89a2555888622f8e8a3a59df6365a0c13a3d4ae2bd88c127ddfce80848c3557a09a))) (q (q (ReplayFast.packedGroup 6 0xea8d026b78d064df91a24a481561dd826662999fe344c13a83b4d076bd9ade87791721dd8d1234191fe1dd90fa28d8a2a0c68f1a055929e88ea22661e5adf4e595de4a9944a46c831a09981560cb8dce789a1ca3784e3b6958fae0dd883652aa1de1f587aa3588cee33a8a3628a8d666bd9ade4e5960e41895de419831a2b49c965829dce340917a48f960230195961388e3a70c9c2e51286920e286066d35c974199062294827681a8ca27d05adf6958fae0dd883652aa1de1f58d663588d7257687aa28d8a2a4e4831a6b78d027739c9656484e270c869670b5dcf3319e59725d5921389c3270b99e21a48dca6d35adf81396062968f19695d4aa1f59af654ea22a1f594aa5489af654e8fae0dd88368778d6228d8d660e9925a340877645cdcaa730879670c4faf0dd87d652a8fae69595360ea91721889501695d4aa18c861256494aa0ea918923cc8f200da1f53ebc7d66bd94aa35c953a184959538ec4e20c68802060834e70e9c96379854a3eb46ef80982763af8e3a1bb4d037908c167738ac9181ca2a0f5a1ea7988b0e2c588f10ddd4aa3588a2a2be8376695860634087d63598d7241195da7a19591695da560dd874e34086763588a2a2be8a4635994aa6b787025689a722019e4e0df945d23cd23e33188f23515a5735c8375181c3763588a2a2be87d61818d725524ee711b9b35181c3761f594aa3588a2a2be8d0219da2290ddcd021f59af652a8376553867654e43776bd94aa3598d6228a8a461f58d022be98268739a5687e9f060df9e4e05c83760c48ad21ea95a6211860688c94e619591c2055899a0ce8ee607862331d1841269c61fb19d9f075779f0613d95967a1c4e26a286921a686966909aa28559995695d4aa6bd8d023588a2a2be98261f59ac66959e85873d3ae19d93957a1c7aa6b1a1ce6b79e864a993961a58ad23c55e876b786967a161cf6b1a1ce87ea2231ff880656961fb4a993965778e3689161cf1bda1ca5775a571ea8a4628a88460c2830209780667a195de8299a56872c8025655a576b7869269560a712d83f97a1c6764eb8ad20c5a1263739e2681295a56b1e1ca512582759186765834d031f58d66340904730584f9410c31e86787fe87e4d0352aa1de1f58d666bda2324108d021a2953a1d19d0a714a2365474d0352aa1de34090426b49a8614985326929e866095043211a2323408d6228a94aa87787d62918d666bd8656894830a0c080fe03a84b688890466b1828e8969086418a1964105ac700ba1ce05b9ac68299c626d4855661f5ac757795a651888066b1625b28d8a2a88e8d4633189f248f8c1224e504742290668659045888d022407a2228739f0601062536afa25286ae1aa49d6253894a2574a392a686592b9894c74a57795961389a85893d2764d6954e561953a892c29e891ca6a805623f88fa24672d850e6e9624714685266dc624300b828d88fdc6270b853e6d462333588a2a2be94aa87787d688c9abd87dca2a87fa20e48f802a87d623b04e837a05b623717685e67009e4e65a62336a1a2321d38d7256462331d3a22a138a22f35c95d988acd7254d622788487761d3925a1389291884c74e1dd9279340d4aa340a1de6a14d033508d663018d6252aa1de1f58cee2919af6211a22679e9ef23408662884a22282995de53983ea1d19b91889cd662118d423588a2a52aa1de1f58a466bda2260c2830213080fe340a22a88b60a7138943a829959588bcc0633b8cea28a8c2e76fa20e2149fb60a3622b40790861389041889cd66301a1de23c828630ba1fe7989d4b752a2266ea86ca67062271b186c26875d4b7469a0e1b69b91340cd027528d067444d033438d0274648f328a88f27ed8b7a883621f887984a14398a11ccca5a1cc6223553953a8299421887c5221459b71886d01635c901d885cc067ac816e0caa213881837d883c03a00f923d882d87e70b853a6d462070668c4979ecb7e79e620301c828d87fc016006923d87ece423948799793cbb2793433f552815646f432f0cb8aaa0cf61f70a0804221489f987cc08201061ef2528aa22ba61eb01f808627e4d6f1108cee2ec8d6d879c0f6133807608d4aaf37b8d3637a8ae205e88863648aae25161e329d82d923cdfb623c9fbd877c67e3268d6123cc0820a0477b7bf84410dec07201e89f90aee1ce1dea1ce0df837a0ae88f1039c0f6039804154ac07654a61db04b81a527dc9f652c61d72c4867d23aca2e29088e9224ccea7704197224819625b61d32cb8cc9868e1d286886aa1a89a51874d99e6b086ce69261cf0c882b60dd61cb19d9461096c32209661c719f8c963524e4b1ff82a2867831e3929f2a0d55f433519dbf3019dbd389c9ea3899f41870cc363535c4f80982761ef867671360170998ad280561bf0c88ac9805e01680261bb867a1ae52b4e370a78e35555cd6233a8d4a5558d4d7dbc2ba7db5fa309a8a5e0c59fa186dcafa28a8eb5287cade2218a1d777cad60a79ddd86cca7603082dd) (ReplayFast.packedGroup 6 0x4cbcbc64cb57672f0932d3b9cee611e8462124975d3b9cee612184565df4ee73b99765624d8927229bd21439ce1624d89214485366d958936e0851e711588b1a28bc6787585b616988a715854e61f588b1478522631585b6d49b9614a98495efd7be6f3852263b57bf14a851e616555772198921539b61174d55617498861499851174c532174555763d9bd61489c8d54bd52e14a854e6da552f626851e61853ef1209c01497db9a1e39b5145dc4561189b79421c35a421517388b95dd421c13e06748f30f78c1623c84fd3ebc32a2b24f0f2df8401341c95e31248f300d923d1e4ca527ae478b34398d51c5cd0e71a429329482911bdc7be3c643770cf8d623598d4e3018a2a6bd9556773a20e28d83760e088f200d885a2b2832a0e2883d0ddc33e353837652a8c36400867640143770cf8d6233b8a3e28d8a2a3599af65558d4e7738c06883837631289a623d8aca25ba2061d445bf210a16e0e4813a0ca9eb10ddc50a1e28d62359833e353994e0dd85be1c586f66d68d62359833e16f850a353994e0dd87161bd878a1a49c691e2cd660cf8d4e30183de13f80360e04717142878a1e487161539046622471714290466d745bf16f8d66358833e3538a2a3018cee3128d721c58d032688af11c5d07e42083811bbccaa1bb470754b8bed1bfd81e14798151bdc50a1e598e614c852275e994e6f145d31559b5916fdaf652a85be41890660e045bf6bd8676421908a0e0450301d83f90e0c33e3588a2a3599af65558d4e773a0510ddc33e3588a3628a9af688e95550cfdaf61f58d060cf83821818502174837616f86760e791c218395a5181c6765534383140833e34187d66bd86060e0874a49d438318185d2140833e341837620d94aa87787d63588cee33a8a363599af61bd86fe3c3839241183821c5813a1c1801605b438333b8cea2919be60f69e4e0e083261c1987e14e854a6d4994e718470705b801a01d9dbe88f46f728d8d02143851a6e6994e74c460717485020cf8d060dd883652aa1de1f58d6228d8a4628a8d666bd838a0e783a61c186f61c58d02181904661f4d033409c591bdd54e4d6942246195861d1831a0a887fe2b4868a63281d269597be298810e55b45d3140833e341837620d94aa87787d66bd85d2553874a19d927672c838a1ff9421174c5020cf8d060dd87d63599af652a85d20e2904616fa1de6bd874a89545d3140833e341837620d94aa87787d63588a362918a2a6bd85d272c86f63c3c74a4ae87fe48e46f70e78706628860717987fe4c5815645745e74eb815647045d3140833e34183761ea9af652aa1ce1bd9ac60c5a0be3799f2617483a66098ad21a5a125174cd061409af60cf85bf19d874a4ae45030cf8d060dd883652aa1de1f58d622918d666bd85be1409caa730a1ce1c09bf279385d28889ac5174c8366559caa1ea839a0e4838a411838260991720c48ad24ae91c229a826618d81560728f0d16fd54e19d9d0a1ff94220e6838a8934503341837652aa1de1f58d6233a8a3628a8d666bd85d214085be0e4838a4118606179a23a3eb46071e58605179d88214e854a6d5994e49745bf3588d661f583761408a3652aa1de174833e3419af66b185be0e783a617945036309c6e4fb8c1614045bf1ff85bd179ca362918a2a6bd83b21c1a2224fb433f341837620d94aa87787d63588a362918a2a35985e60e2839e0e987061d3833e45d85d219d9ade4fbd8da14e854a4fb5adf6b79046620850e146984e65398dd4fbdbb26539d6145dd1764fb87fa1ff940545dd342503917655282a20c58a662b49a5663688065415a5706f81da77e83450cfe1de6299caa73086766958d720cf5adf695815645388064635a574bf88064d847171468516887994e633470704e816e01880720c145e7341874e1798d0652aa1de1f58d623599af61c185be1c5525f4119c75174ce3a3409c5116fc5d216f860638e9505181c5be1c0925e541850e14685161819bbe3018d4223c9bc20a186b26714607181828665398de68b80761ac9e622e19d75653cc062dfa1fe798525f0f683d6401850e6cf45d317483da0f79bea1c09c51174ccea4119c521c09bea793994e17495063eb860623c9b56301853e71d4faf0a199ea1ac86aa71e9dd66d547171c58fae71b471733398c249793425418a760a785ba1c5470734194aa87787064fb58c3143851a1459bb2758952a6364faf28d8d0235947071798d060dd94aa87787d61ff87fa1c186763eb48f328a9dce23c4faf7148e3a501933a495839a29d829e805951938ec50e14685166e49d1654a98c11c1d04635945e7341837620d94aa87787d61ea8d6635885e61c1904645c470752a8d621ea87d60dd883634185e628d8d6688987063409c391c1c7fa88445e71d3a1de3599caa73087021c19bf27939956179904670c45e717995064d8927e29d82660b699fe36f82867c986060cb85226dd4d070dd88361f587aa3588a363599af652a8fae6958e3a0e9839a)) (q (ReplayFast.packedGroup 6 0x237c8522158b262c58a8a27088de238810a2fb5c073378a193e7c9ba3e742e70b98a496b7dd4a68c869267557bf12d840123ac8ea77f55575ef955543ac7d61948849417c3e6174855254b4ff33288a563c643772b583753f3ccf26fa4fbf214825e09989fa2a18f593e7c85221581062a688e13e3d8a6637851a620438b12e9add0b6c38a35f8b466e882d93daca9e274885670e42db3eb82d93cac7be0c68335374c8120cf4adb374a0210b6c852274885642e8cde6bd88d21f790a22948ace0b68a9e29282960aa8fbe8178ca20dd8f8d0a4c2920d2437709d83163ca42db21488d24289af61f78ada006803e3d6828a09b82da0dd90528259e9e41b8fbe7f2831e667869a77c4377294829e1d28f8e805906d0b6c85223490a23d6826e294885a2158f12414829e1d282da7f18ede3858976263899a4248f322a583762384f1382583b50e2cb466e8885243a8ff20e290b23379af623490d63e78f6a1d98f113e7c85223490d627488562a78a4a0d882b23f3905e3e79bc71f29c053c4d0b23da8f124208a5e09b82da36f9f261df8f9d3c4c29a0a79bc63f3438b2d18ff26e890ea00f838a3da90827a78f1241786761d29c5a717c8522345c5b3da801a00f90d60a2826e6834f132d18ff200f9e9e4209ba243a838a3398f6a214801a00f88d2435828a2978f9e1ef831a7168f1220b8ca21cd8a2e34a5c5b09b87be0c69a12688869a6e6438b420838a3f38f9e0c58a9e21489d221587be23490d609d8ad60cd8dce78994ae4179c3b3399beb0ac8a4940fca9654f4ff32d19ba243a8ff240f885223490b2435801a00f8f9e0a382761f299a540fd03e1ea885223490d66bd8cde42c89d221590826fa8a9e29282b20aa905e3f38f9e701c2762b59f1d6fac7aa435801a00f8f6a0a28f9e09b87de2b58f166678fce19d9bc7205905d6d4ca9e817503f00f9e9d3fcdbc62d19ba243a8ff220a9af53fcc03e7a7883e3fc880e4174ff3420801a00f803600a86763fc9b5240687ba71584e240f4ff31bc802a1928ff210f903e1d184127005be7798864a1015bc72d1884a6e890ea40f8852006803e00d802a23487d64358f9e6d4901a0a39082138861209d99e16e8cd7235d90b23ebc33e2048abf21689d200f80363eb456304d85611e7c9f221f479b1e78abe1e65b9f2f5a0e96e6ca5e3c4517f6e6951205d917d6e6c18205e916d354cb863545b5f3b68e156cec00a00381b139cc4f613e800e6ce43cf0f38e716d4c3de13f8b320104f0f01d8f0d6cecb0e1005b2b04d84f56b7cb7201d84016aec1fe06a5a570c78de1685cb7212f806a100594f2ec8435639d5ae05e9191636c09e10e58cb02798c32e98439298ca62593441f024841d5dfcbb210e44230248421107cb96107577708284c5504c1427764e172949411191c5c238586454fbcbb27a04a1b2a78d311c3c71e19f470b1c38a1a1c2525f02d80aa25b502b30385667ad4d073018bb23414e1738584ed402c0d2401ce5a36750034009a0e1b39b91400c6a21a799c53f8ca920e89fd51caca463578d622ec872a1104fdb3259ed137ecdfa6899bb61aa9d0d3b9c6c21a59b7137ecdfa68586c26e74dfb1a486966734d6f35b86c21a59ba535bdbbe1aa9d151c8c2521c89ed1234ca823309fb501bc8d22db806e21f4cff2d98cfd23cc24604f8041210c0aa35b478f2818a162ba9f8a0d242ff2a180f209f82fd16fd8aa6de855673944cf75a9cc631c9d650f1db2a6ae8c726c84377082822224c433f0cf837635343830e09bba6d184665dd43830e0844e11f97890e0d7c61149c150ddc3c60e08d622c58d6630d88f230d83c60e0801a2c59e6230d833e0f1838200680360dd883e05b821220e43770cf83c60e08d6200f837633a94aa1339ed261644cf0f183822168d6228d8aca0f183826bd902200f80363588a2a1338d7240644cf2be839a0ca43c70dd833e3588a2a0f883d60f783c613385be6168d4e400891e2bc45bf24a8d4d133c3de0f5833e402833e3588cee6bd864a1c18fd90f1c3de0f583da2c683760cf8d6233b8a3e28a9af60f185be19485a221083aa08282162388bea133977e3b98ff635c8fed16fc33e16fa1926bd901e0dd833e3588cee1c1868a2f1977d16fc3de0cf83e20f5803a00580320dd8d6233b8a362918d666168d4e16f821288543c70cf8d6233b9af61e387061e383de0cf83e20f583c62c683763588cee6bd844640a8fde6168fe26e69d260178b620fb8dfa39f88622268be9400daf68864fe340194aa40087fa3fe478f0f7833e0f883d60dd8fda40a8fe26e89d1e74b9c5e147878e401502b0f783d60cf864a402cc361694fe30f783d60f883760cf9af63f7985a4078bc2402a03e35c90153f7c01600c816d3f6c33e0dd977e0f783e20f583da3f693ee6d49b966e69b3a176925e40a4fdb52a8fde3f88fda6bd8ff60f883763439d093f6c7fa3f653ef5df83da0f884564fb577f0f783e20f69c067479d2e717878e1769029) (ReplayFast.packedGroup 6 0x1ae86d66bc59cb2db887d218c8a621859c3007800e045552f670952e68d86d21a79a1d670d9c26729bde1ac9b95672c6a21b59ba9670d9c267286a66755a3754b9a121ab9a3554bc6da1b386aa74845d3174952e156852e6104ebb1d58eb97fec9c28345eab29c9ff96c6c3220dc427b6689ec66af408b0418a9a21b9f0226e808a238827a7aa815a6c6463b18f863a464635709183298d4c652211634f0f583da131634b3128d5d8cdc39e43a633313684ca0278441401e3328cd48f34018861026c30a0c0809a01988f18d1c06a2dc84058bae1160408dca131602727689ce0a34e07325867d034c31e0a887fe0d5404b023804a06e80d10f3cb4e38183cd377e02609d8ebe377832d16fc5be8ba5d5b2838a1622f42cb29c8a160b288bd541d5065475d1b7569baa74886b67465d5b8d19bde1a49d598d1c68e1a79bc18d0c7ba1389c558cfc7461048676700633b6dd9bba1189b3d8cdda46693848e69859c767186b26f045bf8cd85be14d853a63d45bf8cd98b615385bd8cdc552155853e62a62eb8cda2ea611855a16f62eb151a2e98cddb8661885426f563338cc847a11c9ae98ccdab21209aa98cbdefe853632b207876a76763270998f15556ce9a78995598bcc2460a05c972659c95306c19a3064987261a2f240d8ed62aa4e073818e7a21863230128b4a8c7c8aa218631b15c9f898c5c67a19f80222c884418c4c1b68af899659446f70c686f58c3c26a7d45507501950686ea30b52a95018c1c26a3c56303413a2ab0ac8ce603761ef1d088252aac3520d38a0e2aa52633a69e268aa503737ba1ee34d8a062534d6b05e9e263a6a2ce1f78d6a30e926131bd0360b64c1b0e58c6d052cc1a052623b273a2392abc97e2ab585729798558bfca823309fe97e9ca267e962fb35f91d5570c17a05d95c18bdc4ae19a62f3261a2cd8bbc26e1e462eb15298518b9cce234c62e32dc8dc921ee0f221e9e618b7db9e13562c3060a2c1827e09e2514e473918e158b6c9820608c3e87b83518a6c98e8a662d726982318b4c02a00d8856067896d8b3ce9a789817a807c3520d38a1680762cb0a683518b1c7761d392958b0c7f60d4480320095d1053c8fe05362bf263899a47162bb2eb8c498adc93a24f88f627162b32758cc9888c8f688889718abc9262468969244c9122b262ab05e92618a9c80e49e52634988a162535d7b05d9c95558c31e55845ff13885fd391dd7a3b545ff0d385fe3918ded2aacaaa2ba62a333c880e35a555b05e955987bcdee7898d363b5a1ed558c176558600309ba0018a7c7c2587629b26096497fbca3a0ab9fed8a5c8060c5a0bd8a4c082238628f7ef8d4a09787aa75d60c328aa0c18a2c7c2227628709a89e97ddc29a1dd9f758a0c01600e828189fc10a193a21589ec7761dc924989dc5266a3627301f828d89bdf3a89acbea7718d451e7c0821e762671559ab588cc7f288c4b8b2e2887d898c16630d887509fc07e0fe408b2a6827e02260878218af97dade267da625f01f9f61885c9ba885601b0a88806806625b25e8886060a25931fc9a631f625b2008c3e86160d73088f8e14c854a70c4673221a0d517ecde637b8e52391879a17e8672895c40e1ce60838208339826e09a24c6253040864e0c284da13182ae3a3624f2a8833988dde2a07961cb872834d88cc7f6562487b21e8a0121dc8f626989350dec1560ce408b21d9ec20dea1ea0226227190861e43d622328c8ac9886c16624f62170598235884ca922c061478518e5d881c95a29261fb2068d6187dc18285248b339b88b1874ca363575eab2159ea9873cda607961cb78a81e186dccf23575e3326c9e31864c10a2facb662fa618b187863a53250034009bae74186aa688617f2ec8971857cb162c98be9849cba22fa611f026819d842c64a21260eb7ce8705810e04207960a701f9f89814c12e067604f10c843602c9efd052c14a141488f2239cb1805ca2a28b87397f5c4da1318ba67715fcb6bb99b20b39759674c29a4d14d6f35b9a2e67486926865f8b2df9e617d8cb861015d7b7899d797d0c88a72c48c323084d9695c80269548c323081117c7c7de0cf5f0705ea1497bccb0e8745ebb05d834d7a6c00a003819d18bc63a18b86897a1c1360105e836e19dbe712576721589d2292532f4cb8bce5d95e5b2888a3a0c05e1f28aa11d77cd80e5fd853e5ff40df0f883da1ce40db28d89d67a78739000c0da00080dd775c2b284249ab2a289aa2c04c6f26c8b022898a2e25b8ac60dc44cf31b84cd410c676410511b0a79119345ca7634547932b3879176fc50e85f5d7b0a8a15d0b7ca760b75d772b4a1251e7cb821e75d6b2e69ef11cac0b21ca4eef01aa0a5050c14213d43ef2a3a05d0f2c3ca0fb45671598eed759c5663b45d3309b8a6a2b389ea3ab9e2637849fb29e89f974bca927d85d1f0e6a1b5550d54275c5cb32739e99345ccd21d78d15725c0c28625c6f0e182aa0c29f6652d5c5b27488562a78cde2925c3b0408bf1)))) (q (q (q (ReplayFast.packedGroup 6 0x665807a6cb86c66a2407b01e89f21e7828e0a182a677f4d9b04b9ee9361c3e61b0823d000c0d6000808e06da132647440b8e29a5908fda4e1499a89011c50a79fa1562e1a0f27978446011808601a981a83d975a0ff849e8c89a9e66c9b168e09b1e7f29a7e0f481262138b9202480d63668e02361842208f86f21029ad18c8c5326659a926a69a8a69b88aa8c882ce02498333968d9e035581b111850a5fc955a60e98325c383fe1278b5a60d981a60a88aa02482ce23c80d58dee37a60b981e14b98398e3da42699852e6945b2f6a885266cb56af5ab85265ae638b6c585266a462778e2855289d638b6a7851e6c1575b5d685325d157bf01a97bd8e1e386690854e6a3638714a852269463836c788aa6c5637f6a6852a6c0637b8de9a9e14a9b058dec55a14c9a8d8dde376607850e605637714e8516690624f1459a8d869d82e144981d83de0f615285326a060f76a785166ad555b608983a146981d36ac102774462b05e8316055862a0788da636a955a7c9a24d80ae02a209601f1fa831e8694e9f3a78de6807553f2a5a0f537dca96339953d219cb6221983cb37d83c93c5cad609a87ea1ed8f15756df6e2924daf265a16a05d8da636b9e2639b9d5a0d46373337a05e8438cb234c8d4e3019b9d8dbc656040822d8dac88625f894d5b5d6ea5b986fa5b5460b1f3860a20949e709a89e5245c9ce33088d22458d458d9c3aa7ff63630e59ffd8d7ccc22a0a05d8d6cad68a148ef2f988ed8c7c39a2be59ab2a499aa2bc630b789a1518a2c3a275c62130e8a211891c4e26a362337cba05d7aec7f67ae5f232099f2204861a71d9826e7d461077829b9d838ca9634c607f0a99f957fbcc361f648732b189ba21c816224c5f8323d9de6222893207a88e123bca9623b472f0f883da1cb4b4f2d3a31d726ca262908a322e884c22328bf1615dc8a70985de660579f72688aa5e7405b0158059562c86e24b551f0439dfd546ccba1ef86761d2867e741551335f889d50ac7f21fa95dd069c02600c81a5509c4c20be516b475862256e462f18b889e189863245a5407501942a50f87e6509542b1f887ee50a550f3968d9e03340a30ab80a1501c7ea88c4ffb3fe9a453ffc5326d34ffb6a085226084fd7566942e1ff958d1c0c79617687025624ec32929e0a8ae4e870ac82aa20643a70a99fed0b5d51a0b592562a48af23a183a6227933a0e394060e88a923ff8ffa25d8ec235d951e337a05e28680be3578cb23109b9d3b0c316544917e80f950e2218d765478cde85242d7546933a0b5a1065478adf2a389cb26f8af10b5df82227a1065478a8e45b82d60a795023399c1225da1a654380c21d982660b48dc67848fd675642d7841951e704916e841951e7e0a1a654380c229c89762278a8e26895120b589ca3a58d961d99ea9272d51622188b621788d10b5c8862b78a72272826a2b598560b58ca236e8dc63b09e12333a0e281f61a72a38cde54f80bd7e0c2c63a1881e2f8a0c6869a10654782c63a1881e2f8a0c625d933a0e694060c583aa2a389a245b80c229c829a54493462788aae2ef9f81841c2c63a1a01a2078be2831a106869c9b65436107806a30a3a183aa45b933a0e694060a6a1b236e9e267c7a1513a1d31a4958af65438a727ff8afa2bf916e2a3897626880c254795122f0888681f8e867898e9a8419406747a01b35d889d7daca920e89dd57b8d0463575dbf2fc8bee3399ee16f5dbd68609dbe70d5bd76de9bd61469b597d6ca5e0a6831609da3267d486be0dd5d2311f84666d05bdf2e68c060b65bab708844e6f35b971b49b916aec6a674651eb47a869a1b19b9547adbae1ab9d050ffc4ba0ff51e712e8bf1476ca1a2da9b51473ca0e7da8dcd46ecad67d651ab2a7953d456c3666ae51371608eed442df7e82a80660a34f3f1d1a0193cec8868694eff0a38305034c0d23bf94aa47340d3034915a3bf8dd247340d346a91ba3ce8efe473a1ba03491e93ced1aa46e8efe4738f3e3ce910a1d2829e476915a44da24686e91e655091e9476d1aa44291ba44d829e1d28efe473a24674791e53bfdbaa3bf881e35d91ea75c91da0eb4fd33f4955e4464eff3bf8d7647a51df02d84393bfcefe465c8166bd4eff46a8cde2a39af6357a03270487de30e910a465897646e875644d87b618788263988e6a38b8efa3708ca20998efd476c0d244d8a9e3cf8f3a3379bde46a8d5e817a09646e9a3632c8cbe45691960c683ba45e9c124778976060a14a221a03e4765bdf03491ce1d091361f29af61f7919618788263979e2676d915a80c9bab35f91e5034c0d252a91a9034e18e4569c066d48b6a46e8f3e3ce8cde3578cb274b8c3a45e919647991de260818240d80d168de0aa7df82b22a78cde817a10e80e8cb232f9eca2e68b461ce84b27bd40ef0ab80ee77f5a1f1ee9041675c74237ca0bd05acb66349415f057816a0104ecf1eda289362cd8a3b34a0324a8a011b5c6d66699b0e1b29ad91b5c6d666886be66d46d7) (ReplayFast.packedGroup 6 0x496475b52a833e1f7875a0c58d722b38a520a889fe82fa2da2638de677d8e0e3d28f4649d926a4998da28434e0f8c1a2861eaa0111d6c3162b3950249582a27e8a3060a4875a1ea899a1a2884a195916d380c986227a1764ce8986218889e0cf87de0158ace29482a285693423de8f7647da10e3c1a2da263934e4d28da33118c422a5a2312e4cca21bd498735f8055181c81e5538ece54e86061d08da1256c75e7774863015895a218a1720158cc626194aa374833e5418e061f7a15a2b48d7254e942255387be8c986060c5927652b8de67c983362e4839e20b8832461862272b4b930978a866af82fa1b09ec27989a4927fcad20c59dfa81249875448055218c95a26188621f68d49218cd4a1ea805652a8dd20cf95061f788628568ad235c94220c5a32681292763798a867c9a28d261c95a85c8055256c056337895a7c3a05e2a59566819926e35f898e227a18e506951655193522b48f05256e10e30e9af61f78cde32f8cb233090124038d7e45e889e545957252aa18e2609532381941a55182a20c781823ce898655980d22a589ba34c8b9254940572569586337805627f957d015c0568259536374889e55287ae1d08676368935537fdd1631a9d11368c2761f69d067b19a21367c7560a78bd31df9faa52c495b0158dd280640572569586015895a56194aa806495b4d5901a405895a32fa10e32c917a55d8cc255f82d630e9af61f78cde552941e0c787be2b5a32649c8a1a6f78d4e1f694aa54d8bd20a88be655a897a3ce495b6bd87de337941e7c3a06655f8dfe49c895a22794aa54d93561d29fa1366c0c2221817e25f81e681d894d363e02a7aa4d87705847a6fc4d0b74897852f4c68a54d954a0b58e062d3c6f2104874619d8b4e7004b9319d87467434b8b26e89352d6c07279d4b576fd995a1779c352d3d94e843495b552941e807957d248cbae7cb487b0c58a5e8c3486388a953910dc4366538cee357484f7ca94ad0f4c37e2918eb50b3de7a79f8d5508fe146209423b05e926287341872b5a305033c3167d44097030a0427aa409322089762058d5e5539422256831e87d9579023d1ba3739f265288e4e398870a1e685ba209407b28294a5018c682351405754d941e86e9549014e1ae76b4007177809678b81863688e0d000c052000853201898160019a5a2488c76697404714287d9001c04631a800214c851a014850a0189a46605823e698800666482ce01e9a3e12b9ece6468056697821a198405702380562d688a621881ca543407b66482ce14c98161469a460158b5a024846601e9a5e2299832218407b66496aa142821a1a59a4a035807a0049e3d001c052018800214c98161469a46011850a01c8d9a646808e00180562d6887a0b1828e2778a8608e8e5a367a23a06d821a03388a6697423b0158ec9001c0562d6884e0f4802e08e816e07c821a6469a5e04a808e001886121ec072015884e0f482860a089de00b823a21a816e39681f2646812a84d406331a800214c850a01898366ba807683c9b2621e8dca2c49ea21a69acd21ec50a01da0f26c99aea1b299ad018c00214c8c2214280620ff9559018c50a386404731a80460008532146850a018887a5d2970e0e2975521ec50a68591366ac406301497420148c6a698850a000851a6918532605887a2368062083885e361487b130900912dc28e0a084232a19fb50f3de1e28640d71b29a69011cb5a000851a14b8052308a38e6ab804611184b612e849e6b697526c09a7601588aa0248b922d38e7639f8e5a3808ef636784222f4875e035404f22a80560f340473088052013a38d000da8a0149a42308850a00080466a883fa01f86ca665404f14285028de40030149a42308804636384462d59a922d6800222680526908c22142887a01183fe44d849e6a89a9a5d19a6e3428b92013487b0149a42308850a83d9a82556887a7974b570149a422d2c50a82840030149a4214280028289a91000cc220149a423bb80022d5844612e9a9a2d2849e69b8b925d188aa6a280466a88d0a013cbd23bc8e7a0134b570149a42142827e0149a421429e7e6a899961b29a89000c0526908c22142a0f655680760fe850a0149a426a08002372887b2dc8c726a6404f0158b4d000c50a0149a42308a0f655680763bb974666580026a4887a2e24003013844614280526908c2283d955a01d8b563968d9e6a282ce00088aa6a68e1b2dc9e5d2d5c04e14280526908c2283d955a01da0f26a88b567a988aa3869a993bbc052690850a6859a9a3bb8c726a056af01a83f93bbc052690850a3bb500b0838062670816d361c16e23f8c2224b405314f85266a0855660780525d1820e0188c225ab840b142807b04e816d014c526155981e14f9a822d78c220f9850a02e805201e840a08f847e361999601c975a6a588a6402816e23f892d5d6c072086816e00b828e0a08a860c29fb60ac8fda1a49a85402c1b607c821a6479a96023900a218407b149855660780ba3088d86)) (q (ReplayFast.packedGroup 6 0x3e98f6e2afa09641987560a78bd23f190d9046c9d22158a863f340cb0328f320a28fea40690ba04690920318b162c98bf62f3801a00a811618f866a5ed411b40690ba80f9ba1032c28a3fa901a42e801a2c98b1600a864642c8fe23d6878623790922fd811a2f380c9191d01a42e8ae66e8428b47d8a1e3cc8446406828a2cc80362c99052226897a85790321418c4a30f9ca676584e213a84e6227864e73f864666382026c852570c7a259414d01a42e8a1e4148f3147dca1e3cc901a42e8bc2414d0922379ba1287d01a42e828a006802a06d898a47d921e3d68a762afa0964148cd20a7a03e857909204480c22f0968e287521f80c8abd47dd01a6e890b9461ced645fce9a8da505f0c799d13d7cf5e752869a1ab99c5174c05641785d145bc82e0cf513774691366e591e944ddd1a1af91e9368cda20c150d777ea151433c6c26af50cb6e49caa1439c51431ccde2cc8b268d250bf0e59d71426c3422af4dab0e18da941cccde207a1f9415c2aa716501b2ce8b422c58b322c98abe0b68f37337901a3cd50232149021407d01e6e6502323490d5032c0ca5f1501f32883ed406daf60d89d71403c852006803e3f1c28227e4f9f0c59fae815428b0a2909a2cc8b3a2d08b262c58d760b690ce2a39d723379af65d983622af4f930e38af90a5dd1e2af428b41c82960a290ce86e8dd23f14f5f7529ade1a586aa6f04f372a397650a2c28a0a5d4aa415429312fa3450a2c28a432829274b8f5d0a4dc5e431828a4328f922a38a5e4468dba8c79e264038fc50a2c03e2ce86f27b49c5e431801a41c86760a48f5e0a2826e1d29a0d0a4d07271790c68639c5a3f182960c787fe0a4898e26690be3e78f35405e2768e350132ce8b422c58b322c982d9403d4aa41c94ae41540fb05880fa08d500b3039eb50dec7c20de4adb2b48ad93eac58279f4ef30a68ef13dec07e1004f771ef830e09da02d3d2e37e60d4f3f2688afd3ced8a6613850e6204ef752889e13bbc0620a14e9f87584053a3d76e1179b4139ec4c63a384d936ac2aa36a4d933308d492f8cca23514ab31139cc9278c29e19d9f8d02fc0c229b829a2788d0e02f4aaf2ab8d922ac9345230ca727f840bf05e897e221829a7f99ea9024ca2a35740570158092227a36602f42d771c8e9e73240bf3cf8056024889e74b8ef62b982d60cf94aa7478eee02f88c22f88afa28a8d5e4119c723a79cca20a8d4e30189a206a8c4a2ec8e793a7c5ba1709c167939979230c0be3bb8f3e024889e0cf94aa0159f9a29e882e3529d523818f46744869e6ee40bf01580922279d2e2308be20158af63bb80922279d2e3bd9d1e02f8e9e26881aa45f9921230cf3e01580922279d2e0cf80be7e68a7a20b88323528f460158a7a3ce988a83388c13d1e1ea83c4f3b80f80553bbcf3e024889e02f80563ce8d0e3bb4f3f0158092227833e02f9f3a3cf882e352a03e7714f3f7ce8af689a4f3b74b94aa86a4eef01580922279d2e3bd89a202f8056024889e7479d2e52a8eee06a917e64a8092227833e52a882e3529982381868e65b4ef7015a0c62f88afd3bcca7203089e13bbd4223ea921d3a7d4222f0941539edc1665e85de71c409302f809121ec9be83146072a48d01024c05635d935a0249422825887a29e8606560487b35d8056024942280c9276825953a1d5935a2078ae62be8396461864221e958227382d619987ee73083660d799562b2817e23d957921ec05680c9276825953a1d5829e52c8dbe7c9877e553423f21e8822061409335d935a01587ca0248a2a29e8a92358958249d87de061409335d935a0158ae60b580923409579024c0562bc89761f2831635d87f618781826758e9e08f953a7c987667be8cf202491ba49d95822738fcd02fc0562a38e7a02f83ee3378d328439f3a3de8f767cb8c0685040bf0158a8e02f8d0201540bf0158a8e3378d3239e80be2f5a10e1f68d4e3b2cc063124ea77a3a32d39fc7567774e7b015881e75c9d2e0188be139dc31675d9f160d24e5b276a1bd390ca521bd4e1b23e8939383c73a12c98c9380db3e1aa9c01368c2b22dbdeca1ce4a133259721261da7a1209a3d218ce2e390406327388d2330a06e3499f0e2148b6e020a2823388cda8bc80622d1475b1d2a2490d5dabe3a99ad909ec066840418f32a874e7134057261889e52a80562188a5235c827a063953a5489b522e4933d063c0562188986227827a1d68d720cf87de0a8818e3688cde8439b524768c3a4ce93423de8f7632c831e45e934e26081823ce8356861934a37a8a1246a9fd23cf8689368c05621889862278d7209e875a856818f0a8833e1f78a520c5829225d8982263899a368901e408957a55b9186779888a0418a9a06388e20e7810652e80ee0be82a687c4da30cf87de6d48ca20dd475b35c8dd229494225039b522e492f509ec9862278dd252a88622778be21d6940a503921e19d826e1d282791d6c98621889de2f88056227833e1f794aa2b38e021d69f5a) (ReplayFast.packedGroup 4 0x2d0dbba11b9b3d2acc53e1529815123cafa271448b6ef854a613445b1168ab238f848e12297892acc45a5e09bf21249c15116c45a2ac845e11897c52acc45a5e9846e732445b116846a11997b511cc4722aca33a116846a6e044732d08d8611c84826fe4b436cf9b361239b452acc44a1158ab12ced806604869a60043c70f18b3a3158c5e6c74b3b6ad8c4e6ac45cf173853e155986e62e85f65fa45cf1739bfe74085f665945cf14e9876173990d2cccb322d08b3a0154b436cd9b8a17d99312cec54a60f85ce6194b336e19b4a17299412c5c6aa4334a1f1aa86da1b09caa3819cd1237d99a7b19aa51c0db126b49a9e1c09a7d235c28e01082ae788407b1ef86761ff831e0a8874a8c980ce2a980790d3c1821fd834d1f3c97e23547872bf8af22a483ad1e0cd4e191cc36015429705581e100fd09a0a5803e19187861f390823e18f52747906e1e0885a274900e825907a2b2904a2b5826a0c48bfe7d29ddd1f3c6461e1803e80c90811e1c6460a5803e35e8dd241b464700f8fb50a5d0c60a5462b1f3862918fc17e7254297422803f2cc8b3a2d08b262c582da0a5803d0a2dc8671085366d840cb0e182aa52e403f404901a032921e35d8852006803e))) (q (q (ReplayFast.packedGroup 3 0x3e9c03e40489a22bf803e40489a2214885a24c885632289d200a81ee4218ac90a5c6320a54f875018fd5219cad67d640fb26e80f91f3ca721f343d320483d1017c05e2194f6f0e7a36d279ca5e2794f5b33c9ee13ccccde47640db27680d921acb6221a405b02e80593c3ca5e8d645872168f310e2c5860e2472f1678f0d183c61a183889d10bc72e10b4f53775a251036ca3a0364f338b4803d38fc76a89e486b0178869361c44202c9e8d317cce22e98a19315cad243542ff0aa82fe0ae4c4f0a88e7516dc5be16d80552ffc09e5df4bf70959e3d1a1c6867824bcf0fa976a) (ReplayFast.packedGroup 2 0x746501b1e183b9403c02200b819d3fedaba44d4c030d981fe20c83ae0ee8a923409159181e1b620644ef18183ad107cc02178841e79c84ed2ffc4aa2ff4feb190861e4664f3b3ce8fea6dd85166d54feb14e852270c4fd78dd8ff93f1cfc673f8c6a7404fc73148c5a73e4fb745ea10d)) (ReplayFast.packedGroup 1 0x40cd03214e854a1459b6940cc19e618850e626419f146853e610403700a8036067496b28f8d5a25a4ffb3fe91ea))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,941559976954068737546),(13,26213949583),(15,105667),(17,50428461),(18,9293627406424585),(19,7224818159113),(20,10106032427396630),(21,88108),(22,13491065852421),(23,2960444330364965),(24,65383064),(27,31328406153),(30,2079661692826132),(34,14664268853905),(35,105382357036996308911618013722),(36,122073),(37,739186787666307326478),(38,1995748864155709680783),(40,8670227166728839),(47,2182562408059122193),(50,27019522705),(51,1587452352362983956),(52,28491950096),(53,8596278273656853),(54,55406246),(55,33065617046),(57,3500750621911618697),(59,27019784839),(62,13836279161477),(70,28639587993),(71,13766483845257),(72,19662509981209),(78,55122571),(80,45176463),(82,104107),(83,11703017871499),(87,6837678436326022),(90,33484298981),(97,2994940296313369),(99,8326480686621),(101,14321487258247),(103,3068227619003849228),(105,27691655311),(106,27690344591),(107,17074569464008),(142,1984404021099373064),(143,2995146723179033),(150,23932512403),(158,13764335575177),(159,23129574037),(161,55652501),(162,1921854294739407362602),(164,61164169),(165,9575652813709838),(174,3501489495608205956),(178,5912387393178317335),(179,25278107813),(180,19248976242696),(181,2208571672935683616815),(182,8530729333014690),(183,19257708261896),(184,31854777994),(185,4439156315409164937),(190,21515020424),(191,1968079733345675457169),(195,11056284949048861),(203,19524392069132),(204,4087232486191633),(207,99006),(209,19657937923086),(210,19662099985430),(211,10068167992557082),(212,19662099983374),(213,12943195455544),(219,6730611074864262),(221,2092772301328890390),(222,5119330199421596689),(224,8174203805159465),(226,31319214733),(233,6836921315433092),(241,16386971754656),(242,22343102517285),(243,17142330241684),(244,25946046094),(251,65399009),(254,23129574020),(255,31319218341),(256,15691170269828),(257,30645766788),(258,14450454497325),(263,2001149307240846345),(264,32805062809),(267,1144975072032787807147140),(268,24471752326),(269,47796391),(270,30914203270),(271,15829951401606),(272,30917873286),(278,15966584508457),(284,15966584522793),(290,4257177913516120612),(291,7614214443188368),(301,16793898132612),(307,16248989638712),(315,7930734463761552),(317,45176458),(318,61429931),(319,31452124810),(320,23129574029),(321,61429386),(344,31453435533),(345,31856088743),(351,62215821),(353,27968486544),(365,16243075664012),(367,8316454739974189),(371,1126103115108193692047909),(372,8316454204688524),(377,8735636004035085),(382,355884448355845714954111702030),(383,520033226723543752651790),(385,31994248862),(386,5766898775356103197),(387,13217237851665),(394,1443935918967503377),(395,13217269096497),(397,849633063622406318088),(398,13213479754793),(399,9575587857052177),(401,121388),(412,11757088458169870),(414,47802002),(415,63532211),(416,31871313050),(417,32139748531),(418,23129511976),(437,32798490772),(443,4263158246033437),(445,7983292773917),(447,3068228997557279244),(448,2180144952225176305772),(449,17073763350696),(450,10911423485731878),(451,32530851495),(453,6626360531646506),(456,32530851479),(458,85655),(459,31853726349),(460,8326480935450),(468,21247108239),(470,6673722522137),(478,7614279932783750),(479,9998211568384537),(480,96300),(481,15489849965712),(482,6624298947344396),(483,1750639124755791386),(484,7984500744212),(486,11052161512006698),(487,32935873173),(499,2784586084132881),(512,3465172476057116191),(528,25549164175),(531,57594899999),(536,159541),(537,5849485163033),(538,43508599333),(540,27018470021),(541,31729721996),(542,59091601),(543,15696547383940),(547,16933632420999),(548,17005580747938),(549,15833181032070),(551,25814925356),(556,7587727005259697220),(560,9856644067895313),(561,8671395412546198),(564,65383108),(565,917636171643910927750276),(567,6415671836041236),(569,15970888681608),(570,8176613288129160),(571,8775229331034760),(572,18224102017540),(580,28240589965),(581,65383066),(584,4494221855436932258),(592,11759150178276422),(593,11757088458443790),(594,11759150178276366),(595,11759150178274318),(596,11759150042745870),(598,4265291904989721),(602,17001682408639),(609,4185192351450550822),(612,24202299085329),(618,30253355680),(626,59093137),(632,10915272582786585),(633,11969020128410137),(634,11970670340647444),(637,1750392832129249814),(638,30254925972),(639,1750498385116020253),(640,16799417837709),(644,32931145365),(646,33484820633),(647,12530579687957),(664,3826102565609973824),(682,6351137682297994766),(683,1018473647945519507741355025),(684,5781250957926957),(687,99998),(694,6676542143001),(695,65389201),(698,24202299093072),(701,59085472),(705,276136600307031751799606276),(709,23932717589),(716,576564795044327648358587940),(718,8597238757468172),(720,4185192337487710217),(722,51726893),(723,4491859599898205737),(725,1737170469836129591343),(726,28493290119),(731,8672216411090069),(738,16244961256076),(740,16848105272861),(744,16042699105430),(755,4185192348229065257),(756,1533514919464677910),(760,120949),(762,17074301029576),(765,64317083),(766,33347178664),(767,32124522121),(768,25682068111),(770,32130567823),(774,30253334161),(787,1749582217047980564),(789,1750498386051349014),(791,33480855193),(795,2236279510273816045614),(799,27835048590),(802,30253354126),(807,33081648818),(831,17144229513944),(832,59093199),(833,16455819415183),(834,1736990112672211292710),(836,14454214697101),(837,13237654558633497),(841,65399016),(845,217935),(852,31735511205),(858,14548061422108177),(859,16241730332780),(865,8671190059674791),(866,1913118077396995599),(867,345333391439504313953297),(868,65383100),(869,221977),(870,1984368424414622225),(871,2995146326817305),(872,2273370661123453693064),(874,17133874262673),(875,1876070171072537096),(876,217873),(877,221969),(880,3398695166943524593712),(882,30646815381),(884,98975),(887,8326480935436),(888,19662099985433),(892,10102389892739120),(893,33472999081),(894,14317584984144),(895,16248981712946),(896,6274247691357205),(897,64318643),(898,51728549),(899,8671391780514953),(900,215849),(901,47270111824),(902,31737088140),(903,14868009003144),(904,221999),(905,548644650502071925889556),(907,213813),(908,215861),(909,8738252460667415),(910,6266673246263851),(911,13216728019513),(912,7984500733469),(913,1750392831999753745),(914,8322989964814),(915,211771),(916,213819),(918,53034643),(923,215881),(924,23130362021),(925,1749582213826227220),(926,6415673073930374),(927,4087237056412185),(928,16448427742887),(929,25819951767),(930,11841933744778),(931,1736990112672209195556),(932,124989),(934,211791),(935,12531013864068),(937,4439156316495236758),(940,4087237058248217),(941,64586399),(942,9857680237408788),(944,4439965969908577430),(945,16454880173210),(946,32140283086),(947,13217241003549),(948,62216363),(953,6274934886391829),(954,7155734524663464994),(955,65351829),(956,1876317633397928465),(957,14539262907936281),(958,217969),(959,3898579699181883524),(960,7047339142091398),(961,1750639123141246489),(963,23380213643801),(964,15418980647576),(965,2995146320525849),(966,4087445900507674),(969,12427653247962126),(970,19528694905364),(972,65391257),(973,33479296671),(974,6204153847115821),(975,59088544),(977,16865318754469),(978,4185966819975155757),(980,3897208610064773777),(982,48060587),(983,32795871380),(986,33471426201),(987,6802217978109068),(989,5666519343143087645),(990,15691170269845),(993,13218608610862),(995,4257602198841612812),(996,30255693465),(999,850137609374258180628),(1001,195),(1002,16861685436581),(1003,100033),(1005,8777569419494562),(1007,7507697339480597),(1009,16386971754544),(1011,14871644696217),(1012,1117615469021170512406),(1013,6204153852401709),(1014,32931145362),(1015,23128252557),(1016,59060881),(1018,15412515340849),(1020,8626022130924058),(1022,32798500004),(1023,1626381703966952278029),(1024,12943195449400),(1025,15966583996457),(1026,31854777999),(1027,21245010063),(1028,114883),(1029,8316453934678061),(1030,14319463251088),(1031,4493507561797202969),(1032,17141265645652),(1034,31856088719),(1036,8315216172442157),(1037,10105486972067342),(1039,33484804777),(1040,4261440124638239),(1041,62740651),(1045,33471413913),(1047,10068167183053329),(1052,33468005441),(1071,33479278225),(1074,3212767088512885805),(1082,25949454481),(1090,8775501783052946),(1094,19253279078937),(1112,16245632632977),(1114,8738937776406577),(1115,50690721),(1116,17072542741558),(1117,3392910653373043239),(1118,8531072656442530),(1119,14538715437474318),(1120,13837221052569),(1121,12427653112144398),(1125,65367711),(1130,17144220045977),(1134,19527755643418),(1139,19597013317151),(1143,30922330279),(1145,8213794830508709),(1167,17005177570466),(1173,2784589848002070),(1175,14321487269511),(1222,59064473),(1227,13766475698716),(1275,32122162831),(1281,24469078591),(1284,62740111),(1289,8210144768897684),(1290,8738247345995295),(1319,7294181519731857),(1320,211767),(1322,98999),(1323,38401764895),(1324,9857472864203286),(1325,3500503712831706249),(1326,13834129845393),(1346,11757088458445326),(1350,2263569843088770480665),(1351,13835339641494),(1354,62212749),(1355,16792832002196),(1359,17142341011592),(1360,17141399650978),(1364,4367909821669803170),(1365,3753621256284446765),(1366,4257602201547987468),(1367,159513),(1368,19661701529105),(1378,16246439515337),(1392,8739896604500495),(1451,23129574025),(1461,7436158243466800),(1480,32528492181),(1497,33074284182),(1500,32935062162),(1501,3176491726038966925),(1503,32122162822),(1511,1921998196476869644842),(1519,15691842407049),(1545,8741141899952179),(1557,2143215012239865051183),(1558,3392981442373903405),(1572,4185967233640484909),(1575,4401504215877573157),(1583,2253679302109797833253),(1584,31316856454),(1590,30914203273),(1593,3717731396601003535),(1619,32125833383),(1629,32125832838),(1642,33479305881),(1650,16040144767620),(1653,1173121464749014554),(1669,31317904009),(1671,4261370865669151),(1677,8774264832999577),(1685,19661701529113),(1713,8738252460680734),(1725,127678),(1734,11016496293518),(1738,45176461),(1742,27690344069),(1748,65398937),(1751,55860046416),(1766,4087236378506265),(1767,4494115958587740834),(1770,1921853942472090087977),(1777,5849894108701),(1781,4258024827678390317),(1783,4367909822072471714),(1785,15693991201412),(1786,8670227178548889),(1793,65392793),(1796,65389264),(1806,4205462953214157449),(1814,33471410838),(1819,3897947000169374865),(1830,16042291978889),(1836,16933632445590),(1863,59081375),(1864,3392558803611570697),(1867,59081369),(1868,2093088960677688345),(1878,1163698193149439382459524),(1881,62218923),(1882,17074570515112),(1884,65389216),(1886,4902736167184380433),(1895,8738942885097529),(1896,19662508932634),(1897,2182526808017347086),(1898,5588619562387009046),(1899,10915272985439766),(1900,8530935482505890),(1901,19662508932637),(1902,15416273437245),(1903,2153197032738893156502),(1904,16661983364258),(1905,17075374771400),(1906,1792762621681473227908),(1907,60141781),(1908,17132664728712),(1910,62740106),(1911,4087235848452633),(1912,65392856),(1913,54366862),(1914,59088585),(1915,31182898824),(1916,2179892115261703333900),(1917,213845),(1919,13834129845384),(1920,13833189533832),(1921,31596322458),(1922,32139748506),(1923,16935246204054),(1924,217929),(1925,62215823),(1926,28230628491),(1928,1968078748044876128906),(1929,211743),(1930,147217),(1932,15490524987537),(1933,24474638501),(1934,32930355365),(1935,64317074),(1936,53303467),(1937,26486067365),(1938,8177095005516424),(1939,32125832847),(1940,14454213384841),(1941,28506688165),(1942,28361962132),(1945,32928516749),(1946,30646815371),(1947,32928516747),(1950,31854776485),(1952,2180108711771348426797),(1953,3500820990654745732),(1954,16455287541928),(1956,8670227165945479),(1957,16867604926632),(1958,21244223109),(1959,63530642),(1960,63530645),(1962,9856648229432337),(1963,24064895629),(1964,31864730765),(1966,10067203499766801),(1967,15831162245287),(1969,47802005),(1970,64317077),(1971,31319215759),(1972,32528492178),(1973,17074301002407),(1974,17143962644659),(1975,17131724417160),(1977,28238763659),(1979,17075374771368),(1980,33350342356),(1981,31585291913),(1982,97463),(1983,15903245291158),(1984,55939732),(1985,4434362221341717521),(1986,10032021148561456),(1987,33484826837),(1988,31596295307),(1989,147229),(1990,10104245042033684),(1991,98879),(1992,600638190227451559449),(1993,213789),(1994,219935),(1995,8777776389260450),(1996,4902736579635454472),(1997,14868010840724),(1998,119527),(1999,16317849112744),(2000,16933634019990),(2001,4439754863674731657),(2003,174873),(2005,215893),(2007,65398935),(2008,32927468164),(2009,11016496292491),(2010,15486488490641),(2011,6836922120737924),(2012,127551),(2013,8326473333273),(2014,16455825723560),(2015,17135753573012),(2016,7614145858209937),(2017,14864923570824),(2018,31854774916),(2020,5912986078204957192),(2021,17132664728724),(2022,59091616),(2023,8777913827689634),(2025,65392839),(2028,9998692604721684),(2029,32805857988),(2030,27834524300),(2031,32805857940),(2032,2198555448270330287631),(2033,215833),(2035,181017),(2036,215863),(2037,4476204769075349640),(2038,16792828330044),(2039,760368872615381032007398938),(2042,33484288183),(2043,62226621),(2044,27835842193),(2045,16452047937679),(2046,59085457),(2047,59064465),(2048,4088064374750745),(2049,55156378),(2050,19528694905369),(2051,19657938711054),(2053,29173310630),(2056,24202295917081),(2057,55388804),(2059,19532855917076),(2060,59063961),(2061,8670227180917398),(2062,33481125529),(2063,115401),(2065,7367300252774537),(2067,14871640494247),(2068,10877042236038),(2069,9857679023157780),(2070,4367839247170372770),(2071,65399000),(2072,8777844702422166),(2073,33484826777),(2074,2092772301059929108),(2075,65383060),(2076,31730015884),(2078,7659993914521963534),(2079,17132664727699),(2080,11300513693053964),(2081,59079840),(2082,4087235841634838),(2083,28494080647),(2084,3500503231660102790),(2085,93855),(2086,7473407698475140),(2087,12425591528131598),(2088,51730597),(2089,31854774933),(2090,17135753573000),(2091,13078217176217),(2092,63530635),(2093,47012011),(2094,24202299088921),(2095,19662106279450),(2096,33193800328),(2097,59091664),(2098,7568867561991580686),(2100,59089097),(2101,6204150617763885),(2102,31998451398),(2103,14538715573292046),(2104,33484820681),(2105,20440225412),(2106,33347172520),(2107,11839786261130),(2108,32928516740),(2109,8315629299849741),(2110,171807),(2111,20440223364),(2113,1178105623921120149587098),(2114,13288137380512),(2115,127726),(2116,19661701529102),(2117,11635106588817),(2118,31332602024),(2119,10877042234505),(2120,17133872687239),(2121,4475784486135107734),(2122,16800093406370),(2123,1968078748045682224273),(2124,11839114910340),(2126,31726835851),(2127,32005805738),(2130,4434362221341717518),(2131,2273100447006618365062),(2132,19662099986966),(2133,32928516757),(2136,4422058708291650722),(2137,17075374246100),(2138,9575653082669576),(2139,6626779440683053),(2142,9857682921763350),(2143,8141842048175758),(2144,8316453904472613),(2146,15415736566321),(2147,65372831),(2148,4475925569089118857),(2149,1755653235342194531885),(2150,1071571583011993445396),(2151,21319293627935),(2152,12943195455636),(2153,3392699276957342220),(2156,9859949053882897),(2157,122039),(2158,16255839775),(2160,96429),(2161,49376435),(2162,738988346639628114956),(2164,122067),(2166,14175577119366),(2167,49900723),(2168,9859946764315668),(2169,2143575511525681603205),(2170,29046950533),(2171,11263474171670064),(2173,4434362221345914394),(2174,33067986078),(2175,33213237381),(2176,28493292685),(2177,4439965969909390998),(2178,1644936749329871821354),(2179,33213237395),(2180,30253593233),(2181,7084176679445128),(2182,16245765266065),(2183,3212766672973224491),(2184,31998162062),(2185,10464704881176),(2187,15417622164534),(2189,10103418794548232),(2190,14872040513677),(2191,4257672983957496877),(2192,28493289092),(2193,3392699266222546477),(2195,3392699266219923981),(2197,16929599859751),(2199,32927468181),(2200,54352529),(2201,4257601499295926797),(2203,65131208),(2204,28497488530),(2207,13835878875281),(2208,42807445),(2210,33479275153),(2212,3898442266671648901),(2213,19661164658205),(2214,7261750340919872),(2215,4041987271240735261),(2216,62489271),(2217,6803729648475160),(2218,33468270233),(2219,16387099430029),(2220,17075373451475),(2221,8318931870752908),(2222,32139484359),(2223,7050087910122048),(2224,10068167992557078),(2225,6767926818668601),(2226,19662099984910),(2227,14536653850295825),(2229,7295279149160584),(2231,1178105532474597272274056),(2232,31317904021),(2233,33481150168),(2234,2106105421888470725265),(2235,7984500744217),(2236,20843670148),(2237,16037454368400),(2238,8738937776423440),(2239,65383095),(2240,8774124707282998),(2242,28389473532438),(2244,7895069034315793),(2245,47802023),(2246,31854512772),(2249,3241230900935193),(2250,17066897736249),(2252,8178604278108836),(2253,25949450897),(2255,6274233598238249),(2256,3392981428257447469),(2258,33079020750),(2259,23666706056),(2260,13288405811345),(2261,21247109770),(2263,127701),(2264,59063953),(2265,59081361),(2266,11759150042456590),(2268,8775778144703138),(2270,8316453933619245),(2273,6626366317419021)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26476,get4 s26476 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26476 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf589b25c803d201d87a52a8805624c29a1fda151622c15a8244807201987b35f9619201cdd2201587735c96695ffcd7e4b148074ac8a6a57593a651697fe1d2959e20180cd610c59619840bf25f80bd5e0c4e21e650cf1f299d53fdc99605d9d7a78aa00d21ac4565e043cb0f288691a2c3de0f583da433989211c84ca6038d0e3fd45a385b85a21a2534b1d990014cfd34a4cf920560cdc6a1779971380ce02677525338f87661d892510a2c28a610851e60c58436109bcd612d84a6dc854a6e9586f0e7a115548e21e882469b3ce95221a4869a5d1586b7e2a0f235545d772485d6654586771198b214a9ce1618dcda62b852a70f5847145854272258430a285126df5833721850e7374537607983214785366a058336918512690581f6949a8e1439aad151c0566f5981e60c85121519b6960cdb8614b9b4d607dbd686085527a050534148055606c22213558133b48d4d603d80e6eb9c6a1439cbd603d80e70c85366d5580f14785126dd508732e8d49414d05260398121459085604d80e7238542626580f151854a1469885551cd425e945cb1729bed01ec26601e4b1f005803a0a342f300381465c342e70bca0260b945cf52a814213e8ed24119b2a13d8ffe2c7801e11085cd2d6d4aa45b87d68458102551a0c21ca8d5e3619e4e65d8a862d68f6d601c022002828d2ccd4aa0508ed24119b2a3ff8f6e10d85cf1738b31600d7a604d8ab15ffc27609992b15feca863d1556b5b7a35509fc3fa09f95695f1df9e34a57a700097c65e99ab55f1c0026a757a71439a655e2c7d63b4916e1f58ffe40cdb2a2acd0322ac9a6614e983940cda468999821149d032149437305183715d6c06a685a0f23494f478288f455d5c51667e9a0a1a699fd5d2c54a70b53fb4fe99ea71e86b271453fb4fe99f61a59c654fec6ca1a699e5412d04a1458532681504b5ff851a6034fff13e84f62c39e693e3cf8e4124f473d19fb5149d3fa14985563ff4527611852661e574761a85166db42570959eb15d0c8fa2b2570f8098ac95b1d6c65b24a033508a013b9cee65c399fe1aa9ca95c3c6c21a499f93b9db763b999bd5b8c02e004816d5b7c00e89056c75b490925afc69a5b156ab01982815a7e2f22b255874249585122c48a6dd568f2738ac9561cbf62b2558367f9a2e14699e9377c156377424f008824e853557b337a0e1261d57a2619a7155ed57a6ba844e698557b115846a69340930248af955bc09281346bb30d8be11adc29a29a8c551a8d56e20a864a101c35610195767b286cd101c4060d5c3561a89ac21ae86b61af9a4a8979ad51a8c6921a6868e1a59b0e694a25e66943576b69abe0d586a21a999a28979af11aedabe6b086ba66746cf1b39ada69486c266946cf55e9a4e1b399a155ec6b61ae999155ddfda55d86d21af9a4d55ddaf21ad9a6955cd77224e46d76979ae61a49ac9101c4061b59e3e0049f61101c07e7a88b12101556f1f5883d55ac39e03c82f9559c9ba30d893d556cc368ad554b260818240d55470e78102195a2ea1318b721354c9b19f8e06326a065458c8f6458548b5229edd54ec306522c2fa0aa83b94fed0326e19c4a14898b53f0c17605f8fc2207803e06d93fa52283ba35e948e3379a3687e547b3a987394fec17605f930a0c687b61f9861a35d948e33799aa54e94867c9827639883ee2098ca21d8a06a4fe8a5646a947954ed9aa46e948554de082209553387fa20e0a355271f287ae4eb544350a944a1f89461501c82a0cf4f8783d9559200d4063e188021fe880651348032009441548d5225499cba1a49b8d549c6c61a69b71548dcd26dd86ae72a551728d9e0a7e755136e78d25107d1fa30f920d049c1261148522107550f32c8c9d541c1f2876448f123890a422550356d943657195926f19375529d41e56d8d7657351e72dc91e5508ca4a0dbc0a60db541f35c8d7e56e48e32a588e1506cbb2653843a02d9dbd505c6761fe874e742540f3738a0e8c2540b002a0fd4d6c31a7c69561476d1da5e153571219a514d3c42a1cf534b09d82664b15347003a0e54d0c67657b533f09b93b94cec77609b8caa68c52f726389fd213c7fe213830d49dcaa280252731dda1e149bc01204549932b48991361defe361526b535867653851db4769c25499c26e48552630c691ba802929d1e5c266684879667b525b7fe83ad487c5de17b9c2947dc5a285b8055282d11a28289e1213c84e39551eb5ea846e73851db1219b41456ca9e7fa49d30f789d62748c0e816456b15a904544dc56a01550db0079dd9435c9d6274a161433c4ca11c868942cd6e242c96be433969e42486965b750cf27389da89c50c72e690c52c0ca2208682122c050b342c96e1431c9d62748b6655450bb16a805542cc6c21a4969e5b789d67a8509b01ca025424c9d62769e9d422ca222b2508714498f541bc50a1468dca5fe5053414906e61e852e62a506f156853270d505362d9c4a14a9ce53e3e0d63e3851671d504b8359ccd) (ReplayFast.packedGroup 6 0x3514c7f8259af684387de31f95da0c687b66e68ca28178d262899f3a3518ade3b24c7f09a8a5e0a787563ae9dde2f49fc632895a2399861e3a488252b7c19a31f48bf2b788bd410c81e20648bf22f9af61f7904235f9235410cd7e36c4f973288ddb3519fee3524db351794361df87b61879f263988fc922fc81e0ed9af61f7823e35f89de0a183162078ad64a292b61ed82760cd99a637387da789a2620d392dd17fcca23be8dc1048c12201e85fe22fa032572949659a83162a48af225d8fe20349eba37ba03e3408d3659d86725a048bf01e85fe22f966917fcd7617f460b0c687b60ce45ff048807a17f8a924c6838e0e8946e0c5946e03495b205d8af226d8d02593a26e59681aa2f08c3e4dc998e33c8d5a20099890a5d25a2bd41230a590420488db20a5829e1d58dda18295ca18787ee59087b62098e667f1a3620349eaa3e5460b37681220a58756525831676887f27898e5e572861e182882601587aa87041230a58122410cd764ba41230a58dda5829642048a09652541231ed87ea0489e2639795ca3fdc61e3f2c7662094f9780f9675376cd760a54db30a5807a22fd87635d96890a5c07a17f82964b1a03e89b966a80f964e2f095ea29d961a36c80d286c80c22658dba3719e2678494ae1a288be51b965a22089a223d8c8a2bf970a0d68ac936cc9be7ff8af20e58a2a87e4b4f30e809117fc07a59a8d72599429701e92c661d96667bea09686d87de56c961a51b82962d3829a30e9ffa593925659689b22bc8a268988c8a227817218485fd31bd3a65814b4f01e92c603483420eb8af65938ff656c468b29d80c27e4439b2408c1d0d2c2ae0c242970c5831a516407b0d2807a74b93e20a59d2e0e68806581963e19d8c9a74b963e434954a337a10e7018f3257180565439bde41186121388c6e353439b74b930d0a5c34a01e9d2e4f8968a74b963e37494aa5529492581805657187c2138904101ec07a80f839a75c9ffe0348afa28a8afe2688b4e25d82961a24b4f4ba92d2374921248c468b4f993ca2f08dd2376429701e839a0a58afe2688afa2939ffe034a03e3748092521947e50c8c3a030817e38342970e6807a7ff80d22bf89a22be8a2a80f83160a5937241d4297589829659c407b0d2963e4b993e2374949252a807a581439b4d4a03e0ea839a034868a4f296264b4947e0a58b4e59c429705e905e2628dee36c82963bcd54a015468b4d4839a0eaa03e1a28b4f26888f63408a26322954a7a6a132826468b4d4839a00f868a70489762d38fca5504b4f00f83aa03495423e590a23d8468b4d483aa034839a1a292ea52596822658a72030817a4618ef11a2c03e4d483aa034916e0e6a03e0d2833e353954a89b883230b8c263b480561a2923e484945a2d394321f095d5484d07602f93720c5921141dd3d641d92d94dcc17a221897e85253530d293e24c3d63e45b833e353954a20c8ed201595c61f084e256751873168e0d428ccde2a38d322ef8ef241dcff656f4e0f26588868da8ea23aa8e6e36d88be32181e5376d2124c393ca3bc93d52d3d3e20e6930d201c2b22a7a0aa3399f7e2868d2a7b28e0d0d2c80601490760d28b4e4e38d724f9954a84393724d48c9a4118612138867631ba3410d2d0764848dda2d3938e0a7930e1ff831e0d28de6394954a4dc935219d87ba5e04ddb37490752d3d4aa41d437b041a215014c37a0148b4e2059af661d4b4f0de88064e98b4e3b3805661da10e411987a1f684e219d8d4a3819c552d3c8060de80525118d7e2d34b5b2ad89492d3d0a242793a661d8c368438cde3518c3a61e8cbe32c8e063ed965a2d38daa46a80d2593817e46189912d3cb4e53b405301494460de8abe0ac8ae661da1b62a7a2aa80e9a362e6a05e0ee9f2e32f8c2623e8c9235383061f6816624d893a26e879d014c8060de8b3287e8cce4e98b5a35e98ae5ff82a20144b5b51ba1ba59a4b33337a1f90ded4462018ad22d68dd2552963201584e21f08dda2cc80d20de9f165584b330e796ba5018b321849a815aed8126a34ddb35c9495324c10670e4b5b7018bbe2b48ae6552a10e015904630e87c22d680d20de8dda3be86322668c92308800245b8d4d31bd40670b4b5b0e7a10e55290460159c067ce9b5232c8f322d68c26350a24631b4b5b0e7800235396ba5018b5a09f97a55ffd60a52b94950dec31a0de5447201944662d97fe82598766bd87de2b487be8c98d7e51b58b752a944720194465ff875a4e9587b35f95b158ccd7257255d71389a8e20c959f1849c35511d59e4a78ad2374833e55294461f780561f0a325567c75a4a187fa374923252b8de6394954a01587c213886761e6554b1f5a1c1182c75618253a735f95e941ece4e0c3480720193a541dcd7e4ee4807201987a41d945a863907941dd87a567907652a95d519cc18219c50778a5907641ecd7259050776d48f3241e90768438cb230e917a552963161dcd7e61d58af35e949534bcb722e18d2d3bfc43a636800a)) (q (ReplayFast.packedGroup 6 0x5228152778806e5564f9703480522079af62058c6e1f7963e3f092e61ed87562098e5e39994a27f18f953f0c61a5714f971f88a093c5e2aa3da9e213bfc96e00f4ebb023a35e42f881e014963e1ed9af657187de205861e31b874219da1ee3978e665289fc6282870a3ae841236a94f93aec0524b94e370c5831a5184dcf0408e1d155c55660b4db31ed9f0a3ca4d9f20789ca0eb46fb103a0790c8c2aa2a7838671b86fa0c8949d31fc01e11048bf22f87392f4c2ae03883092cbc9a283648bf2929efe47746fb0aa8a9e3399f7e44280ca276824a51e459326fa2190b2cd2a7a58d3108fd42a46ca2ce580408f0b29526207808e1649efa1f7823d164c2ca549808e207942a08fcf962cb408f16482760b2823e0238ad680c94624578f2a1908dce3a686fa86d8c3a50e8a92340a03e5238fc28da94811bec2ca518831a549944231f9449164c23e3f8808f0b2808e1f2827620790561648ef9023c8be82582ca1be881e3d38efa507867602348bf82582ca58395ce1be9646609808f0c687421f2808d1dfda761779a8d1becefe57787ee569460b58387e259142971878642467423f0b2829609d881e4ae87b608fa09648e85933e588bd0cdc182221897a852429708f82ca549a0960a58dce7c99e26398859250e83363fd45933c59892569433750e87e6518429709a8ad61df83360c5946108fc2ca0a5823e4a99bc648e87ca8d891121908db24ae42970b2a32a2778286207826a5a9823e2b5859238d94b28228dbe3289f263528d460a587aa89b833668a83122b2890e3209a25164c9de0a1881e0b2a32a09a99a2297823e0e5860a46c87ca1909a2267f95de1f686f61648be1182c2ca27782868ca826a668823e0e58a5e0a79dde3ae8bd23288dbe7c9952618285e63a4954d19cc97a19c423f40782ca1be8d9e1f7823e4154d9f7be8d9d415cd7e526501f8258d9f0b28d9d3facad652c9f4e2794d9f3be8f4e36786f93d3cd7e5834eff1f987e2565457b15e8ed13becd7e5914e6b35f90e1361cd5e30a923d2afd95a7f09c35295e13e48f460b2b586091becd7e4bb460b0cb860a09a92b90dcddda5048371169c0220a9a14d151c5a615145ab14990b90b2c9de0b286fa80c8a9e337881e6bd8d5e29581b67048a062af881a3a1a2aa80e915a7ce8cb27cb8fb63058c063048d4e1f695861cea2f632689da3bf84b2129830642685a9295c2ca1be9af61f78cde2078d5e80c8a562af881a8aaa03a4569f3a3289f2e3018d4e1ea8b2d326c8c63a94b2f0c58b2d295daf61f7881e80c8cde2b5a28a45387b609d8f2a7c98e622069146456861e32888261bd8762295914246a91552cbd1ba5038f19281ccfe32f8d4527acb222cb46fb35f8a060b2881e1be83ba20190721bee0963fa8a9e3378ad61be95da56487b609d8f2a1f98dd67c99f5639888261d88d2a5358ca246a89ea29595f51beccde0aa87ca8438fea2078a9e2778d2a34c86fa1f68c9a19a858e13091aa522879e5564c9b0aa8a9e3378d2a277881e3faa10e1f286fa3508d322e68cbe3268d8610d87422fc96d673388c631d9cc5361ca9e3378d2a32c8d326bd87de84390563fa89de09d874231f99fe5ba83122c7a1051beca9e34a8cbe32c8c9a34c86fa19a84c25228b1e6f78d4d1bedcae5bb9cbe1be8d866fd4db30c68db1281cd7e0b28a9e337881e2779af68438e8671687ca370881a80ea2aa4569f3a3288cb232f8c923ed83060979eca281873a1878dc650689da3bf4dc72a791aa12b84a63a996ea5b986925b04dc36d48cbe36a8a9e3378d32032a119281d43656888bf0c58ad60cd91ce81a42cb22f82ca2a3881e3f28dc6465a2263cd87ca70489768438c3a6bd87de3378ad62778dc20c683ee3288cb232f8c7e3d390fa49e917a49886f64a68dce281817e8374dc370489762a38ad64a4827687b8e6239a9df63be8dc232889ea80f8a564ab4dc72a3881e3718fcb0eb8af9371ca8e337a10e7048c3a25d8dc61f2901e70489768438c3a6bd87de4658a8e33791a219090763f24dc709a8a5e0a787563ae9dde2f48dc63288efa3708642187918d407c31a40750773988e6a77d8efa3c38ca237042cb22f82ca41d8d7e2b5910e48d928a4ad87b609d935941dc2ca22f8d7e825910e19092a24ad831a1ed8db31f88c7f41d91b90b2c8be35f82ca31f8f1608f87f65684c7f50d945e1f98db10b2e09609a8a5e35f8fea6bda10e1f78c7e3118c42420877e0c687b63759f266e68e6e7f18e623288eba20991ae8178d262a58bbe57d88c226582c9420d08241f95da7cb87563ae9fc639988263a49db931fe10e30e826a2978cde31f877e0c687b63738dd66e68e9a7f18ca23ae959257f91ae05fa05e8da8a9657d4c7f09a8a5e568963657691be05f829e1d58eba2629dde0258dc6328962a3be8a9637048bf22f90be22f8d7e31f82764a2861e82592a26bd87de4ad87b62b59fb241ddf26398a1ed2cbcb2e3124c7f35f8c7d417c0563a4cc36) (ReplayFast.packedGroup 6 0x1189bd111edb4211e9c252eacb9a2ea8d31399c50a13e45cb3d68e8116ec5ca65485ba65145cb17085c9175c5d65d44ddb37697d20739731398c4ca2eca3312cbcb2e2898d01397c076021893916bc1a20299e91045c1165c781be5cc41c716b9051045c1c607497ed028c1160478a9e0284493124845e70940a702981a1175c1de6bf43bf0d983bd171c5d617185c2661447711d976e1249bd111dc47a11d97d538bce8e11d844a5e14df33578de32ed8441376c1de071997d158cc161584dc72df858a5ef4db3454862250b4d9f57b95b610494f1185e18a53c861656d4d8b436997534ec17e4ed47ef34e87ee4d887e24d74d3b4e693661fe93811fbc7e61fb937d348cd224d986424474d23188861e44a4c6f43d81824414c0f30398e605d81824724c0f454946a05f942d2e5d3425874b6f05d817a4db4b5b303814a7b985052d4d12a05e93b51c0c14a2b2400300087012a9c00266c4a476358a0b6eb852271a45576c1855669449e75ab83fa01f82f9092c24a880437f6f698fa1489c910abc15a78882a60ab9889026c09a0df490b7c6a00d0e9c3a60c248bb23d9589209ccc20a148237f191191fcccf64d347b76c285e26a343f70fd80551e9d7aa06e99591e8c7e21fb95a11e2c73204846fb1e298f118dc856216803e5d9819a25c8d5a0df462b003862913acd3e13a87a5093ddf6217824d18ac8fe826458f163805501bcd7601b42ff0e182fd0a5c29645a44e72079251106c166559419f152819d098ccda543424f2b589e504ac07a4ee40970819ff5001c12a001408f26b9f8101bc096023806e048423f2e58d89049ccce76b409708f881e3768ca21d0826229e8d0280f806e08f84e67e680960e38e36549862a0939442831897619088263978e623999e265288e4e3a68e2e39b9db66b19482106948e1b8870a1e687a231b8aa62ad825e54d894227e8126316885e22e462b51886421be4097139826229e823e831897601ba03e340862a1ed8822025462b093806e2079d9e0988a7a340a03e139823e8318976025824e207806e76787e206d82962098e667f18e5e3a68e4e528867631b8a0a1c2879a2d687f224292d6177a369025d2ba58b829e1908b6e02544e708f82627e6824e01b862a0e8838e5498296139462b098823e831806e26f91c21ed8b520a58c6d08fc24e01b8d2246c864201b824e34891b20988a7a77395de0c687b6419906283189767e6881e80f8d0257e96023768cba18d838e510944a08f937218a817a3698a4633b923e015a1ca0799db223e815202e893a27c830518dd1b24a99d9e030826618d82d25658aa236e817e3e54d2321e82612dbd63a05f95a52d7d5c250e817e5234b5b2428c3e1fc424f01b808e048824e0988a7a825826227282622078fc92d4c266444490b099928d1fcc2664b8424f0988a7a1fc9f0280c89fa2bc8d022428a7a2738cf23f3a1b62b28bae0938b07225892300783291fcc2b20988a7a273881e80f8d0233c8dda3a98b6d1f2d17e397460b0aaa12d139c06e45784e60c599d5139d1b21fc915d106d48e2219481105c64e01543ef215885a626426301b8efa0c6808e04883ee39a90122a189ce2078d7e098905652987ca5838cf23f3a1b62208bae1058c4a5a18c063048336060967a8528976562441786d8a86773917a09cccba376426301b808e04883ee35f90de4398efa1ed8a86207a0963d3860a6098742529861e31ba1ee097826209c8e5e3989fbe5288e4e38b8ca2381870a0c3879a1b884161068d3a34f84e21398b060159f0230d8b5e2d4a26e75147cb1fc831618790cd0fbc06e1f28e36207952641594a63be87e635f92ee18783ed1f2cd7e01b92ee591831a1ed95ce18787e61d982662098c6e36c8e5e5838aa639382be33c88167f746fb1fc99d5109c3ae7e642c30b084261ce4363330915901be35e01b42cb0e89e3101bc36201b808e1be8a8e75c8d9e8a280d2190915a32c8cbe80e8f6a8aa82b23398a8e8439f3a3ed9f2e304958680f873a37182c91bec06e41c436301b808e0d8a2fe0148ce6207902252490d21f283166bda10e1f78c3a571861e0fb92e62a782b268d915a80e83ba32f8cb27ce8c923ed830659f9eca0d381821ce86fa37b43ef378876637c4363023806e8d780526bd87de207949258187ca0c599d618795010cbca82348406f0238eba01b832e80c80610cbe0960349c1225da03275c8a8e3378f366bda10e28187de0d8835e0d98c3a0a187ca190832e3d892b24a7928619d874287b83ee3978cb25288e4e3a68fb61c2830e1e692da1778b590cbc7ca7048a8e20782661d988263988e667c99fc60cb82d206e80c25a589b63768a4a78290c22484ff78ae8a493f0c6e638c8e653e5ce9a542406f3ae808e8d7806d31bc7421f8a1ee36c8e5e2a9907901bc0523e58a9e2079af62058c6e1f78cde034963e3f095c61f2831a19d874287b8e5e39894a23939f261c2830e1e684122a9a02e13894fa0ce825e55f91aa))) (q (q (ReplayFast.packedGroup 6 0x6ce8231080c4ca1318b9a86441b335380363018c3646f80561ad85a20478dd21ad80363538c0646f8c36080952a06c81aa25891691adcd4e30d805600d8c0646f86b6318a16d1adcd4e00d8202047900e0f58c363018b9a2fa90c6312a00621c9f89080c11e3538036301883a2048c3646f8056178820216181be168c4c647d902279442033eb81be31891f506fc3d65d6a2dd06cc46206f901d047cd4e00d811e080875220e89261ad8c062049ff606c847a46f85a106ccb7e30d91be100846201a81b22744753353803604786b613584ca1d48d4d080d16600d8d4e301811e1ad884a080822206c91c2274516700d8d4e04786b66068849274d4ce35c94c91adcc062e68bea312895e779411f35380362749c0646b86b6047957a271411f2498c062579de604781b20459166470c46246fcc3613e46b746b89d27018cde25d8d4e20e884a34c87de20482020888a2206c8b5a11894ca49093f21ad931d46bc9d2701883a21284d620482220ec49d300d8d4e3018b9a312895624991ae47d89d243851af35380363018b9a0f58fa643451970948679461cb467e78cb281983b1174cb9a174517f7cb97c545dcc36199516b8288931439d8725fb9d66439514707d900d450c92640350db76297d222a9d81403d00e3238c827384c9f3279db1403dcde3219d890bdc9260bd41cf2368055070d796148976d06fc1ce06f81c13bfc51663b485b01b90a90adc2b66c64857215885a3bf41cf07397ed070d95a0709cdd073d8aa07398ed3c0c01e3c0496b004867900dcd4e30d8d4e3b4803506fc1da06f997d20fd6ce5bb853a5a4475301a868330d9f8917ccc3679e445f16283fd06cc45e06c9bf5175cfa677040af30d986900dc03602b84931249cea3169ce1124cc663219d9106cc45e06c40af02b8d4e2df83d63579f3a33a8c260b641b3124978500dcd4e02b8b7e1628036450820617c8656100800a0038d6620481b223d896900dc0ae436803620c8d6500dc0ae4368d4e450a1d22df83d620f8812403803617587521a0496b25a8d5d450c0ae3538b7e0f583ee3578c2648f50db353858a19950a31629e7917ac5ea47d4c635dd884917ac1666078055175d23e35743bf0ef85d66ab40af02b91f63538c3624980560a28c623239ce902bc0ae17a865617c45eb02b85f219285ea0158d6638bc83223645eb35385961998926359883217a45d317885d11edcc823189d9117adb0a3189afd178ccb235245d33f79dc102bc5ea1ed91f602b85e237640af1ed91f617a8e2e3538dda11885d2204a05206a80ae8ab50235b396ee14390b105acb7605a47b717a87b6376d4ca35ca10e5334c7f3168b9f6f498f21489c8917ac5ea3768c6611248db8e1982d17ac5ea3428d4e4288ea637688da3189021236cb6672688da31f9f3e2e782e93a9d6da5b3844e5be4e2f38ba10e3a04e2f17c91f63a985f607a8e2e3534ea711890d938bc44a30d862d112c44a6fd45e311881ee178447b11e9bf645d9ce117dcea638b9bf517cc5f617c90d9361cc3236150d37cb8d49376dc2a6f6844e7554c7f236a0452afcc7e35745c71718abd11dc4766de97aa1219ce10bdcdda0bd97a93f2d0d25d441cb0728fc902ccba663080b602c47072e98705446ccf210d510b4429751317e03a3178441442d3566c047a7142865d15bc166015411704587a504dc13615b8e89295ca5635742f70bd9cdd441cd5a29250e71779885438dee677650df464806e44745f717d90db84394a5434d82e06e9925072c1ca63b81ba65f41cb07581ca5fb4b5765f85de72145bb1428665118c5ba2d540a33468d1e028444b1129b79028df46028445f47a846211797d5112c44e1129cbd3a9ce2e3a99b79433cd525ef50c35ef9a162e18d2542fc5b27908935428da5269d844e6b6508353b8a521bd94dd41ec06a7d85017198901619a4e833a0806e53c8d7253d507756d806e4dd40b302c9dbd405d0160cf4c7f2ed8c7e13d50733178d322a5811d419cb727a250635e597da14c971d415e2a255b505352a994d408dbaa753501f4678d72466501720c86a1342d0163429c09405d0161149d226eb50175db844e5f0501308490153aec8f649748ef7e988ed17ac5ea3ae9d521139bd13f2d7d25c781c25cc4f9702a95053d8cf6276188ae5f34f6322888a65f54f5b60c9c091dfc77e6494f4f1a486c26844f376d69b4217799393aeceba17a4efb3be9bd25db84966eb4efb3be847e12097d51dbce3e139876e4b34efb75484865f045ef7649c8a17b99813aec46a1159bad1edc5f617cc5d230085e111bd1da17c845611b976d17cdbd25f5845270945e31ed9a75174c5e21749c2a1769c91178dc7e75f85e270745eb7099b421209c09174c5f217a9bed16cc5b217445f717d9c2a6fb85ee65145f717d921e178998517ddc9217d99513a9c4525ea47a71e998a90bdc1ca65642eb0bd82ea2924e8f35c93c13a0d3364ca8d7a4cc4e6b0a4823132dccb67c3447b11e844a) (ReplayFast.packedGroup 6 0x4148d4e00d865e1628bb210e802a301994e33c8bfe0f68c3276c8d622759ebe02c80f63be8e81161c03606f8d4e3018bb231298da8b5456326b84ff21590d111ec5ee118c7b63169d8d06fc1be118803612b821208685d1118c1be193805600d84ae1278d4e1189d660dfcc7e0df446f654852264e446306f864e015803612b849e3538c062ec8c4a1728b9e269844b3209555070c1c25c743bf5db973e1aa97b90dbd9821709c8907ad4a611085c600782e106fcd4e00d81be3578bb60f683ee22441cf00a997506fcd4e30180362ec83da07385ca06f89d62d641cf0738d4e30180362ec8c4a07a91f67798d4a1619fd507ac4a254aa2d5073cd4e30180362ec8c4a07389a621541cf3538c0600d8bb20f690d106cc00e8c640f77e79f2e32740ef1789f2e544404f7cb8d2500dc04e03b8d4e03d872e00da0ea3a0847a11b8596083866d00dcd4e01380f603b84fe45081b235380ee01380f613f9af6337872e00d8c062e69f7a2a58c4a07a812e0dba0364318ea607341eb15f872e07a846218e844906ccd4e03b804e03d84fe1cb81b211e914607ac57e11894ca35f94c506ccd4e03b804e03d84fe00d89260ef81ea24a81b113fc59619743bf00d8d4e0138b9a2d980f61cb80ee301892621585e22d183de073858617d40f703d804e03b8d4e30d865d0dac85a3e641cf3f98d7e3fb40f701380363538c0630d82ce03d40af27590e1013c0ee35380ae073859601381f2199404f35380ee02b81ce165804e0838665013cd4e03b80ae07385961998d4e00d80ae0738562084892a01380ae0738d4e30b821200d80ee0da885612e8b9a3b29de62fa85e23ed83e26949ada1a49ac10dac5960a2c21a19941cf02b80ee353917602b828a08181fe07385d10a2c0ae03b8d4e45d80ae353864e015828a371821e75988d90a2c0ae193803641180ee0a294a60da81ce194428b02b8d4e7598d4e0da8d4a3308ca230b85e2337885607380ee77b88ee2868fb6194828a0c495b656ca29a8bb436b35380ae75981ce02b822608a8d4e247804d0a2c3124a0404f6499b026a39a765d49afa177804d073cd4e02b80ee45d80ae353828a40a84ba19381fe073428b02b8d4e00d8b9a3b280ee45d8b9a30188f677989a63528bea2158cc2434801682640af00d84fe17c84fe40380ae3538c36015803630180ee54a857e408813a7ac84fe0a28c4a352891a1a889661ad87522fa94a6072860e6fd9c361769cd6356836e0daa0368478a9a0ef47533379af634794211adc1ee17a46a335380363018c4a03b8856779846225b8bea2908a3e32390d272f80de40b8742409458708285e915cc06e35d8d7e4fa44ff02b82032498d4d02bc0ae353803630180f502bc0ae353803630186a235380ae30d88f645a40af353803630180f602b80ee353803630183d62dfa1c2243820200f8c4a271923e2e68d6213f957a52981ca118860e06a96ee0da8ac9080c03635380ee301895e13e84625298fa61788fb502bc03615c8d4e02b820115cc586353803630185721a8cc4a17ccb9a4034573353858603b80ae529803615c85e72588c3645a457311885724114587353803630180f600d8d4e30189a63128b9a03b80ae52984fe11881fa13544ff301857213f9e6e35241bf30c82d902bcd4e00d8c0602b80f746f91f502bc1be6bd8d4e00d8c061618c4a2e680ae30d986a87983666ce40af353823203d80ad161cd4e0f580363018c467ee885243441bf353803606f91f630d890e438883e01541bf353803630189a600f8c4a2c88c3606f431301b8d7e4dd41cb0728d728be41cb4748d7647b411f59b806e4fa40ef0c4811e0cf883203b86a219840ef0478d4e0cf85e603b892617c40ef16185e6072811e353833e00d8d5a20c94aa37483122e68eca2fa9de6352812e814836e03b888e8238e068684587353811e179833e249858617cc832174db023209afd161cdd20c48d4e1798036047864a249858617445e7072811e1928056353833e7598e2d072cd4e54a811e1928d4e2df84ba37180560cf9d6620c8dd20c481ca1799e9a6f945e73f2901e6c090e63d68d0e89185e5072c036047864a3538b7e0cf88323eb8dc6352a1560be84ba0f59d6635694aa374831240f85e23ed89c606a81ca17c86536158c822d59c2117cd18e462919a447875a43d4313353803604785f21948656301833e13e88321ad81f20838d0a0c4877e274431335385f20cf820e34281f21f78c0619484fa52a8dd219585e224a891a352867e234807a32887527789c0642282860c488723d68f4e3cd4873532924274c93f11d4cb9a7de8d1e0238ec91adc11e0cf8832353803617c86520158c0613e88d917cc6521959e7906ccc062e69f7a3128966238411f06c8d4e00d8c063748c3646f805604785f247d90227ac813a168d6e20ca411f353803630191be52a8dd206c811e16891f6212839e07b820a11885f653294be49094c21d6931d168cc2e30d872e79184027ee806a)) (q (ReplayFast.packedGroup 6 0xdc03602489a245b8afd024c03680f80be08e82d24b892d64449d1e48e831645b833e0248d5a4dc42d308e80360b49d1e43c94aa43f8c6e39290f90b4c0360b780be0b4803508ec0be00d87aa74782da08e915e0b7807a7c7818508ec0360b780be00d807a09a87d645b8286015823a2bf42db00d82da0b7d16e7e642db29d803674780be1ea807a2b5826a0b487d652a833e01587de061877632a914e38991490b4c07a1ea87d6377805508ec1565fc89266ca8aa502fc03602f921a43b920e74791f205e94aa4808e4a47f40bf00da03e02f93d244f93de29c80c225f888674793160a6817a1f3a0ca0978e6e22d885e27e826e01e40bf00d87d645b80561dd8afa7e68a2a01e828609b8d5e50190465608d424ce403700d89a23408afe4068a2628a8c8a0d98d6100de03e02f806e00d87860eb89762be8a2a08e91024af92c248b88860c59f0508ec0be01b80360eb9f9a00a8afa293a03e1eaa08602487de30e8186454946a51980c23038e0d00dc0be01ba03e00d92ce4af8bc2825a26e4a580f64aa87da19d8e923819d1100dc0be01ba03e00d812e4758a7282591a60a790de07a87fa3f4403702f806e00d966282595ba7678c3e01ba03e5958886030899609982d236e8dbe3a69f262509276588403702f806e825803608e95e686c8cd256b8dba58587fa3bd423b265806e1a28e963658db686c863e563403782580be01ba03e578875e0a795aa58487fa0999272557803502fe03e08e93b64ec920644a93c202f897e1a280c23a58d9682582de4e0423b0db82da80f82f61e189760eb8d764f493de4c580c21908b4e08e42db0db82f61ea82da35d93ae190a0964e5837f1d5829e1f88d8d0b6e03e0b6436f35d92190bdcd7644f42db35d93d102fd3b2481912a4f093b602f9301086dcc27588c7275740076559c320019bf107dcbc24e141f32629f3107ad1b601b9125073d15201b911506fd46601b930504bd1c601b912d03de2c676740ef0c5944d00dccd20a79da900ac12204a401b00a803603d801a353902a30d805619981f207f88d900dc01a00d80ee52a802a192805600d80f60068d4e40a9ece02a9e4e1108bba0dfa2ae3e540f700d802a353849e428402b00d802a00680ef4fb80f500ac03600680aa00a80ee814a0967938df103bc01a00a81ee353857e03b85e900ac01a353802a03bc0ee353801a04b859e00d84a63a2801a07d81ee17440ef00d801a02a80ee357a1b637840ef00d8d4e0068c062ec8d061798c4902ccf62436404f7ee8c4900ade1647d401b00d802a00684aa2ff80f5006c03600a809e00698da6308bb2124401b00680360f68d4e01383ee02c8d86357a1b62ed81e902cc04e00a803612884b2357a2a22eda331013c02a00d84a212c801a02c8d4e39894aa82581ca52980ee15f804e30d8056183980e6569c363438176138946103bc4a211e401b00d802a02780b2353801a6369ef66308b2611d401b00a803612c8d4e02c849202784b23178d2612883da3018bb23989f2e37d801a044402b00a80b200d8d4e03b81be073984235380b200a80ee00d870606f81ce0b6821a17041cf405811506fc1ca52a843503bc0b200d83da35380ee07381be0fb8d5e2ed889106fc59606f8665073cd4e03b802a02c82da07382f607242db353857e00a80b217182f640741cf35380ee00d81bf3018bb231294aa65d89263ae40ef02c8d4e03b917600d80ee127864a06f805600d94aa0cf8abe38b41bf0158d4e301833e13e8e2d03bc02a02c80360f68d4e045901e03b83ee1718d863b440ef353803600a80b204581ca52a9976362800a1a091f5013c36e738402b00a80b2353804e03b859619940ef06f804e03b900d06fc20201340ef00d83da3538ba6843892630184fd013c02a02c8d4e45d80360f68d4e8438c062ec8c3617885ca47d8b7e0b6402b02c8d4e01380ee6108d4e00d804e03b802a45040ef01380b200d8d4e05a80ee3498cb2073885606f87b61189d8906fc3da2ec955103bcd4e05a80b200d83da2e984ae20e884a249885620481be3019185013cd4e03b80b200d802a112900e1988c320f6885630a9f9e34c804e2888bb2415444b353803602c80ee073802b2d998c200a8c2616140ef02c8036353856203b864a127805607385661128b9d073c1ce247953d073dfa60f689c6309890e25c8bb20139af620381cd03bcd4e00d80b2158900e1369fa60f68c2630d890e2479f8a54f801a271a17e03b456312b84a611ed1f630d8ed111dc3da05a804e7e79071086c1161cb847506fc3ee00d8d4e2d98ba602c83da309918502ccd4e00d81be15880b2165865e414821a083858a084857e1cb910a11e8dd9162cba62d998c22fc9ed602d892a238456306f803603d8d4e06f80b21cb80363018bb231298da10e802a158847616285c34148e81162cc062ec83da01345633018bb20f69d6a1589f7902cc0b206f80f600d45870f68ba62fc8a9645f40f74468d5d02cc03606f8586) (ReplayFast.packedGroup 6 0x32e8c368d7856219d87be06d80022a19dce273831a0aa8ad23b58eda3939f263ca833a13e815252987fa1e684de295917a271893674a88fa3568ff50dbcae637480528d780022a182aa07283867d9863678840532b98dd20c8805229486ba1bd43231f68ece00641eb0aa83867d984a63da8321066c00a00884a9000c002374a09606681ea374806e10341eb0008dd282581ea066c596266819907ac00201b8dd22b491024aa80ba8d78f2a4b19f262669b5d066c06e07a875a4694003000a09606685962b9858a01b89820db875a89895e5066c002825819a01b80028d7840d066c06e4aa87be2b9858a2b4933e4b1828629492964aa867630d8e923288e068669a1a1d18c7a492864e67e40030e488128258eb60f48d668778cee06688425048c4a30180028d48055165ca6a01ba0222b68ede20895d1162c06e22787da161c7d200645672b78a32801456335c95f104cc13216844ff111876d067c54a06744fb01b8fbd02fc06e02f40f78ca80f512cccda32d44af00d8d4912ac8d60a044a70ac8f150c8e2aa0c844a327685a50b9c0660b9419f41b819d127cce28184493424868511ed89e5d1447785b82e216f44636ca8b8a112de423b48449024c182024444b13e84f66ca814624e8b0e003968e21f441f0ac80dd103cd724b343ef35c96210dbc36e26396110f2cd7242d436f2609ff258542db0e79a820b681426ca8f6e39c409b0aa809a82b42f757b806e4e442df1428fd60b88ab10b6c50a6a08ed240c42d351c806e4c4423b2948a61079c2a62e841e320b882a5e941cf48092ae49f922a4bd929106fcb0a859417b1389a1d059c00a01a997613540cf1fa9f21031c31624240bf1d9874247f40bb097a06e4cf403f29d82661dd80cd00de03e00d8fe274ba0322a48d0202f806e00f812e07a91ca07390de303809100fc0be01b816600d8a92340a03274b817a5988b3202f806e00d9d2e2a48d0205e96160c681665988cde425a03e592a03251a803e2bc89763f887aa80e915a0ac8bbe2da9af630395ae1f795621888dae17ea1ca02e80c613881520c194ea2279eca2f5826276c82d905ec0be0788cde06f83164dc81e233780362a48af225d81be35a8da602f806e80c9d2e80f87aa5848b3205e806e2a482b256a956230fa16a37b80ba34d8306252825e2a8935906fc1e202f806e00d8a923408af225da03274b8fe280f81be2cc8cde2a4915a0ac9af63038db250b87de30fa36a3aa8db638881e618080ba1038da1078c0be01b816600da03274ba03e588965651d817a02495b905fc2b21ce40bf05980362a48d0274b8fe280f817e02f93c244a93b24ed8cde08e40bf05f816600d8a923409d2e3f8a03e02f912e44c913e4498cde0c782dd02fc17e05980362a48d0200f8af225da03274ba03e02f93de4e893c6337831e1fa86426bd8a061f68b6e4db881a30d8e92872a03a0548bbe7ce8dae02e82d902fc17e05980362a48d0200f8af225da03274ba03e05e86420b48cde35a80be36980ba07881526bd8a061f68c363a49de27ce881a0b6e2aa387917e1e78e190b4c17a80f93d24eb80924de417f05980362a48d0200f8af225da03274b8fe280f81ce06f93164c08f724c286422218cde6bda10e28187da3a487de30e92fa2068e8605fa03a2539f3a3aa917e38888fa1809586895416700d8a923409d2e3f8a03e0b4806e0b68316059812e47281ea86e82f5059c2d20b6831601b8cfa00d8a92340a03274ba03e1ea8166585a1ba1cc95e604882b233ca1b62739e0e2eb8c4a16988962489e09059e03e74b8a922bc897601b831605e836e4dc816633c95d2024958d0dbc17a0c5806e5848e4a1cc95e259382b233c9f062209e0d0bdd1a633c82df0cd90dd0b6c2d201b8cfa00d8a923408af225da03274b8fe280f87aa45481be51a8a6e2f0888689b87da513850a0c6873206a8db250b8c0e6588c3e7698582253993e3a883ca22c42d300d8a922bc8976340a03274b8fe280f8d7644a93024ec93b62d481664e08cf208ed37207cc31e4e641672218a6e2b882a23348aae83240bf35a8da607c403700d89ca2a38a2a7ff83aa26fa0c61f68c36059893e24d8e9223e8b823328b22898a349024c67283ea11100dc0362a38afa45b80362a38afa80f87aa0eb809202f92064af92aa0c6a35e1f692c63fc8e9102fca8e8258d0280f87aa8d787da3a48ca202f912a04b81ea0348a721bd40bf08e82d20b6831a6e6965a02f95b10b6d61602f95990b4d5e2593829e1d2a08908ed3b64ec936602fc62230f8d99024c0362a38afa0eba096340a03e1ea806e024920e43b920a48091fe19087e210791fa87b817e1f2409301b80362a38afa0eba0961ea809207a91221d587e28d787da34880d23a4a1ee19d826e3288fc1024c06e00d8cde2a38afa0eba096340a03e1ea8d62357836630ea35e1f68d220a18e92381809202f8d9a4e8837e4e240bf01b93620df935d024d3c64e793864da93ca19d817e09b9911)))) (q (q (q (ReplayFast.packedGroup 6 0x82fa1ba37990b67c98d9246e909d099c03200d83d600e80160f8828286880260eb416f00c90aa099803242a803605b82de41a416f0e8816d0b7c0323e287be0f7803a00583e23d582821e581e300c8f563e281e200f90b5099cfba009c03200e801605b838e0a08f8a00d83d600583e200983960e38f2e3d5826680f908e04480c20ef97361a79739078c0323e2803a00582823d5886681b909d033c7661eb80cd05bdf9a00d83d600e80160f8828e54b8b3e2c69d723324033078816e45b954a015803600e80320f6907e10b884617a905a20280da0ca82dd17ac16e552805600d907e10b83de0f583e219d952288f90ca350874a24a8f5e3d984222c7442f3e9803655280562cf8b360f7803a00580322c683e220a842e41686768659039078c16e45b954a015803a00c94aa0788f7e000808e0ca89ce50182df0f783d600c82de7ac97a5078c16e45b954a01583de0f583e250188460788676548a23e350892a3d78b1e108a281078c7de45b87aa55280560f783d600c8f82000808e3ec82a239d81e20b7825e28043ab1d18bcd05bd54a01583de0f5801600c83e20cf85ea1ee801a74ba28254b86020ea883205b45eb0cf83d60f885ea20c8ffa180954a015801a17e85fe3f745fb0f783d60f885fa61646032cf8b1a75c9f9a33245fb0f783d617e45ff17a88320f886560d545fb1a3869e6d5852a61345eb55280560f783d685b85ea0c88f8117ad54a005803217a416f05ba16d0fede7a0fe807607145ef0f685ee10c419b00980e206682f917dc1028d385ef0e7954a195986e040819a17b8e7a1108b0a37245f31539b65066cfa6007819917bc4d68b884c517ae36605b45e71f79efa20045db2498af1107c29e85e42738d7808d046ccd63ba40df33c841d022ccf20ac80de04685c252a89ce2a18fce33ca09635782727828c4202284a22c1408b33c8d5e04689ce2a185c252a82721a182b222f8cf20468a8617094aa82585da460808a0ee45db00d8d4e4219dce5548d5d09cca8677382722d145d3588806e4eb45cb1f487ba1f19399171d3f601b92f1170ccf60ac8a862738a4a2eb8d5d16fcc6631e9d99169c2de600857a3f545a310aa015167c59e154854e60e459f605855a6994597552882a40c81e1014c05266841af2dc81ad162e3861bf88d9158d3764cc93aa8cf939113ec7461dc9395137cbd613544ab72f8d0e73844a780f8bf9126d26a72a440f0a98fd9101ca86382a1ea7d884210fbc99e22e43d388da2c90f2c67e3819ed90d2cbd68b940eb03a83490ecd8060be439325a8e9d0ddd4fe00093350dbd4fe02393350cec98226691310b6c92e15f8931069deca78f83760c141536928696693408f35c833e1f794aa0ce808e01e8152069899a2948e163158ed60a89e260b641530ce807a000836e0544377008926d0c8c322006433b01e808e0dd8ca26d483390ddc27626687910cec07a09d808e06d80022b983b20a1833a1f5a10a101433b5a681b6000805605597f204c9b2a7ac8aa50b6d56256541cf7b29159023c07a29480022b994aa0b6808e0cf87de05481a688b82a232a8375069c33e1f794aa57782760a88e761f48ef1054cd72518408f0b6807a02383166bd87de33794aa29481526d48ca23c683761f482a2015a33646841530c58a5200082762199292073927e0a8a0be40f89fe39d837637a92463238c821af86d23848151023e10e0b694aa01e80022b9914e50f808e6d48a9e3cc9c06069a3360c8c7d2015408f000922a0a7874a27d8fea260898e21794565148a9602342db0c894aa01e8ae635c833a0db833e1f782761ef801a39d94061f582a201591b256584e218482d90dbcd7252a80022b99ac609d87be006943a50187d601585ce13886126789ec670b433b0c8807a2948b926d4432301e82860c894aa35c83920cf833a1f7836d0e4c00248e875a51243230a1807a6bd87de0c8833a0dbd4ae3799f263948f750cecae60db87de1ea94061f5916e06180568a9827618499990c8cae60c8833a0dbc01a1f08ef10cec00250187d645b805609d875a6668612488432352a80022b9922609d87be2b6801a323940645b9999069df3a0e78c9243a82fa006830a411a2e25018d420a980568808525014c6c666440030008052374806e0fb41531048499000c052374806e000a35e58640030148dd201b8cde05480022a78ad2294a10e30e959a09d86222668aea1e485fe3b841530008052374806e37091b5014c052374806e0f280520f783da0f88dd200082aa01b8a9e8c086768d78cde843909e2c7902e09d96a267699e629284121778fe66448daa25981a5014c06e3748ae6014a0968d7856219d87be0db89ce277832214280020aa8ad230d8e923288e06054889a7c0886e0978f2a3758e321b986ea1d1874e01795ba74f899a31a87fa3149d3674e9d267508d5a23141530db8ae637480528d78ad201ba31205489922ba8a66595415301b8dd20db8ae68c4a0960c88e923818052) (ReplayFast.packedGroup 6 0x12c849e0ae43eb14283e90a2c50a0a243fb14283f90dec50a11d40570de8055164c592015415f0578055112c50a11241331428131180c50a5fe45ff142a0ed17ec50a88e45f7142986917bc50a799441b106805517ad55a01545cf1428f45167c50a6ca459b142862d0b8c50a0b8459714290090ffc50a0ff41431428141160c50a83c457b89f805515dcf52015455f1429f89156c50a82945571428ed1154c50a4114533142a15514bc50a82d45271429e41146c50a78e450f1429e350fcc3f20154503160805513ec59a01544f715d805513cc55e015447b1429db9119c4f201544031428401118c50a196445314284f5113d0b2113851214396cd113d6ee14796c110cc43215085125c5443f62c852a71144335c6852a5e442cf058954a0b343ab6aa9a4628786922374163501916e552805610c83aa00c884616985960588d422468052426969d0ead16e501843237483a910cd54a0159e7a1408e723e143ab45b954a015884616985965b88132350891a0ea80524248d110faced235143cb0149e3e05443ab350892a4228f5e7eda2010e9cc16010415f3e9815d026cfa6026439f3e9917d0dbcfa629543573e99d590cfcfa67e743233e995150bfcfa60bf430b3e98fb50aecfa684a40e73e980e50abcfa68dc42833e99f6d098cfa66e742273e99541079cfa60ae419b3e99179063cfa67cb417b3e9923d023cfa677240433e98b4500ecfa6010403352a803219585f500cc03a74b808e00c94aa5354033552805600e9d2e02394ca184933200c807a1bc94e21f084e219d801a06394060db85ce2a783ca70b408f00c808e00e94aa4c89d2e0e7954a279817a4c98d7219d836e2a783ca55280565019b524c785ce350a23d05ed54a0e789e652a835655d8a121b340333e99d2e00e839e00c860a066954a01594aa8d781e64ff94e253294d605e94fd079d4aa8d781e635c94d9079e35e07993f2533a1ba53041e70cf87de8d781e635c94e5079d54a01587d219d84e21e68e567ca94ae35c9401066cfa60e78032182803a55280564bc94aa4c8a35e4c9931e05e933500ed54a01583ea3e9954a015803a066839e2a78bd20bea0aa11184320c282a683082820988d0a08985e25c880163b4988a61681e61a3852a6d542270c882ae01c82261569bbe6d284665de432315483225f2844e5e3432311f845270642af3e983220e984666ef847a14b82ae6d543a73e99b4a156852e07982ae6cc43233e9977a156852e07997620abc3de7a1428334b8f79089c1e6154972e11f98dd079d71260f8466613419b066803a0989d2e52a954a015801a1ee844683a84360ea9171066c262111839e5528056066807679e8e728de419b552844609884022df8d5105acfa662241071219a4d03ccbca2f1967900ec03a08382620e7954a01580f2433828103ccfa6079803a3718446041816a2fe8226884826203c820e552805682690860059dc20fa85c2006832206684fa6ee41e700e8dc60e78262083954a0159e42162416b3e9803a098810603c82260ab816a2a7820e7018c922ca8d92826862a2b081e652d42af55290c2089820e42f427f3e9820e05883a5098d40600e419b1f484464cb8bca4f4403b0e7884a52a839e111954a09f82ae35080560fa96c615e8c2e066803a2c8843e11c8bee2a783ca098403b3e98016552805600e867e6229eb20918f5d0abd54a0ab9e4211842af52a8fa6111954a09f839e0668016015852662282a652e89da0ab81620fa85ee18984726e18bfa6728c522a79f9612791626e282463b144e71d1877257c447b154855a613442f8a6965225e965d035c3ba014c05210b86c2035442f6bc86da693415310b8b16054442f66799a21a49991014c05266d43db38f84e653d438f8afa31247442df0b796ca5c186ae5bc42df0b796be5b442df1a486c65bd416f4fe816e0e8403b3ce803a03786ca1b197220e382de66f43bf7149b561aa99e905bc6ca1ac816d0e8d7562ce438f5c89ed267a99f600486c67e299b90dadf0e81982850b7c5165fd4283167855509dd54a3ff419f09d82821a5819e67842835d2987d09dd04a14685321a598a1099cf8e09d8696099427772d98ce1459c61099d04a67c41e36129cb614e98cd05bce3a72a40df1a6952100ec47a62f9b8d009c0668a4401700c816e00980160998fb9005c16e00c8f8a05b8032005904e0a880de42d906a7dc80261ef803a39d8276427403b00c816e037a35e42d401700c816e03790b60098ae60f5803a00583e28aa8f5629a8f8a0a080ba0008ad23ee83b6868999e66487aa1a48f9d037c16e00c80de0b78fba17981e10b7c16e00c826600940df00c816e00980de099c0023e240df00c816e3ee80de413a1ba41a416f35f802700c836a005803a05b828200d83d60f8802601b934a3d0416f009806e00d80de3df80261d0806e0f5803a00583e235d8fa2364828e400402700c90aa00d816e3e282660098fba41a82de037904d0b7c7be0c587fe)) (q (ReplayFast.packedGroup 6 0x10f833a26293d9053c52606c814d10fc33a44e441f11b842d0f7cb9e0f7852a107443b6d598821539c6910bd7e65f8851e5fb441f147985d106c036353440f4228af10fdc40e0fd854214a843e3439c31103c4aa1be85161c59c890fdc3f6629851262043f70fd8d0e0fec51262c43f734398950fcd882147984d0f8c5267b984510f7c5f262541b306c82e10f6c3fa47d43c74faa06e4f843570f783550e9c3e23258041095c9da09543932d791e24578182467438f34e93650d8d65601b93d1099c0024ca419f350819e2d285ee14c851a099852624e419f0e38c220d885ee14c8b86146819d0e3cc22160852639743674f0800259b43633508582003845217b8f8d0a9c0360ed82a50d5cb9a0e9432f1da874e0c7d5ee00093810b0d1d20009129081c4fe0f641e7195816105fc06e1ea86f603b8f19036c0da0c740e30ad81e601b9081036ca9e03982b20818cb233082c23bc80360eea03a0ac8ce62a780da05f8305036c2b21918ef207380e205298c21cf80da43886050b0e03a3399f7e05fdea260198c205f4207897907a0c141cf087820a42e40e703981ce0b0820680e82e73f68a1281f42c30cb8ef202e81ce03986463308286098d9ae31a99b1081c1ce03986463bc82061408b8609883ce0f18016330956a0c88a19098c82609842a70cb933e66b99b231c9999098ccc20cb933e66b8c866664207039820633082c1081c0e605481ce00580363bc8a9e03a82a615d82061b589c609888f6426815e0918ac90a9d51e04382a65dc88e9098c0e605480361e785e9073c0e607384c2098838e0be42632f981ce10580362f591e6039858e19182620b0815227ca2b5098c2e60058c960988bf60d941cf03986463bc83620739eca0d541cf0738d1e7e59f3610343630398ef20d8838e0bea1160a482d50e3c2e62f58d1e2f78016330839e55a83650d8cbe60d882861e788d10d9de0a84343633bc80e6191835781b832e4cf833766c8c7a666432f00d806e0338d7e4c442e734680e62738ac256182e60a196b65ac86965a642e728c8a3a7e582e677442c30a18151039c64600d8ef20ed83ba2a784160c78dce03989ce426a0265b7807e42e9dda86d40e73bc80360ee83b62a7831e373832e33983362f982b23398a9e00581ce32c8cc20b0956a039433700d9bea0ed432f3bc80360eda03a0c7cef22cc430b1c7a3150bfc32e0a142d700d83ba054420700d838e03382060b442b74bc80ce4ca422f82e9fce107421b37e8e0608699ce6f886ca6ed421b0869a3a1b19a25086c6c21b69d6d081c99a263915507ec0ce4ef41e700d93fe03394f106bc1ae597898a47441af2668982472419710b806e12741932da8c960058b9a062c492010412764599361aa9969033cd7e03340e72e882627818895033c18a039881e843819200d81260bd8ce60c7834201b801618780ce48582b22a7915a80e83622018baa32f8cb206383ba0c2849232493da1ce83060cd98064f38df610e418b35d8189064c03641d418b01b80364fa40e700d8d7e039412701b803606281264faa1ba4ea412706282a21bc834201b881e35e93ae52b8dea7f4812687e418b6bd86f20d0904105ae10e3108c46063a05d053cb4a24e412b3ea83fe34940fb05e8d6103cd61e039c06e4ea40570e19f85001c0560018ae602fc046021c5ca006405701585021e0405701583f200183d619180860798386000a0961fb80be7308c7a758408702189ea01583f60fc83d63568816417867e0398192062836600e857a276825a302835627b828636a8cc9039c0564178ca21e0913602189ea205867e191856e00183d6053822e0e1835e03c893e08c80e6042879e09640f3000897635f92068bb812a2458e8d02fc0be481874a4e0405700180020158816653905e41e8e0a10690661168d7e4ca4057021864615b8e0a24e8ac22b18ec633b8d61001c19600d808627aa0960bd80068d79af6011867e15a864615b85024178ca2015814e08b83860d784b209680f20f5820503cc23226e9e5624e8ac23b18b9a2ec845a137924e53e933239f94f1015c1960018046140808627aa09619f9af600d83d6064818a793836637084b2096803a01a83f203e8562419845a01b94f1001c08627a81960f580060e182aa7d9804615b850241780562e18cca08b8c0a2738a8644182fd001c196825808603d800603c816a3128b9a011864614084cd03cc046191856e1408e6a1334007065a09603d80360bd808627a907606d834226e81ae07e8046191856e140913641782d60538b8633280f2273822e088847a086835e3b18b8e2ec8006135861508bc3d60ad822e081c0e641e41fb793820607e84d611686160e4849911ec7a21fe961d065e3621e0801a11ea29e4ef408723d89a606585660c9808512cc28601fa2f2245449f12793da25e93cd127c98e26093c5056c646164414f0568326053416b0628192304808739683d600e816a0218931073c1ce7b144772738cc22a09f5e) (ReplayFast.packedGroup 6 0x5a9de27ce80a20d784963b140a333780ae778407f6d4804603640576d4803a41e80563bc8646036807e19a828d01fc2aa6d4803a2a7806680980a277840576d4803a41e8056118859a3b982ee3b98d421164057058803b2a7805600e915a8198d267d78cda0c184be19f8f5d00ec05601f81e209f8046039864603f810e84882c62a780160638cbe32c8282096803a0c989061198c1e0a383220a4428f1378ee50a0ca9e19f9e9e5618ce624084a109fc07e015827d078c07e01581e209fdede0aa804603941e32a78cde10b407f015807e20d94260f3407f00c8ef20158a9e0678d4245b83020be9e5a07880fe10240576d480562a78cc2350827e13980563308a9e09f8d420b1801606388fa24e80825c340570b180160158a360a382ba3468cc206384da01f82810aec05633682c600582b90a3c05633682c600580fe0ae8a360058cc206382830a0828d015d1aa2a78d2a1e782c600588d20638056880909a0a0c2465d040572a78d2a35091aa1e7803601581028ad405746a8a9e34a879e2348d4200d828245b804603680568ad42836018a9e82a9f86039819e39e426f28d80167c4833d03ecc2603e404332e8cc60104267126994a14a9959092c3fa611986508bc22e092854214a9a81092e24e6ab422f869982101ac06a157405f693805e6b841fb00d81fa0b441f30339491072c03612c40d703982fe03541af0e084820b3418b00d8b9504ec24a1089ead023d97620582be023407b01e93ae0258d724ea407b04e82724ea94aa4df8d9201e818a00c8dd244992fe2668e464d8418b04e8d9201e82724ea94aa178867e4df92020a1826e1d29a2268386a68008dd24bf413b09c93aa52a937e3e0816211d807a3748cde2948ace4bf936240f939e2638e46449803208b9201042c9ce8ac4027191802635140ef0998d9e000841103ac0361ea878a02640cb032831a03b40cb07c9301026cd724ef4027062835642684f61639eca2da86463bc9f3a04e809a8d58aca7719eee12780ca04284c61ca802608589ae3269dfe33c80f60ea8c7a6bb40cb00d83ba23d891206b86d5026c18a0d5909a04e801601c82822daa0967ce84f616386463bc803615c9dc67bb849e03281ca0db809a0fb8c4254ca035026c0721639eca3bc801613880ea8bc809a122835a0e387ee348995d032c0ca042940a39e435706286460d584e72b1824655c435706283567ce84f22da86460059dc6009836e2da80161388c4225590d62b244e33b189ea2738cc9009c49e1308016009a0268018ec60db44c32908a3e28c888a3b08d5d0d5c64642e8b6a052968e8ac8ac902bcd5e0d5814a02b418b41784e23819f3a0628b6a3bc8bee771841613082d613382aa78044e333c8b6a0628ef2357a0967ce8bee06484160b5418b2da80161388c9619f9f3a062a1b5138cee619184df31e8d6d133c0360f0815112cd2ca03392350c0c3020ac9195116cab260085fd035c036035415f04e815d0bade020c088ca0ba415f11690b903ac016091835e8bc80ea05744ab3d79346141449f2a68a7e0a1449742685a9122c06e00d83660c7800203c941656d41e30788ee511ec0360ed805111ad3e601b966909fd6de005858e17f821209f44134e084124d941b305290e106bc1b201b81ad078c1e235b848a612854a1a59df1078c53a14f98de1a481e1116c146786443b000806e51d95f20598c4d0f7d4f201b93310b1ca9e0d242c301b80b9034c2c60b0912a09c91d680c80d10b1c2c229e82c63e482250b1c2c682591a50b1c2c60b086f2089803644a91b654684ad034c2260349f7645482c208984ae3288f0e3ab9e2625691a6825919246d9a5645443d712784790e8c5c233243930e88a450dec37a1d8876a1d094d90dec4e653d874e534433b0ee826709994f10b3c46a125975d059c16651094761ff95f1080c03608080962bf821216e41675109621025dd1e3bc827200d809628a8cea33ba36610685da80f8d022fa85560f783d617540977478ef209c80363538d62357855680fa36689b816620c8afe268892602582ce116833a60d42cf0b38ef23d2833b34383390b3cef20e4992614a991d059c27200d8d4e80fa26e8d98d5e3bc855652a9d2e747843a0de82ce05985f5126d7ea5fb85125f9437b0de813311381327ac443b3bc801e3c0997613582ce113813a47d442f1308d3109cc27210642930a48d310e7cfc632185bd09cc0162a38cde34c8cfe8439f3a301839d089c42e3c8843a4448226443827243b443b10e90fe43d84e237490f252a9a1e43e443b3bc842f440806e43b43f308a85b90f7c3de06a83f210783921be8d0e28243f306a83a2343839210b852a12a43a30fc852a10e416f05b93fa0e8849a1459cba1a59cd1126c16e12698e112ac54e64b449f61885161509c81126c16e2ce8696634447b618851262343fb62583fa63c43eb35083e911bdc863bf9cdd116c3925f743f30fc98d510fc8ae22999050cedada6a2852a60a41b3))) (q (q (ReplayFast.packedGroup 6 0x33e803a00d804635f831218783c6499999900bc0266bd87de00c9fee00d83b6023a06e00b8d7e011c03200e80ba0cd402f00d87aa07e82d207281860144027008804613e9fee00d87aa15c802e0158d462e18cba009805e174836659b8e36598947604a8ad22b692ce022840657c816687e844619d94ae21382a21e38cce3798dea37b8ab634f8e527f48d361e6871a251823e250405f7fb803600880563518b8632e8026328857200b83e61ea8062825800201794a60cb818a587965e33487fa30f86e238a94a23938e9a1c287120c3879a2858ab61778951018c0367fb8d46328857200883e61ea8062019874e35c818a58794721b88862867406700d8d720bd4063015803615c802e02285e635c803651c803e072405f00d8572825831d015c03615c802e0489fee01780562968caa1bd817e825a22d017c02e00d87aa0d9966e38d8a522f88f19015c0220f987aa1d386ed014c03607c9665010c19e351403b50180220118501009c01e0058026066817a357402f00d807d009cc420e640230088052417402301486460078022009841601040270148ef200d803a0088026191801e3a0802e01781ce015405f06b80cd015c02e00d805200e8ef23a08026261402f00e80523bc80363a085720098ca210d8cf235880620c2809e02d805600b807200d805200e80223bc857282580ca00983b608a808a79280ea601836259b898e37e402f82580360818772022966e00b85d23908469015c0520088646007804315b90b9008c0560108022014803a3288ef200d83ba15c805e38182d6097806635c80f20bda1ba0b4406700d87aa59b843a00b405f00d8572032918202280ea59b802e174846a08e86f5015c05200e80261918ef28258e06825803615c831e0d9874e02680020628dfd010c022014803a01780d6825806638180523bca0960de802600d843611c80ce0bb8e0203b806e1fb85620108d7a30080564de40d7014803a01780223bc80360ee80670148026401898610d808a86d977e2ff83b1017cef200d8e81010dbb270384567574023035805200e80261918ef200d83c215c80de00884d201084ce381830a1c98d61010c72a27380164d189ee5029efe1de804286da0968d59e09008c0523bc864600e802600d83c215c80de27780d6111802201989ee5aa89f209ea2f2090889a01780f633c84c272c40230148ef2191803a00980360f0857203789ce13383ca2fd8e0600880120948cf286d81127d08a7e3b040df0a1933e09840d700e80523bc8206009864600d83c26ba8c6a6bb40cf0e080ce21a9769033c4862d040736ba81065d3405700783be04985de380403b01c80523bca10e337803201580ce381819200ea09610580d5033c0523bc80321918d6e1338152105822a00e8c76086407300c80521918ef200790ba8438cc2015807215b84cd01cc6463bc8e06064a0960a94053033801e011916e551804645b80520398072351892a04e84b609180dd039c0ce011916e16940df033801e35180de0b79eb1033d40601140a300d966e00c92c9023c056351402f4c580ce4f0401f00b803203f913613c8036028801e02384ca11c837603f8ef2023913600784f2028802e03982aa0dc84ca0e1803611c833a35e83dd023c01e0518b0a04380a203f913613c808e11c8141023c01e02880fe44d84f2132401f0518b0a0438b1202880e650480161ca9dda007800e82c96de110977e0238cf20408735051c14603f905d051c0fe0399dda00b803244d864613c810a057414300b803203f8ef21ea85c60ad80ce0c594f61cc94ed040c02e03f913613c8ef213684ca040871e0b5410f0398c1603f8646005804235140e700b803203f913600980fe19184f20e740a303f802e00c9136009402f03f802e825913604380e68438cbe06c8a22028410f03f814a00ba09644d864613c8ef203d80260e790e25ba970231c96fd00bc02e4d1a356043402f050803603f8ef20ed913611e83ca2fd802e043414300d80fe3bc83b644d815104ac976260a072598410f1c09dda87440ff0fa80fe149855205080460438e66114859e051883684e8936422a22204a81e6123412b2c3886e2339ef209b8d31043c52e09d8f5e14982f211440ff5e28045039c0328438c16141802e19e84a9038c41a15580e27048036039892615185ee35540e770480e20258289038c0e20259d720fc9c11038c03617880162a383da071834a17540db14982d902bca7a00d887a17385fa16e91f501fce8e4ef40635df8d5d015c032209403b00c803600e88363c4403b015803a00c8eee0544057825803a3398032015836a0588479015c0323288c966bd882a1c880620388cb232f909201185021c389863478ba20e98492181403b04a850100cc03a058807e015803a6d480320aa8a9e3818ce680e8c967a890920ba81a5015c0326d481ea0e182e500cc05600c8dc201f405700e816200e866a00e80362a7805654e9b528978d4201f9f8632f80168439af6) (ReplayFast.packedGroup 6 0x6881900bc01a1e1402b006808201b802e48680b200a80424de809e03b9dea32880260009316024913e26ca0c63ac8469024c61e06d8996024409f006808201b937a1f985d1024c01a0d087f605d83ae0f489aa030802500bc0b22a4802a340804100ac08201b937a027802a00b87f6060898230f90360d4834e2aa8a162aea09d00ac01a00a808201b937a02789b6024402b020806e4de809e036a212486829a00a80ad036c01a02783421e1409f02c808201b80da4c54083006809e47580f202094760d989c20004083006808201095ba30f801a020804256e81824f080f225d809e475811e00b89c2024411f0c58ad240d83462838a163c98ae903cc01a020804202791d656e93c202c8af22bf9ffa28a83960099476221831625ea1f5020c01a02791d602c89b202093c203c947688492ce26c88f63cf8af2289896e05c81ee80389320938de5020c01a11a801a02791d602092ce0b293c217487be0074083006808203c947656e93c2047802e2b48f06174411f006809e47589b283140830068122047897602791d64f0a21283192ce11a826a25da0c63208c8e23d8f3e2bc8b2e2898c4625b81fe07b887624ca09a2fa808268041230478026263802d047c0b2006809e7fe91d503cc01a02791d63068365027c0b2006809e0369475027c01a56e809e010a03e024c02602485d1027c01a06d809e13b80db80f800102be03e009409f0278f3e010409f00681b656e8af60a5931a0098c3e36692cd010c01a4f7806e598402f006811d00ac04219c400302c801a009827282584ae80c8ca2000802e00a809e57c92ce4f0829e3c3826a3af8d96230a362034409f8d8801a09c841a89b804611285ba005952a04c402f0068165000c002825806e09c802e1daa26e04887ae02780ae19d81f5000c00235d802d000c01a03680d24e680028d880f1036c026006939a00080f209ca09612b85d25748ca280c92aa86c8d962f08f0a345402f01b802600b80da4faa09680c9396486937a04ba36244f412f00685d2186837e1ec8045036c01a09c816203c402f2b980b1009c01a009836209c80b1009cd76006802e4af802604b8fe202c40c726f80da056402f006961200693b20c680b21ef802e5939b9a32884ad00bc01a009812e21e80b1009c01a009946602c93b209c836282584ae00ea0325788ca24af875e0a7a08a00b964d009c026031416700e802f00b8645031c01a031964e02c834206d8425031c01a05981764ec8ad600992be297a00e09a833237a80c67f186be815402702c8a9200693b20d081b602c801a00e80461768025059c01a56a40df026806622980dd058c7ae007415f006819502fc01a0ed8155013cd5e06f8b4a01340b3011801a02f409715f8015006c096006400700180b1055c00608b41530019061052c00610741470018249050c00611b413b00183d504cc0060fd412b00181c1049c00617d4123001a1c5045c006045411b00181c5044c0068e1410f00185b5041c006555410300191f503fc0065a440f700198fd03bc00635240eb00198e9039c00672040df0019cd9035c00661440cf0019bc9032c00660240bb00198c502dc0065bb40af0019d05028c006762409f0019d51026c006737408f00198ed022c0065c740870019bcd01fc0065f4407b001975101cc00662a406700197a9018c00664e405f0019c69015c0065e5405300198d5006c00600640233098e66005c0060058096006c04600685861ee8079005c006011805247d8546249805600580be00180e288480f660340170018016014854647d8926011878600840570058052015800647d804604c8545015c006014854630b91f6249804601580e212b9ffe83189ca17281ee3328a26017405702f8045005c0060118052113854647d9eb21728c260058c2e05e89260158afe00740570d78d61014c00601480860114053001805201180e208085ba3f880f60e44053001805201180562728085015c0060118052015901216c40570018a260118052005805617585ca01980620808019019c1fe017c00633ca09635886060068c8a27a405728b805e01580461e980522c887f210a85a22059e9e095806208783b6134a03e89b40630018589017c00601187a6014801635382ae3098d4a347818e10a84d2083821e162405700180461e980527da8085014c5ba011404b2c28b220e840470018781010e0fa8b0403b0018d4d00dc8a623c804900cc006831801900bc006353855602b40270018d4e340800601b85ba30381aa155849a099815618490dd008c3ba0018535007c01a001c03a00880063bc819e00794aa009802e156850e05b402f00e802200180423bc402700e80220018ef2067952a35140070099af61f7803233e80220f980361ea802e825a35e001806e0b0800242990ae02895ee58790765998d82062874a0c68ad6297a19a3c786de32b8ca638a94a239389e213a8119001c02e0099fee023a10e00c802200d804600183c1011c032)) (q (ReplayFast.packedGroup 5 0x23980260028512007857e5e788a222b9799007c006004800a14488e6009857e7289c9e22997a1002c8e6009801e00a800a5ec402b22888ae5eb401f239801e009400f00e801200f80b27fe803202c89be0098012704a0c600a9e562f0800d00cc0b200e80120068222704802a1558131003c0060038542007dcf600797b5003c00e10f9729007c8a673c401300e801280f80b1004c092004801b7ff80b1004c0720058dc6024822a08483fe00980122d28006006800e14a979d006c0a2642852a7284013024803a00689760078ac602c9ffe8d8a0c6084a09a18a80120ca401f25d801e23d840e02c401f00680ee30989760579c122bc840e007a0c628a88fe013806d007cb027ac401b02c8976834400f640972664288e6010400b73b88aa73d4007002801a003801e0e280ae001401f0078015006c05200c807a012803601881ba006800a019805200c807a012803601881ba006800e0338086229808100dc036007c05600380c60074037014852200c803611f805d00dc05200c807a012814a06e801a148800e0398b62016800a00d810608a811101ec03a002902a014804a02481fe044405301280d601486c61b0869203d80ca7b280b9012c00e0028056012800612e801e70484a500cc05601c812a054800e0028032117800501cc55600e406708a9ffe007403308a8079003c03a24780322de8066795887e003806f0b88015019c06e015c092002c00a00e892a007805600e8096002405700e800a249800a00e872e00180562f68bd689b4057001803a2bc8a8a2a38be9002c03a01c80660028236015807e0228396007408b0409e56180a0c602f40570028066015808301b8025015c1420378082229808a1458055020c0ea14580e501fc06e0024073012800901bdffa0074067002859608c804b26f801d002c01a0458072165801a045806601b8072012890e00789b626881020558aee01f8b7e2b2813e0d681a216b80a600280aa10084d6346a12501fc4ae0074073006811a01983e201bc0b607480fd019c632019404b012806e02681d601c406f07781d2023404b019807e0768089001c8e60018025010c8aa009403f1558101006c0b2034801a00b804286d84ae1068b7602780c21f78cf209c802a01b8082042803e0898a920ac804a8818ec9010c0d202c801a027804203040d302c827235d8029030c41a12b8b7603e401b00680d102bc01a0a2409f0068f2d024c01a16e4083006915101bc01a44a4043) (ReplayFast.packedGroup 2 0x4600e800201a8021000c006000859e0054007004800200f810d000c00a0008136053800302c80e2004800e02c800610c811a80f8026000891e04e88aa89b8145000c0b280f800a000802d003c076049400b00280b27fe80e289b400b00e800e24a801a003820a001821600e8012))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  intro h16 h26 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26476 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [21,26] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z932,(zp true [14,19,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1586,(zp false [5,9,24] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z184,(zp true [7,11,31] [] 0 0 (by decide)),Z184,Z184⟩,⟨(R Z1093 u93 93),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u64 Z3063 64),(zp false [23,53,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z388,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z388,Z388⟩,⟨Z1173,(zp true [26,38,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨(R Z2206 u110 110),(zp false [9,23,51] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1371,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1371,Z1371⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),(zp true [14,26,31] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1675 u128 128),(zp false [5,17,20] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u127 Z2827 127),(zp false [20,23,39] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,14,19] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1109,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1109,Z1109⟩,⟨Z2017,(zp false [6,17,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z3202 126),(zp false [24,33,54] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1221 56),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z724,Z724⟩,⟨(R u26 Z1414 26),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk113.1.1.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1004,(zp true [14,35,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1784,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1784,Z1784⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [20,29,33] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z320,(zp true [7,21,41] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1132,(zp true [21,41,59] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨(R u56 Z2057 56),(zp false [6,29,51] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R (R Z3287 u62 62) u63 63) 64),(zp false [29,33,39] [] 0 0 (by decide)),(R u64 (R (R Z3287 u62 62) u63 63) 64),(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1304 u90 90),(zp true [38,41,59] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1432,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1432,Z1432⟩,⟨bk113.2.1.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93)⟩⟩,⟨⟨⟨Z159,(zp true [35,41] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1034,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1034,Z1034⟩,⟨Z1863,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1863,Z1863⟩,⟨(R u126 Z2984 126),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z357,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z357,Z357⟩,⟨Z1151,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1151,Z1151⟩,⟨Z2093,(zp false [9,17,24] [] 0 0 (by decide)),Z2093,Z2093⟩,(zb 11 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1321 26),(zp false [17,23] [40] 1 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1527,Z1527⟩,⟨(R u56 Z2645 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zp true [14,38] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z941,(zp true [14,21,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u127 Z1608 127),(zp false [5,9,57] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z189,(zp true [7,11,59] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1097,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1097,Z1097⟩,⟨(R u102 Z1973 102),(zp false [6,9,24] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u64 Z3071 64),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z393,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z393,Z393⟩,⟨(R u56 Z1205 56),(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 19 2 (by decide))⟩,⟨⟨Z618,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1383,(zp false [3,5,17] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z992,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,17,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z247,(zp true [7,14,31] [] 0 0 (by decide)),Z247,Z247⟩,⟨Z1113,(zp true [21,31,35] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2022,(zp false [6,20,29] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,19,59] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1241,(zp true [31,35,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1418,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1418,Z1418⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1008,(zp true [14,41,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2863 56),(zp false [20,29,54] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z331,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z331,Z331⟩,⟨Z1136,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1136,Z1136⟩,⟨Z2067,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2067,Z2067⟩,⟨Z3327,(zp false [29,51,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1309 26),(zp false [5,29] [40] 1 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 35 3 (by decide))⟩,⟨⟨Z811,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨Z1471,(zp false [3,20,23] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(zp true [41,47] [16] 1 0 (by decide)),Z164,Z164⟩,⟨(R Z1039 u92 92),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,(zp false [5,24,57] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z365,(zp true [7,31,47] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1156,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z586 u16 16),(zp true [11,35,41] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1325 26),(zp false [17,57] [40] 1 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1536 26),(zp false [3,29,39] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨Z2652,(zp false [17,29,51] [] 0 0 (by decide)),Z2652,Z2652⟩,(zp true [19,21] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [21,59] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z960,(zp true [14,21,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u64 Z1638 64),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2734,(zp false [18,29,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z193,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z193,Z193⟩,⟨Z1101,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1101,Z1101⟩,⟨(R u102 Z1982 102),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z3099 u128 128),(zp false [24,29,57] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z397,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z397,Z397⟩,⟨(R u56 Z1211 56),(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 22 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1398,(zp false [3,5,33] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zp true [7,11] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [26,59] [16] 1 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z996,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z996,Z996⟩,⟨(R Z1754 u38 38),(zp false [5,17,53] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u102 Z286 102),(zp true [7,19,21] [] 0 0 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1124,(zp true [21,31,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z2038,(zp false [6,23,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z465 26),(zp true [11,21,31] [] 0 0 (by decide)),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [31,38,59] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨Z756,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),Z756,Z756⟩,⟨(R u26 Z1424 26),(zp false [3,17,20] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1018,(zp true [19,21,26] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1849,(zp false [5,23,24] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2946,(zp false [20,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z348,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z348,Z348⟩,⟨Z1142,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),Z1142,Z1142⟩,⟨(R u102 Z2077 102),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(zb 6 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,26,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1313 26),(zp false [9,24] [40] 1 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨Z821,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),Z821,Z821⟩,⟨Z1489,(zp false [3,20,51] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z172,(zp true [47,59] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1044,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),Z1044,Z1044⟩,⟨Z1885,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1885,Z1885⟩,⟨bk107.2.2.2.1.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [7,38,59] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1161,(zp true [26,31,35] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2175,(zp false [9,20,23] [] 0 0 (by decide)),Z2175,Z2175⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [11,38,59] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1329 26),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1573,(zp false [5,6,17] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2670,(zp false [17,39,57] [] 0 0 (by decide)),Z2670,Z2670⟩,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z983 u87 87),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1659,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1659,Z1659⟩,⟨(R u126 Z2778 126),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1105,(zp true [21,26,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [6,17,23] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [24,30,53] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z402,(zp true [11,14,41] [] 0 0 (by decide)),Z402,Z402⟩,⟨(R u56 Z1217 56),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1408 u92 92),(zp false [3,6,29] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zp true [7,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1000,(zp true [14,31,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u102 Z1770 102),(zp false [5,18,29] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u56 Z2853 56),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z300,(zp true [7,21,26] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1128,(zp true [21,38,41] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R Z2048 u111 111),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u26 Z476 26),(zp true [11,21,47] [] 0 0 (by decide)),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1254,(zp true [35,38,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u26 Z1428 26),(zp false [3,17,33] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1025,(zp true [19,21,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1858,(zp false [5,23,51] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u126 Z2973 126),(zp false [23,24,30] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [7,26,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1146,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1146,Z1146⟩,⟨Z2084,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,(zb 7 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1317 26),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1521,(zp false [3,23,39] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨Z178,(zp true [7,11,14] [] 0 0 (by decide)),Z178,Z178⟩,⟨Z1078,(zp true [19,31,47] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨Z1889,(zp false [5,29,51] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [23,33,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z382,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨Z1166,(zp true [26,31,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2201,(zp false [9,20,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(zb 14 4 (by decide))⟩,⟨⟨Z606,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z606,Z606⟩,⟨Z1360,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1360,Z1360⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,(zb 51 1 (by decide))⟩,⟨⟨Z921,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z921,Z921⟩,⟨Z1578,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1578,Z1578⟩,⟨(R Z2677 u120 120),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zp true [19,47] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1589,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1589,Z1589⟩,⟨bk113.2.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z185,(zp true [7,11,38] [] 0 0 (by decide)),Z185,Z185⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk109.1.2.1.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u64 Z3065 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z389,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z389,Z389⟩,⟨Z1201,(zp true [26,41,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,23,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1372,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1372,Z1372⟩,⟨(R u49 Z2505 49),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z35,Z35⟩,⟨Z989,(zp true [14,26,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [5,17,23] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u127 Z2830 127),(zp false [20,23,51] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1110,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1110,Z1110⟩,⟨Z2018,(zp false [6,18,29] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(zp false [24,51,53] [] 0 0 (by decide)),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1222,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z1222,Z1222⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 Z1415 26),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2521 113),(zp false [17,18,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1005,(zp true [14,38,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [20,29,39] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z321,(zp true [7,21,59] [] 0 0 (by decide)),Z321,Z321⟩,⟨Z1133,(zp true [21,47,59] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z2058,(zp false [6,29,54] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z3317,(zp false [29,33,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1305 u90 90) u93 93),(zp true [38,47,59] [] 0 0 (by decide)),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 35 0 (by decide))⟩,⟨⟨Z808,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1433,(zp false [3,18,29] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93)⟩⟩,⟨⟨⟨Z160,(zp true [38,41] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R Z1036 u92 92),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1869,(zp false [5,24,29] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u126 Z2989 126),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z359,(zp true [7,31,35] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1152,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1152,Z1152⟩,⟨(R Z2100 u120 120),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zb 11 3 (by decide))⟩,⟨⟨Z565,(zp true [11,31,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u26 Z1322 26),(zp false [17,24] [40] 1 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 42 2 (by decide))⟩,⟨⟨Z830,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z830,Z830⟩,⟨(R u26 Z1530 26),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u56 Z2646 56),(zp false [17,29,30] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [21,47] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z953,(zp true [14,21,35] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R u127 Z1617 127),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z190,Z190⟩,⟨Z1098,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1098,Z1098⟩,⟨(R u102 Z1975 102),(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3076,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨Z394,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨(R u56 Z1208 56),(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1385,(zp false [3,5,20] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z993,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,17,33] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2844 56),(zp false [20,24,29] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z261,(zp true [7,14,35] [] 0 0 (by decide)),Z261,Z261⟩,⟨Z1114,(zp true [21,31,38] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2025,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1244,(zp true [31,35,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 28 4 (by decide))⟩,⟨⟨Z750,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1419,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1419,Z1419⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [31,38] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1009,(zp true [14,41,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1833,(zp false [5,20,51] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z333,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z333,Z333⟩,⟨Z1137,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1137,Z1137⟩,⟨(R u56 Z2068 56),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3339,(zp false [39,51,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z512,(zp true [11,26,31] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1310 26),(zp false [6,9] [40] 1 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨Z812,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1477,(zp false [3,20,29] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z165,(zp true [41,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R Z1040 u92 92),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1880,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1880,Z1880⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,29,30] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z366,(zp true [7,31,59] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1158,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,17,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [11,35,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1326 26),(zp false [18,23] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u126 Z1560 126),(zp false [3,29,51] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨Z2663,(zp false [17,29,53] [] 0 0 (by decide)),Z2663,Z2663⟩,(zp true [19,21] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z970,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨(R Z1646 u16 16),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u126 (R u102 Z2768 102) 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(zp true [21,26,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u102 Z1985 102),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [24,30,33] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z398,(zp true [11,14,26] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R u56 Z1214 56),(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 23 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1401,(zp false [3,5,39] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zp true [7,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z997,(zp true [14,31,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1755,(zp false [5,17,54] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [20,24,57] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u102 Z289 102),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,(zp true [21,35,41] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2041,(zp false [6,23,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),(zp true [11,21,35] [] 0 0 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨Z758,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z758,Z758⟩,⟨(R u26 Z1425 26),(zp false [3,17,23] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zp true [11,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [31,47] [16] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1019,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1019,Z1019⟩,⟨Z1850,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z1850,Z1850⟩,⟨(R u26 Z2956 26),(zp false [20,51,54] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [7,26,31] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1143,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1143,Z1143⟩,⟨(R u102 Z2079 102),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(zb 7 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,26,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1314 26),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 38 3 (by decide))⟩,⟨⟨Z822,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z822,Z822⟩,⟨Z1490,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z1490,Z1490⟩,⟨bk113.2.1.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z173,(zp true [47,59] [32] 0 0 (by decide)),Z173,Z173⟩,⟨Z1056,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z1056,Z1056⟩,⟨Z1886,(zp false [5,29,30] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [7,41,47] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1162,(zp true [26,31,38] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2177,(zp false [9,20,24] [] 0 0 (by decide)),Z2177,Z2177⟩,(zb 14 1 (by decide))⟩,⟨⟨Z593,(zp true [11,41,47] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u26 Z1330 26),(zp false [23,24] [40] 1 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2435,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z2435,Z2435⟩,(m.conC 10 (by decide))⟩,⟨⟨Z883,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1574,(zp false [5,6,20] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2674,(zp false [18,20,24] [] 0 0 (by decide)),Z2674,Z2674⟩,(zp true [19,31] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z984 u87 87),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1665,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1665,Z1665⟩,⟨(R u126 (R u102 Z2780 102) 126),(zp false [20,23,29] [] 0 0 (by decide)),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1106,(zp true [21,26,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R (R u102 Z1993 102) u110 110),(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [24,33,39] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z405,(zp true [11,14,47] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1218,(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),Z1218,Z1218⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1409 u92 92),(zp false [3,9,17] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zp true [7,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1001,(zp true [14,31,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1772,(zp false [5,18,53] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z308,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Z308,Z308⟩,⟨Z1129,(zp true [21,38,47] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2049,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [11,21,59] [] 0 0 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1255 26),(zp true [35,41,59] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u26 Z1429 26),(zp false [3,17,51] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [31,59] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1027,(zp true [19,21,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1859,(zp false [5,23,53] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2975,(zp false [23,24,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z353,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z353,Z353⟩,⟨Z1147,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1147,Z1147⟩,⟨(R u102 Z2086 102),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(zb 7 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1318 26),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1522,(zp false [3,23,51] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93)⟩⟩,⟨⟨⟨Z179,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z179,Z179⟩,⟨(R (R Z1089 u87 87) u93 93),(zp true [19,31,59] [] 0 0 (by decide)),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [5,29,53] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z383,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z383,Z383⟩,⟨Z1167,(zp true [26,35,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z2202 u110 110),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z609,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1361,(zp false [24,57] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨(R (R Z2483 u110 110) u111 111),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(zb 51 4 (by decide))⟩,⟨⟨Z922,(zp true [14,19,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1580,(zp false [5,9,17] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨Z2678,(zp false [18,23,29] [] 0 0 (by decide)),Z2678,Z2678⟩,(zp true [19,59] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [21,35] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z934 u90 90),(zp true [14,21,26] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1604,(zp false [5,9,29] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z186,(zp true [7,11,41] [] 0 0 (by decide)),Z186,Z186⟩,⟨Z1095,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1095,Z1095⟩,⟨(R u102 Z1970 102),(zp false [5,39,51] [] 0 0 (by decide)),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3067,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z390,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨Z1203,(zp true [26,41,59] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk43.2.1.1.1.1,(zp false [9,23,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1381,(zp false [39,51] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z990,(zp true [14,26,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R Z1677 u92 92) u128 128),(zp false [5,17,24] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,14,26] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1111,(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),Z1111,Z1111⟩,⟨Z2020,(zp false [6,20,23] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(zp false [24,51,57] [] 0 0 (by decide)),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,19,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1238,(zp true [31,35,38] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 26 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1416 26),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z87,Z87⟩,⟨Z1006,(zp true [14,38,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2859 56),(zp false [20,29,51] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z328,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z328,Z328⟩,⟨Z1134,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1134,Z1134⟩,⟨(R u56 Z2059 56),(zp false [6,30,51] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3322,(zp false [29,39,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1306 u93 93),(zp true [41,47,59] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z809,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1467,(zp false [3,18,51] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z161,(zp true [38,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1037 u92 92),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1873,(zp false [5,24,30] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2996 u90 90),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z360,(zp true [7,31,38] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1154,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1154,Z1154⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,17,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 11 5 (by decide))⟩,⟨⟨Z573,(zp true [11,31,47] [] 0 0 (by decide)),Z573,Z573⟩,⟨(R u26 Z1323 26),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1531 26),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u56 Z2647 56),(zp false [17,29,33] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zp true [14,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [21,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z954,(zp true [14,21,41] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z191,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1099,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1099,Z1099⟩,⟨(R u102 Z1979 102),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z3080,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z395,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1209,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1209,Z1209⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 20 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1386,(zp false [3,5,23] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z994,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,17,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [20,24,30] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u102 Z277 102),(zp true [7,14,41] [] 0 0 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1115,(zp true [21,31,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2028,(zp false [6,23,29] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u127 Z3255 127),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,(zp true [11,21,26] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1248 u87 87),(zp true [31,38,41] [] 0 0 (by decide)),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z752,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1421,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1421,Z1421⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1011,(zp true [14,47,59] [] 0 0 (by decide)),Z1011,Z1011⟩,⟨Z1837,(zp false [5,20,53] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z335,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z335,Z335⟩,⟨Z1138,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1138,Z1138⟩,⟨(R u56 Z2069 56),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3351,(zp false [51,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,26,38] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1311 26),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z813,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z813,Z813⟩,⟨Z1487,(zp false [3,20,33] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z166,(zp true [41,59] [32] 0 1 (by decide)),Z166,Z166⟩,⟨(R Z1041 u92 92),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1882,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z1882,Z1882⟩,⟨bk107.2.2.2.2.1.1,(zp false [23,29,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z369,(zp true [7,35,41] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1159,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zb 13 3 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [11,38,41] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1327 26),(zp false [18,29] [40] 1 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(zp false [3,29,53] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨Z2664,(zp false [17,29,54] [] 0 0 (by decide)),Z2664,Z2664⟩,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z971,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z971,Z971⟩,⟨Z1653,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1653,Z1653⟩,⟨(R u126 Z2769 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1103,(zp true [21,26,35] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u102 Z1988 102),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [24,30,39] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z399,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z399,Z399⟩,⟨Z1215,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z1215,Z1215⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 25 0 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1403,(zp false [3,5,51] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zp true [7,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z998,(zp true [14,31,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R Z1756 u38 38),(zp false [5,17,57] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u102 Z292 102),(zp true [7,19,31] [] 0 0 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1126,(zp true [21,35,47] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R Z2043 u111 111),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z472,(zp true [11,21,38] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [31,41,59] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 31 3 (by decide))⟩,⟨⟨Z764,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z764,Z764⟩,⟨(R u26 Z1426 26),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [31,47] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1021,(zp true [19,21,31] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1853,(zp false [5,23,29] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u26 Z2962 26),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [7,26,41] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1144,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1144,Z1144⟩,⟨Z2080,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,(zb 7 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1315 26),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 38 5 (by decide))⟩,⟨⟨Z823,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),Z823,Z823⟩,⟨Z1519,(zp false [3,23,29] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zp true [14,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [47,59] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1057,(zp true [19,31,38] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1887,(zp false [5,29,33] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [23,29,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨Z380,(zp true [7,41,59] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1163,(zp true [26,31,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2178,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(zb 14 2 (by decide))⟩,⟨⟨Z596,(zp true [11,41,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u26 Z1332 26),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R Z2457 u16 16),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 48 2 (by decide))⟩,⟨⟨(R u26 Z894 26),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1575,(zp false [5,6,23] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2675 u120 120),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zp true [19,31] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z985 u87 87),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2787,(zp false [20,23,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1107,(zp true [21,26,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R (R u102 Z1994 102) u110 110),(zp false [6,17,29] [] 0 0 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨bk45.2.2.1.2.2.2,(zp false [24,33,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z406,(zp true [11,14,59] [] 0 0 (by decide)),Z406,Z406⟩,⟨(R u56 Z1219 56),(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨bk107.1.2.2.1.1,(zp false [9,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1410 u92 92),(zp false [3,9,24] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zp true [7,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1002,(zp true [14,35,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u102 Z1774 102),(zp false [5,20,23] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z309,(zp true [7,21,31] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1130,(zp true [21,38,59] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨(R u56 Z2055 56),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 Z3283 64),(zp false [29,30,53] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z489,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z489,Z489⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [35,47,59] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z774 u111 111),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1430,(zp false [3,17,53] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk113.1.2.2.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(zp true [31,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1028,(zp true [19,21,59] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1860,(zp false [5,23,54] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R u126 Z2978 126),(zp false [23,24,57] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z354,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z354,Z354⟩,⟨Z1149,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1149,Z1149⟩,⟨(R u102 Z2088 102),(zp false [9,17,20] [] 0 0 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(zb 11 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1319 26),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨(R Z827 u78 78),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u26 Z1524 26),(zp false [3,24,29] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zp true [14,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [7,11,26] [] 0 0 (by decide)),Z180,Z180⟩,⟨(R (R Z1090 u87 87) u93 93),(zp true [19,41,47] [] 0 0 (by decide)),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [5,29,54] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z3052,(zp false [23,51,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z386,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z386,Z386⟩,⟨Z1169,(zp true [26,35,59] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨(R Z2203 u110 110),(zp false [9,23,24] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1362,Z1362⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,(zb 55 3 (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [14,19,38] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1583,(zp false [5,9,20] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R Z2679 u120 120),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [21,41] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z936,Z936⟩,⟨(R u127 Z1605 127),(zp false [5,9,53] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z187,(zp true [7,11,47] [] 0 0 (by decide)),Z187,Z187⟩,⟨Z1096,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨(R u102 Z1972 102),(zp false [5,53,54] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u64 Z3070 64),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z391,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z391,Z391⟩,⟨Z1204,(zp true [26,47,59] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1382,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1382,Z1382⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z991,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z991,Z991⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u56 Z2841 56),(zp false [20,23,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z244,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z244,Z244⟩,⟨Z1112,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1112,Z1112⟩,⟨Z2021,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [11,19,47] [] 0 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1239,(zp true [31,35,41] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2242,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2242,Z2242⟩,(zb 28 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1417 26),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [31,35] [16] 1 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1007,(zp true [14,38,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [20,29,53] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z330,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z330,Z330⟩,⟨Z1135,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1135,Z1135⟩,⟨(R u56 Z2066 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3325,(zp false [29,39,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1308 26),(zp false [3,51] [40] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨Z810,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨Z1468,(zp false [3,18,53] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2575,(zp false [17,23,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z163,(zp true [38,59] [32] 0 1 (by decide)),Z163,Z163⟩,⟨Z1038,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1038,Z1038⟩,⟨Z1875,(zp false [5,24,53] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2999,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z363,(zp true [7,31,41] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1155,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,17,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zb 13 0 (by decide))⟩,⟨⟨Z579,(zp true [11,31,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u26 Z1324 26),(zp false [17,29] [40] 1 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 42 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1533,(zp false [3,29,33] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨Z2648,(zp false [17,29,39] [] 0 0 (by decide)),Z2648,Z2648⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [21,59] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z959,(zp true [14,21,47] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1625,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1625,Z1625⟩,⟨(R Z2731 u125 125),(zp false [18,29,30] [] 0 0 (by decide)),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z192,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z192,Z192⟩,⟨Z1100,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1100,Z1100⟩,⟨(R u102 Z1981 102),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z3092,(zp false [24,29,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z396,(zp true [11,14,21] [] 0 0 (by decide)),Z396,Z396⟩,⟨(R u56 Z1210 56),(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u43 Z2225 43),(zp false [9,24,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 22 3 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1397,(zp false [3,5,29] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 63 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z995,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z995,Z995⟩,⟨Z1731,(zp false [5,17,51] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2847 56),(zp false [20,24,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u102 Z283 102),(zp true [7,14,59] [] 0 0 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1123,(zp true [21,31,47] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z2032,(zp false [6,23,30] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z459,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z459,Z459⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [31,38,47] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z753,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z753,Z753⟩,⟨Z1423,(zp false [3,17,18] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [31,41] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1016,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1016,Z1016⟩,⟨Z1841,(zp false [5,20,57] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2942 u125 125),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1140,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),Z1140,Z1140⟩,⟨(R u102 Z2076 102),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(zb 3 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,26,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1312 26),(zp false [9,20] [40] 1 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 38 1 (by decide))⟩,⟨⟨Z820,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z820,Z820⟩,⟨Z1488,(zp false [3,20,39] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk113.2.1.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z167,(zp true [47,59] [16] 0 0 (by decide)),Z167,Z167⟩,⟨Z1042,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1042,Z1042⟩,⟨Z1884,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1884,Z1884⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [23,29,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨Z372,(zp true [7,38,41] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1160,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1160,Z1160⟩,⟨Z2155,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [11,38,47] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1328 26),(zp false [20,24] [40] 1 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1572,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1572,Z1572⟩,⟨Z2669,(zp false [17,29,57] [] 0 0 (by decide)),Z2669,Z2669⟩,(zp true [19,26] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z982,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z982,Z982⟩,⟨Z1654,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1654,Z1654⟩,⟨(R u126 (R u102 Z2777 102) 126),(zp false [20,23,24] [] 0 0 (by decide)),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1104,(zp true [21,26,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R (R u102 Z1990 102) u110 110),(zp false [6,17,20] [] 0 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R Z3102 u92 92),(zp false [24,30,51] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z400,(zp true [11,14,31] [] 0 0 (by decide)),Z400,Z400⟩,⟨(R u56 Z1216 56),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1407 u92 92),(zp false [3,5,53] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zp true [7,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z999,(zp true [14,31,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u102 Z1768 102),(zp false [5,18,23] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u56 Z2852 56),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,(zp true [21,35,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R Z2044 u111 111),(zp false [6,24,51] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [11,21,41] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1253 u120 120),(zp true [31,47,59] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 31 4 (by decide))⟩,⟨⟨Z767,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z767,Z767⟩,⟨(R u26 Z1427 26),(zp false [3,17,29] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [31,47] [32] 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1022,(zp true [19,21,35] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1856,(zp false [5,23,33] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u26 Z2966 26),(zp false [23,24,29] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [7,26,47] [] 0 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1145,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1145,Z1145⟩,⟨Z2082,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,(zb 7 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1316 26),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 41 0 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u26 Z1520 26),(zp false [3,23,33] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zp true [14,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z176,Z176⟩,⟨Z1065,(zp true [19,31,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1888,(zp false [5,29,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [23,33,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z381,(zp true [7,47,59] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1164,(zp true [26,31,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2197,(zp false [9,20,29] [] 0 0 (by decide)),Z2197,Z2197⟩,(zb 14 3 (by decide))⟩,⟨⟨Z602,(zp true [11,47,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u26 Z1333 26),(zp false [23,29] [40] 1 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2479,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z2479,Z2479⟩,(zb 48 4 (by decide))⟩,⟨⟨Z906,(zp true [14,19,21] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1577,(zp false [5,6,29] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R Z2676 u120 120),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(zp true [19,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z986,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z986,Z986⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [5,17,18] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u56 Z2797 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1108,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1108,Z1108⟩,⟨(R (R u102 Z1995 102) u110 110),(zp false [6,17,51] [] 0 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨bk45.2.2.1.2.2.1,(zp false [24,33,53] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,19,21] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1220 56),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1411 u92 92),(zp false [3,9,29] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zp true [7,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1003,(zp true [14,35,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1781,(zp false [5,20,24] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2856 56),(zp false [20,29,30] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z310,(zp true [7,21,38] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1131,(zp true [21,41,47] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2056,(zp false [6,29,39] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z3284 56) 64),(zp false [29,30,54] [] 0 0 (by decide)),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z500,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z500,Z500⟩,⟨(R (R Z1302 u90 90) u93 93),(zp true [38,41,47] [] 0 0 (by decide)),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1431,(zp false [3,18,23] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z158,(zp true [35,38] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1031,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1031,Z1031⟩,⟨Z1862,(zp false [5,23,57] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u126 Z2983 126),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z356,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z356,Z356⟩,⟨Z1150,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1150,Z1150⟩,⟨(R u102 Z2090 102),(zp false [9,17,23] [] 0 0 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(zb 11 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1320 26),(zp false [17,20] [40] 1 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 41 5 (by decide))⟩,⟨⟨Z828,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z828,Z828⟩,⟨(R u26 Z1525 26),(zp false [3,24,30] [] 0 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2628,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zp true [14,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z181,Z181⟩,⟨(R Z1091 u87 87),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [5,29,57] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z3056,(zp false [23,51,54] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨Z387,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z387,Z387⟩,⟨Z1172,(zp true [26,38,47] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R Z2204 u110 110),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z613,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z613,Z613⟩,⟨Z1365,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1365,Z1365⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,(m.conC 9 (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1584,(zp false [5,9,23] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2680 u120 120),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
