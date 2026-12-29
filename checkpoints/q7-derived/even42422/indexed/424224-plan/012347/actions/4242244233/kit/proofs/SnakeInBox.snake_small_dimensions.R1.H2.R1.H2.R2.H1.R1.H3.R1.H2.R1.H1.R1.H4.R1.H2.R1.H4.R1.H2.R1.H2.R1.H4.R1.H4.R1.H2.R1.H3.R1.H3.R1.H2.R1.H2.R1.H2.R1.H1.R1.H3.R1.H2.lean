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
private def s25680 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210255) (lf 3589) (lf 3589)) (node (lf 5263726380768838660) (lf 8737701899557912) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25954186935) (lf 34415116348) (lf 25954186935) (lf 25954186935)) (node (lf 62771943) (lf 13491047004196) (lf 62771943) (lf 62771943))) (node (node (lf 22722974343) (lf 26210220048) (lf 22722974343) (lf 22722974343)) (node (lf 15490603) (lf 7048440515153950) (lf 15490603) (lf 15490603)) (node (lf 14112034313) (lf 18269368328) (lf 14112034313) (lf 14112034313)) (node (lf 33870385) (lf 8389846321647658) (lf 33870385) (lf 33870385))) (node (node (lf 6132957785691270) (lf 26222877742) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 12869161) (lf 8739491558756398) (lf 12869161) (lf 12869161)) (node (lf 54891153) (lf 7330050516997132) (lf 54891153) (lf 54891153)) (node (lf 33355323) (lf 9023168513626180) (lf 33355323) (lf 33355323))) (node (node (lf 14430743) (lf 17061789054992) (lf 14430743) (lf 14430743)) (node (lf 7664848407) (lf 14525347691532) (lf 7664848407) (lf 7664848407)) (node (lf 63051) (lf 31712638990) (lf 63051) (lf 63051)) (lf 206095))) (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 23532490375) (lf 14594338760728) (lf 23532490375) (lf 23532490375)) (node (lf 25683648159) (lf 6202088480577544) (lf 25683648159) (lf 25683648159)) (node (lf 33481412265) (lf 16799270758436) (lf 33481412265) (lf 33481412265))) (node (node (lf 71179) (lf 17061789074960) (lf 71179) (lf 71179)) (node (lf 16015909) (lf 14182023470110) (lf 16015909) (lf 16015909)) (node (lf 31329723081) (lf 8177086256685064) (lf 31329723081) (lf 31329723081)) (node (lf 13096848487663668) (lf 16248981213232) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 6581131785) (lf 25818646074) (lf 6581131785) (lf 6581131785)) (node (lf 7933291059) (lf 13769712898102) (lf 7933291059) (lf 7933291059)) (node (lf 32940337861) (lf 8175025209238540) (lf 32940337861) (lf 32940337861)) (lf 67237100)) (node (node (lf 5047131659050690568) (lf 13218336499728) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16255315497) (lf 14523470733332) (lf 16255315497) (lf 16255315497)) (node (lf 48671) (lf 8597238751192084) (lf 48671) (lf 48671)) (lf 199973))) (node (node (node (lf 43324037) (lf 209263) (lf 43324037) (lf 43324037)) (node (lf 7663276583) (lf 13766462820380) (lf 7663276583) (lf 7663276583)) (node (lf 35395) (lf 16237696395272) (lf 35395) (lf 35395)) (node (lf 62248619) (lf 17614499772454) (lf 62248619) (lf 62248619))) (node (node (lf 7610893) (lf 17480959458328) (lf 7610893) (lf 7610893)) (node (lf 14910510607) (lf 13218342791208) (lf 14910510607) (lf 14910510607)) (node (lf 22827235316804) (lf 5991532539160588) (lf 22827235316804) (lf 22827235316804)) (node (lf 31780407) (lf 31972685880) (lf 31780407) (lf 31780407))) (node (node (lf 12114126772360) (lf 28505374804) (lf 12114126772360) (lf 12114126772360)) (node (lf 7664330277) (lf 14183106124872) (lf 7664330277) (lf 7664330277)) (node (lf 111315) (lf 8175849842965516) (lf 111315) (lf 111315)) (lf 131713)) (node (node (lf 12803069781130) (lf 8951418400057360) (lf 12803069781130) (lf 12803069781130)) (node (lf 5660817893911712794) (lf 14523744937002) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 120551) (lf 6203878945082404) (lf 120551) (lf 120551)) (lf 205107))) (node (node (node (lf 43851399) (lf 217465) (lf 43851399) (lf 43851399)) (node (lf 23800925861) (lf 14593515615260) (lf 23800925861) (lf 23800925861)) (node (lf 101959) (lf 6204150064894984) (lf 101959) (lf 101959)) (node (lf 34288293551) (lf 17615036641322) (lf 34288293551) (lf 34288293551))) (node (node (lf 4866635143709728262) (lf 13425303909406) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32124526223) (lf 6556823522405422) (lf 32124526223) (lf 32124526223)) (node (lf 16383207117966) (lf 7329638200133644) (lf 16383207117966) (lf 16383207117966)) (node (lf 6777925770117435480) (lf 15970863194172) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 4974933053048890372) (lf 10464695169040) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15719492133) (lf 8953901428043860) (lf 15719492133) (lf 15719492133)) (node (lf 23368217) (lf 9023573314296844) (lf 23368217) (lf 23368217)) (lf 203659)) (node (node (lf 13078081645710) (lf 7047752515075096) (lf 13078081645710) (lf 13078081645710)) (node (lf 16017949) (lf 15971284734000) (lf 16017949) (lf 16017949)) (node (lf 30722597) (lf 9018903611069476) (lf 30722597) (lf 30722597)) (lf 197951)))) (node (node (node (node (lf 4650039322884967428) (lf 218447) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15692244011682) (lf 7049264343574552) (lf 15692244011682) (lf 15692244011682)) (node (lf 25954184879) (lf 31730796612) (lf 25954184879) (lf 25954184879)) (node (lf 62770887) (lf 16377276037156) (lf 62770887) (lf 62770887))) (node (node (lf 22722974341) (lf 13423689620496) (lf 22722974341) (lf 22722974341)) (node (lf 31590276779) (lf 6556271619103774) (lf 31590276779) (lf 31590276779)) (node (lf 14112033289) (lf 13074970474504) (lf 14112033289) (lf 14112033289)) (node (lf 25303558692912) (lf 23638077488) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 7259959083474566) (lf 17480965225518) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25105) (lf 8951010109725742) (lf 25105) (lf 25105)) (node (lf 58963) (lf 9018900389843980) (lf 58963) (lf 58963)) (node (lf 128699) (lf 16386965429328) (lf 128699) (lf 128699))) (node (node (lf 40185479) (lf 7469963909544976) (lf 40185479) (lf 40185479)) (node (lf 5588619149531696150) (lf 15961736396300) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 108235) (lf 6274108103346196) (lf 108235) (lf 108235)) (lf 208149))) (node (node (node (lf 3412485) (lf 197987) (lf 3412485) (lf 3412485)) (node (lf 24607805063) (lf 8739488605966360) (lf 24607805063) (lf 24607805063)) (node (lf 6768549873409182) (lf 7327988395808776) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 33481396905) (lf 11704606938150) (lf 33481396905) (lf 33481396905))) (node (node (lf 37558923) (lf 26212317208) (lf 37558923) (lf 37558923)) (node (lf 20623908688908) (lf 7472852006637598) (lf 20623908688908) (lf 20623908688908)) (node (lf 7614145052117128) (lf 9021511193108488) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64349909) (lf 17623907631152) (lf 64349909) (lf 64349909))) (node (node (lf 12853769) (lf 17068651507770) (lf 12853769) (lf 12853769)) (node (lf 5516420680164066322) (lf 17480564669494) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16796599297172) (lf 31712112652) (lf 16796599297172) (lf 16796599297172)) (lf 17347436095)) (node (node (lf 14863981684872) (lf 7471613176998928) (lf 14863981684872) (lf 14863981684872)) (node (lf 10981448363298840) (lf 16795911120916) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 131288) (lf 17612083851284) (lf 131288) (lf 131288)) (lf 197927))) (node (node (node (lf 51714693) (lf 218023) (lf 51714693) (lf 51714693)) (node (lf 14107824679) (lf 12805191785500) (lf 14107824679) (lf 14107824679)) (node (lf 104131) (lf 11288262494216) (lf 104131) (lf 104131)) (node (lf 61707947) (lf 12117459623978) (lf 61707947) (lf 61707947))) (node (node (lf 19364385924) (lf 24201947164) (lf 19364385924) (lf 19364385924)) (node (lf 14914706959) (lf 7049678807921704) (lf 14914706959) (lf 14914706959)) (node (lf 22827235313676) (lf 6906326220285964) (lf 22827235313676) (lf 22827235313676)) (node (lf 65400551) (lf 16386402865208) (lf 65400551) (lf 65400551))) (node (node (lf 75283) (lf 34141718142) (lf 75283) (lf 75283)) (node (lf 8201201173) (lf 14596228294734) (lf 8201201173) (lf 8201201173)) (node (lf 108231) (lf 16244139919372) (lf 108231) (lf 108231)) (lf 67501761)) (node (node (lf 8194894349) (lf 12389920552984) (lf 8194894349) (lf 8194894349)) (node (lf 33738815147) (lf 14526160865322) (lf 33738815147) (lf 33738815147)) (node (lf 124651) (lf 8174203796737060) (lf 124651) (lf 124651)) (lf 210231))) (node (node (node (lf 6977933276680327) (lf 201607) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31319216807) (lf 33336389660) (lf 31319216807) (lf 31319216807)) (node (lf 27041351) (lf 7330049980126216) (lf 27041351) (lf 27041351)) (node (lf 17486886587598) (lf 15965762910250) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 21378702983) (lf 13770109259806) (lf 21378702983) (lf 21378702983)) (node (lf 25681548943) (lf 8738254608165934) (lf 25681548943) (lf 25681548943)) (node (lf 21274185) (lf 9018488072980492) (lf 21274185) (lf 21274185)) (node (lf 6777925770114281528) (lf 31736254524) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 28635900563) (lf 6343651677450256) (lf 28635900563) (lf 28635900563)) (node (lf 24340417173) (lf 14311926571016) (lf 24340417173) (lf 24340417173)) (node (lf 65385173) (lf 16239845459982) (lf 65385173) (lf 65385173)) (lf 215971)) (node (node (lf 7614993) (lf 13216727978008) (lf 7614993) (lf 7614993)) (node (lf 8471211551) (lf 28366633010) (lf 8471211551) (lf 8471211551)) (node (lf 61196997) (lf 8174890991509540) (lf 61196997) (lf 61196997)) (lf 198981)))) (node (node (node (node (lf 83589) (lf 217429) (lf 83589) (lf 83589)) (node (lf 85543) (lf 7471614250740760) (lf 85543) (lf 85543)) (node (lf 34276212399) (lf 17623358165087) (lf 34276212399) (lf 34276212399)) (node (lf 8671741968485542) (lf 16244146210852) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022140041) (lf 12801167619088) (lf 27022140041) (lf 27022140041)) (node (lf 16105366963338) (lf 13218340169758) (lf 16105366963338) (lf 16105366963338)) (node (lf 5912387943877872648) (lf 31711066120) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32303731) (lf 13492657616944) (lf 32303731) (lf 32303731))) (node (node (lf 6581132813) (lf 26222880820) (lf 6581132813) (lf 6581132813)) (node (lf 25950510737) (lf 13219151246388) (lf 25950510737) (lf 25950510737)) (node (lf 124627) (lf 6908250365648908) (lf 124627) (lf 124627)) (lf 65922747)) (node (node (lf 48053911) (lf 8948394743058448) (lf 48053911) (lf 48053911)) (node (lf 16930540709030) (lf 14522663851022) (lf 16930540709030) (lf 16930540709030)) (node (lf 104091) (lf 8596276678510612) (lf 104091) (lf 104091)) (lf 215325))) (node (node (node (lf 5511685) (lf 209251) (lf 5511685) (lf 5511685)) (node (lf 8104385361822854) (lf 8951419473799192) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8950050333482142) (lf 9016838268655624) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 8741766846058664) (lf 15965226037286) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 40705675) (lf 12391423174680) (lf 40705675) (lf 40705675)) (node (lf 14911036971) (lf 8740314044999710) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701662856) (lf 5991120222297100) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65399477) (lf 31722076210) (lf 65399477) (lf 65399477))) (node (node (lf 28089589389) (lf 26893960776) (lf 28089589389) (lf 28089589389)) (node (lf 32664021683) (lf 14594347673658) (lf 32664021683) (lf 32664021683)) (node (lf 45639) (lf 13487825778700) (lf 45639) (lf 45639)) (lf 6886012573489609790)) (node (node (lf 8141339) (lf 8738525459543056) (lf 8141339) (lf 8141339)) (node (lf 95803) (lf 15971281588260) (lf 95803) (lf 95803)) (node (lf 58981) (lf 31714211860) (lf 58981) (lf 58981)) (lf 207143))) (node (node (node (lf 69127) (lf 202101) (lf 69127) (lf 69127)) (node (lf 14105727525) (lf 17065815596060) (lf 14105727525) (lf 14105727525)) (node (lf 19171845) (lf 8174062599686152) (lf 19171845) (lf 19171845)) (node (lf 29152815) (lf 8174891796815914) (lf 29152815) (lf 29152815))) (node (node (lf 37821060) (lf 51216412) (lf 37821060) (lf 37821060)) (node (lf 25682075307) (lf 14594342955048) (lf 25682075307) (lf 25682075307)) (node (lf 6020121941324106766) (lf 9017388561344524) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66973367) (lf 31725222972) (lf 66973367) (lf 66973367))) (node (node (lf 47003283) (lf 17069324955720) (lf 47003283) (lf 47003283)) (node (lf 15717393941) (lf 17483251645524) (lf 15717393941) (lf 15717393941)) (node (lf 102039) (lf 16245750538252) (lf 102039) (lf 102039)) (lf 67498689)) (node (node (lf 5155429569463331854) (lf 13764315330584) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205419664554) (lf 31730783274) (lf 17205419664554) (lf 17205419664554)) (node (lf 124579) (lf 6274522567693348) (lf 124579) (lf 124579)) (lf 198969))) (node (node (node (lf 9808650761) (lf 213375) (lf 9808650761) (lf 9808650761)) (node (lf 31317117577) (lf 17481623703580) (lf 31317117577) (lf 31317117577)) (node (lf 52792967) (lf 12112897269768) (lf 52792967) (lf 52792967)) (node (lf 17486885526702) (lf 17615036643370) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 27829019279) (lf 17480961031198) (lf 27829019279) (lf 27829019279)) (node (lf 32123997839) (lf 8738529486074926) (lf 32123997839) (lf 32123997839)) (node (lf 21274129) (lf 8385306809617420) (lf 21274129) (lf 21274129)) (node (lf 17625670871272) (lf 32811051068) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 12389946041476) (lf 7469551592681488) (lf 12389946041476) (lf 12389946041476)) (node (lf 24340154516) (lf 14519710525452) (lf 24340154516) (lf 24340154516)) (node (lf 111257) (lf 8385581955961870) (lf 111257) (lf 111257)) (lf 200969)) (node (node (lf 22051) (lf 8948395816800280) (lf 22051) (lf 22051)) (node (lf 17062196767) (lf 31165818424) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 12254094320676) (lf 62245541) (lf 62245541)) (lf 213321)))) (node (node (node (node (lf 99975) (lf 213335) (lf 99975) (lf 99975)) (node (lf 5299825134215644166) (lf 7471889128649752) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275686071) (lf 5005819820644360) (lf 34275686071) (lf 34275686071)) (node (lf 27562537) (lf 8389845516341284) (lf 27562537) (lf 27562537))) (node (node (lf 7048438653193348) (lf 13763241608720) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 12867085) (lf 7260783699850270) (lf 12867085) (lf 12867085)) (node (lf 28104298121) (lf 7331424369671176) (lf 28104298121) (lf 28104298121)) (node (lf 16271074901) (lf 16378886649904) (lf 16271074901) (lf 16271074901))) (node (node (lf 10876100105) (lf 12806293058614) (lf 10876100105) (lf 10876100105)) (node (lf 25816292496) (lf 17068247281716) (lf 25816292496) (lf 25816292496)) (node (lf 6128983214411523140) (lf 8385994004389900) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65923821)) (node (node (lf 6564361) (lf 7048850952969232) (lf 6564361) (lf 6564361)) (node (lf 7664855593) (lf 15962004825614) (lf 7664855593) (lf 7664855593)) (node (lf 24422941) (lf 11702191019028) (lf 24422941) (lf 24422941)) (lf 217375))) (node (node (node (lf 18098693) (lf 207209) (lf 18098693) (lf 18098693)) (node (lf 6587436581) (lf 14589757504540) (lf 6587436581) (lf 6587436581)) (node (lf 67207870) (lf 9016975707610120) (lf 67207870) (lf 67207870)) (node (lf 29152811) (lf 15965226039334) (lf 29152811) (lf 29152811))) (node (node (lf 53302923) (lf 26222866456) (lf 53302923) (lf 53302923)) (node (lf 14911036943) (lf 6556272961281064) (lf 14911036943) (lf 14911036943)) (node (lf 54367883) (lf 16236892134412) (lf 54367883) (lf 54367883)) (node (lf 64334517) (lf 26324531256) (lf 64334517) (lf 64334517))) (node (node (lf 23794621065) (lf 27699267150) (lf 23794621065) (lf 23794621065)) (node (lf 8527424074368146) (lf 8739493169369146) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 61011) (lf 16374054811660) (lf 61011) (lf 61011)) (lf 17626477227198)) (node (node (lf 41760395) (lf 17068237844496) (lf 41760395) (lf 41760395)) (node (lf 8471209515) (lf 14523475451942) (lf 8471209515) (lf 8471209515)) (node (lf 120549) (lf 8176263233570836) (lf 120549) (lf 120549)) (lf 219437))) (node (node (node (lf 37556871) (lf 211321) (lf 37556871) (lf 37556871)) (node (lf 7663276553) (lf 25817541660) (lf 7663276553) (lf 7663276553)) (node (lf 14595424355460) (lf 11425702497288) (lf 14595424355460) (lf 14595424355460)) (node (lf 29138479) (lf 16241731855402) (lf 29138479) (lf 29138479))) (node (node (lf 10611334663) (lf 28505319452) (lf 10611334663) (lf 10611334663)) (node (lf 23802498703) (lf 8951009304419368) (lf 23802498703) (lf 23802498703)) (node (lf 28105873039) (lf 11288799365132) (lf 28105873039) (lf 28105873039)) (node (lf 17345866345) (lf 15969252575292) (lf 17345866345) (lf 17345866345))) (node (node (lf 11416121877) (lf 17482447125582) (lf 11416121877) (lf 11416121877)) (node (lf 7664323093) (lf 8740319682144328) (lf 7664323093) (lf 7664323093)) (node (lf 23374409) (lf 9023160997433356) (lf 23374409) (lf 23374409)) (lf 199555)) (node (node (lf 21381065870) (lf 17475181230104) (lf 21381065870) (lf 21381065870)) (node (lf 8809174868251802) (lf 14523746509872) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 30724709) (lf 7330053738222628) (lf 30724709) (lf 30724709)) (lf 210235))) (node (node (node (lf 4758337232222555140) (lf 221567) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15965644998792) (lf 17483234322460) (lf 15965644998792) (lf 15965644998792)) (node (lf 8106588688450694) (lf 8385993467518984) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33873489) (lf 7331841249937450) (lf 33873489) (lf 33873489))) (node (node (lf 23529856647) (lf 12392902453294) (lf 23529856647) (lf 23529856647)) (node (lf 8386960790473870) (lf 17068245708846) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 21271057) (lf 11701116228620) (lf 21271057) (lf 21271057)) (node (lf 17625670340824) (lf 9023580025183294) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 14592727393412) (lf 12388846811152) (lf 14592727393412) (lf 14592727393412)) (node (lf 32796657812) (lf 14523468636172) (lf 32796657812) (lf 32796657812)) (node (lf 47691) (lf 19074674702) (lf 47691) (lf 47691)) (lf 208137)) (node (node (lf 87715) (lf 13217533287448) (lf 87715) (lf 87715)) (node (lf 17062190623) (lf 31193878588) (lf 17062190623) (lf 17062190623)) (node (lf 118375) (lf 31718404132) (lf 118375) (lf 118375)) (lf 211277))))) (node (node (node (node (node (lf 5637) (lf 213327) (lf 5637) (lf 5637)) (node (lf 24337795717) (lf 8948808133663768) (lf 24337795717) (lf 24337795717)) (node (lf 25954186927) (lf 15968447276606) (lf 25954186927) (lf 25954186927)) (node (lf 64869095) (lf 14315683870756) (lf 64869095) (lf 64869095))) (node (node (lf 27017941639) (lf 10877022256144) (lf 27017941639) (lf 27017941639)) (node (lf 28079659) (lf 7259546749259806) (lf 28079659) (lf 28079659)) (node (lf 14114132549) (lf 14311925772296) (lf 14114132549) (lf 14114132549)) (node (lf 27566641) (lf 9023165023965226) (lf 27566641) (lf 27566641))) (node (node (lf 7258857692533894) (lf 13770113454126) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 12869137) (lf 8950597792862254) (lf 12869137) (lf 12869137)) (node (lf 28105609360) (lf 8174475453420556) (lf 28105609360) (lf 28105609360)) (node (lf 130811) (lf 16799279147076) (lf 130811) (lf 130811))) (node (node (lf 14433815) (lf 17474107488272) (lf 14433815) (lf 14433815)) (node (lf 15986880039) (lf 14526153000972) (lf 15986880039) (lf 15986880039)) (node (lf 38427) (lf 16374323247118) (lf 38427) (lf 38427)) (lf 198933))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 31050257063) (lf 17068239941656) (lf 31050257063) (lf 31050257063)) (node (lf 34275684015) (lf 9638995040264) (lf 34275684015) (lf 34275684015)) (node (lf 31333388969) (lf 17623904485412) (lf 31333388969) (lf 31333388969))) (node (node (lf 3938827) (lf 17068640497680) (lf 3938827) (lf 3938827)) (node (lf 12864013) (lf 14594340333598) (lf 12864013) (lf 12864013)) (node (lf 31327621769) (lf 16245749489672) (lf 31327621769) (lf 31327621769)) (node (lf 6705586425683814452) (lf 8389847126954032) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 10876099081) (lf 26222883898) (lf 10876099081) (lf 10876099081)) (node (lf 15450533427) (lf 14182029761590) (lf 15450533427) (lf 15450533427)) (node (lf 32939281045) (lf 8386131443344396) (lf 32939281045) (lf 32939281045)) (lf 65661164)) (node (node (lf 20574709896) (lf 7471475738044432) (lf 20574709896) (lf 20574709896)) (node (lf 16255315481) (lf 28358768660) (lf 16255315481) (lf 16255315481)) (node (lf 67482321) (lf 19879981076) (lf 67482321) (lf 67482321)) (lf 204069))) (node (node (node (lf 51712645) (lf 211313) (lf 51712645) (lf 51712645)) (node (lf 6587436553) (lf 14178781253660) (lf 6587436553) (lf 6587436553)) (node (lf 36419) (lf 5851894024521736) (lf 36419) (lf 36419)) (node (lf 62772939) (lf 8177090283216934) (lf 62772939) (lf 62772939))) (node (node (lf 8717) (lf 26213891100) (lf 8717) (lf 8717)) (node (lf 8468057615) (lf 13218611227688) (lf 8468057615) (lf 8468057615)) (node (lf 11687544482203660) (lf 6202638773266444) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 33353331) (lf 32779565112) (lf 33353331) (lf 33353331))) (node (node (lf 14313150027912) (lf 33336411768) (lf 14313150027912) (lf 14313150027912)) (node (lf 7664330261) (lf 14595422988360) (lf 7664330261) (lf 7664330261)) (node (lf 111303) (lf 16243334609932) (lf 111303) (lf 111303)) (lf 33881721)) (node (node (lf 7612941) (lf 10878086297624) (lf 7612941) (lf 7612941)) (node (lf 25684698795) (lf 28364533802) (lf 25684698795) (lf 25684698795)) (node (lf 124647) (lf 11429459545124) (lf 124647) (lf 124647)) (lf 207155))) (node (node (node (lf 52240007) (lf 219513) (lf 52240007) (lf 52240007)) (node (lf 22726658697) (lf 26893914140) (lf 22726658697) (lf 22726658697)) (node (lf 20746823) (lf 11700579357704) (lf 20746823) (lf 20746823)) (node (lf 34288291503) (lf 13079533877290) (lf 34288291503) (lf 34288291503))) (node (node (lf 21378702987) (lf 25812614174) (lf 21378702987) (lf 21378702987)) (node (lf 25681548967) (lf 13218612800558) (lf 25681548967) (lf 25681548967)) (node (lf 16383207115918) (lf 8174063136557068) (lf 16383207115918) (lf 16383207115918)) (node (lf 6777925770117435448) (lf 31729950780) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 4974933053049678340) (lf 5569595485728784) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15719492117) (lf 14522662278152) (lf 15719492117) (lf 15719492117)) (node (lf 31765017) (lf 10189557213198) (lf 31765017) (lf 31765017)) (lf 205711)) (node (node (lf 8141337) (lf 7469964983286808) (lf 8141337) (lf 8141337)) (node (lf 21723557160988) (lf 31730786352) (lf 21723557160988) (lf 21723557160988)) (node (lf 26511909) (lf 12116654317604) (lf 26511909) (lf 26511909)) (lf 205119)))) (node (node (node (node (lf 69253) (lf 211285) (lf 69253) (lf 69253)) (node (lf 15690632610948) (lf 8738114216421400) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954184863) (lf 31736309352) (lf 25954184863) (lf 25954184863)) (node (lf 62770855) (lf 16789594470436) (lf 62770855) (lf 62770855))) (node (node (lf 27022135941) (lf 12391421077520) (lf 27022135941) (lf 27022135941)) (node (lf 12805221467274) (lf 13217534860318) (lf 12805221467274) (lf 12805221467274)) (node (lf 14114132489) (lf 13487288907784) (lf 14114132489) (lf 14114132489)) (node (lf 25305976184880) (lf 15966568214576) (lf 25305976184880) (lf 25305976184880))) (node (node (lf 74257) (lf 12531146714164) (lf 74257) (lf 74257)) (node (lf 12866065) (lf 8740316192483374) (lf 12866065) (lf 12866065)) (node (lf 42515) (lf 12113433092108) (lf 42515) (lf 42515)) (node (lf 66975475) (lf 9023585662327912) (lf 66975475) (lf 66975475))) (node (node (lf 48050839) (lf 8736601314180112) (lf 48050839) (lf 48050839)) (node (lf 5588619561984085014) (lf 31730767884) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128723) (lf 11289873106964) (lf 128723) (lf 128723)) (lf 211225))) (node (node (node (lf 5509637) (lf 200035) (lf 5509637) (lf 5509637)) (node (lf 31052357287) (lf 7473263518194712) (lf 31052357287) (lf 31052357287)) (node (lf 8950050334534830) (lf 8172413332232200) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 17073763371208) (lf 12116923801638) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 40704651) (lf 13421544225816) (lf 40704651) (lf 40704651)) (node (lf 20623908685836) (lf 8739489411272734) (lf 20623908685836) (lf 20623908685836)) (node (lf 8177095005538440) (lf 16248970727432) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64349877) (lf 23906512946) (lf 64349877) (lf 64349877))) (node (node (lf 21242377) (lf 17479754382394) (lf 21242377) (lf 21242377)) (node (lf 5516420955041973266) (lf 7473267544726582) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8599858840176788) (lf 16374054809612) (lf 8599858840176788) (lf 8599858840176788)) (lf 6886012574028586078)) (node (node (lf 29031214216) (lf 8738250581634064) (lf 29031214216) (lf 29031214216)) (node (lf 10985778093516840) (lf 14522669618212) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 131280) (lf 13488899520532) (lf 131280) (lf 131280)) (lf 200999))) (node (node (node (lf 43330181) (lf 219505) (lf 43330181) (lf 43330181)) (node (lf 14103629321) (lf 13767268129820) (lf 14103629321) (lf 14103629321)) (node (lf 100933) (lf 11288263542792) (lf 100933) (lf 100933)) (node (lf 62248164) (lf 12117460672554) (lf 62248164) (lf 62248164))) (node (node (lf 19364385924) (lf 25007256604) (lf 19364385924) (lf 19364385924)) (node (lf 5444222897855681550) (lf 8949634914874408) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 106063) (lf 8172963624921100) (lf 106063) (lf 106063)) (node (lf 65400503) (lf 32811051064) (lf 65400503) (lf 65400503))) (node (node (lf 13380115) (lf 34141699139) (lf 13380115) (lf 13380115)) (node (lf 15719492147) (lf 17070129475662) (lf 15719492147) (lf 15719492147)) (node (lf 126675) (lf 8387368393934860) (lf 126675) (lf 126675)) (lf 67501817)) (node (node (lf 5119330265992800268) (lf 12527360030744) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25145726619) (lf 14527771484202) (lf 25145726619) (lf 25145726619)) (node (lf 120515) (lf 16240119663652) (lf 120515) (lf 120515)) (lf 213303))) (node (node (node (lf 70153) (lf 213919) (lf 70153) (lf 70153)) (node (lf 31317118601) (lf 34141699100) (lf 31317118601) (lf 31317118601)) (node (lf 20745735) (lf 8174474916549640) (lf 20745735) (lf 20745735)) (node (lf 17486886587566) (lf 31719979050) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 23526186631) (lf 14182426123294) (lf 23526186631) (lf 23526186631)) (node (lf 32128196267) (lf 13219149673518) (lf 32128196267) (lf 32128196267)) (node (lf 41551) (lf 11426238319628) (lf 41551) (lf 41551)) (node (lf 6777925769845846072) (lf 16386402865212) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 24333593221) (lf 6414020422152208) (lf 24333593221) (lf 24333593221)) (node (lf 32930883237) (lf 14527762571272) (lf 32930883237) (lf 32930883237)) (node (lf 56994457) (lf 8385169639098382) (lf 56994457) (lf 56994457)) (lf 220075)) (node (node (lf 38662582288) (lf 7048439709847576) (lf 38662582288) (lf 38662582288)) (node (lf 17062196791) (lf 31730787378) (lf 17062196791) (lf 17062196791)) (node (lf 61196965) (lf 16241461846052) (lf 61196965) (lf 61196965)) (lf 200005)))) (node (node (node (node (lf 99973) (lf 218453) (lf 99973) (lf 99973)) (node (lf 7394316839) (lf 13219143906328) (lf 7394316839) (lf 7394316839)) (node (lf 34276212383) (lf 32005793390) (lf 34276212383) (lf 34276212383)) (node (lf 119401) (lf 8177090014781476) (lf 119401) (lf 119401))) (node (node (lf 27022144137) (lf 25812606992) (lf 27022144137) (lf 27022144137)) (node (lf 8245948290253962) (lf 13218608606238) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877871624) (lf 16373517940744) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 30729779) (lf 14317294483504) (lf 30729779) (lf 30729779))) (node (node (lf 10876100109) (lf 14182431890484) (lf 10876100109) (lf 10876100109)) (node (lf 25950507665) (lf 13769712373812) (lf 25950507665) (lf 25950507665)) (node (lf 108179) (lf 7330462833860620) (lf 108179) (lf 108179)) (lf 65918651)) (node (node (lf 48049799) (lf 6415532250651664) (lf 48049799) (lf 48049799)) (node (lf 16930540709014) (lf 14523469160462) (lf 16930540709014) (lf 16930540709014)) (node (lf 128667) (lf 11427313110036) (lf 128667) (lf 128667)) (lf 217373))) (node (node (node (lf 9705989) (lf 199017) (lf 9705989) (lf 9705989)) (node (lf 8104935117636742) (lf 8953893374980120) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8949980942916766) (lf 6202225919532040) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 17073763356840) (lf 31718928422) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 44899979) (lf 13424765463576) (lf 44899979) (lf 44899979)) (node (lf 8468586023) (lf 8951420279105566) (lf 8468586023) (lf 8468586023)) (node (lf 104011) (lf 6202226456402956) (lf 104011) (lf 104011)) (node (lf 33484556981) (lf 16791473518642) (lf 33484556981) (lf 33484556981))) (node (node (lf 23794622089) (lf 26893914179) (lf 23794622089) (lf 23794622089)) (node (lf 32664022707) (lf 17068248854586) (lf 32664022707) (lf 32664022707)) (node (lf 61017) (lf 14312462645260) (lf 61017) (lf 61017)) (lf 6885977045520137278)) (node (node (lf 15481371) (lf 13769702936592) (lf 15481371) (lf 15481371)) (node (lf 8471737907) (lf 31730780196) (lf 8471737907) (lf 8471737907)) (node (lf 58983) (lf 16375128553492) (lf 58983) (lf 58983)) (lf 208167))) (node (node (node (lf 3936775) (lf 205173) (lf 3936775) (lf 3936775)) (node (lf 7661177353) (lf 17478134029340) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336398889988) (lf 16239843887112) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29150799) (lf 16241463418922) (lf 29150799) (lf 29150799))) (node (node (lf 73231) (lf 26894700572) (lf 73231) (lf 73231)) (node (lf 23802500751) (lf 17068244135976) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853485732878) (lf 5992632050796556) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64868023) (lf 16380765699132) (lf 64868023) (lf 64868023))) (node (node (lf 7400970914441363) (lf 17481641819208) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8202250789) (lf 17488083483768) (lf 8202250789) (lf 8202250789)) (node (lf 126615) (lf 16248971776012) (lf 126615) (lf 126615)) (lf 131777)) (node (node (lf 21381328527) (lf 14176633763864) (lf 21381328527) (lf 21381328527)) (node (lf 17205419664538) (lf 16383600024618) (lf 17205419664538) (lf 17205419664538)) (node (lf 100003) (lf 11704337454116) (lf 100003) (lf 100003)) (lf 201017))) (node (node (node (lf 9808654857) (lf 215423) (lf 9808654857) (lf 9808654857)) (node (lf 31319216777) (lf 14596199980060) (lf 31319216777) (lf 31319216777)) (node (lf 60661447) (lf 7330462296989704) (lf 60661447) (lf 60661447)) (node (lf 33873513) (lf 7331428933073962) (lf 33873513) (lf 33873513))) (node (node (lf 23529856651) (lf 12392097146920) (lf 23529856651) (lf 23529856651)) (node (lf 6697148857535630) (lf 13769710800942) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 41545) (lf 9018625511934988) (lf 41545) (lf 41545)) (node (lf 17625670871256) (lf 34421669948) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14588969297028) (lf 8736188997316624) (lf 14588969297028) (lf 14588969297028)) (node (lf 32796664996) (lf 14521858017292) (lf 32796664996) (lf 32796664996)) (node (lf 65385161) (lf 12113702576142) (lf 65385161) (lf 65385161)) (lf 201993)) (node (node (lf 26147) (lf 6345164579691544) (lf 26147) (lf 26147)) (node (lf 8470158879) (lf 61974072) (lf 8470158879) (lf 8470158879)) (node (lf 64342725) (lf 8597240898675748) (lf 64342725) (lf 64342725)) (lf 214345)))) (node (node (node (node (lf 75403) (lf 214359) (lf 75403) (lf 75403)) (node (lf 5299825683971458054) (lf 8949632767390744) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25684696735) (lf 5216926054750216) (lf 25684696735) (lf 25684696735)) (node (lf 16267907625) (lf 8600951750447140) (lf 16267907625) (lf 16267907625))) (node (node (lf 7048439726935172) (lf 14175560042000) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16012837) (lf 7471889933956126) (lf 16012837) (lf 16012837)) (node (lf 31327621829) (lf 7331836686534664) (lf 31327621829) (lf 31327621829)) (node (lf 16271067733) (lf 17615841949744) (lf 16271067733) (lf 16271067733))) (node (node (lf 12853775) (lf 25817597494) (lf 12853775) (lf 12853775)) (node (lf 13217941770384) (lf 17480564145204) (lf 13217941770384) (lf 13217941770384)) (node (lf 6128138514200037396) (lf 9019312706707468) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 67496685)) (node (node (lf 14955029) (lf 7471063421180944) (lf 14955029) (lf 14955029)) (node (lf 7664855577) (lf 31730768910) (lf 7664855577) (lf 7664855577)) (node (lf 47645) (lf 16240652342292) (lf 47645) (lf 47645)) (lf 218399))) (node (node (node (lf 18106885) (lf 209257) (lf 18106885) (lf 18106885)) (node (lf 7661178405) (lf 17063668104220) (lf 7661178405) (lf 7661178405)) (node (lf 34410429616) (lf 5991532002289672) (lf 34410429616) (lf 34410429616)) (node (lf 62773995) (lf 31718930470) (lf 62773995) (lf 62773995))) (node (node (lf 7118946179815563) (lf 13770107686936) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8468059687) (lf 13217537481768) (lf 8468059687) (lf 8468059687)) (node (lf 61707915) (lf 8383657542163468) (lf 61707915) (lf 61707915)) (node (lf 8742593090398388) (lf 27938289720) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 28089588361) (lf 27699223619) (lf 28089588361) (lf 28089588361)) (node (lf 8527424342803602) (lf 7473268081597498) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 60999) (lf 16786373244940) (lf 60999) (lf 60999)) (lf 17626477223102)) (node (node (lf 49102491) (lf 17480554707984) (lf 49102491) (lf 49102491)) (node (lf 16525325867) (lf 28363487270) (lf 16525325867) (lf 16525325867)) (node (lf 124645) (lf 8389843368857620) (lf 124645) (lf 124645)) (lf 216367))) (node (node (node (lf 43848327) (lf 213369) (lf 43848327) (lf 43848327)) (node (lf 14107828777) (lf 13768341875740) (lf 14107828777) (lf 14107828777)) (node (lf 15694935983236) (lf 7329775102217224) (lf 15694935983236) (lf 15694935983236)) (node (lf 17074789935) (lf 22832771114) (lf 17074789935) (lf 17074789935))) (node (node (lf 10615537167) (lf 33337176092) (lf 10615537167) (lf 10615537167)) (node (lf 32124526247) (lf 8740315387177000) (lf 32124526247) (lf 32124526247)) (node (lf 32132931215) (lf 11288800413708) (lf 32132931215) (lf 32132931215)) (node (lf 17345866297) (lf 31726798908) (lf 17345866297) (lf 17345866297))) (node (node (lf 11422413333) (lf 17070935568468) (lf 11422413333) (lf 11422413333)) (node (lf 15718443557) (lf 8951425916250184) (lf 15718443557) (lf 15718443557)) (node (lf 31765077) (lf 16386947603468) (lf 31765077) (lf 31765077)) (lf 199939)) (node (node (lf 25543128214) (lf 5921852599843864) (lf 25543128214) (lf 25543128214)) (node (lf 16021045) (lf 28366106672) (lf 16021045) (lf 16021045)) (node (lf 27576901) (lf 8174478674646052) (lf 27576901) (lf 27576901)) (lf 212283))) (node (node (node (lf 4758337233296296964) (lf 10464705392656) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15966585310344) (lf 6133646834028574) (lf 15966585310344) (lf 15966585310344)) (node (lf 102985) (lf 9019312169836552) (lf 102985) (lf 102985)) (node (lf 33873457) (lf 8177090820087850) (lf 33873457) (lf 33873457))) (node (node (lf 27824823943) (lf 12530316241966) (lf 27824823943) (lf 27824823943)) (node (lf 90673) (lf 17480562572334) (lf 90673) (lf 90673)) (node (lf 54894281) (lf 11701117277196) (lf 54894281) (lf 54894281)) (node (lf 128635) (lf 8177094309748804) (lf 128635) (lf 128635))) (node (node (lf 14592728181380) (lf 12801165244432) (lf 14592728181380) (lf 14592728181380)) (node (lf 93751) (lf 14523737072652) (lf 93751) (lf 93751)) (node (lf 63069) (lf 13488094214158) (lf 63069) (lf 63069)) (lf 197903)) (node (node (lf 91811) (lf 7048852026711064) (lf 91811) (lf 91811)) (node (lf 11192967450090526) (lf 61974076) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 29151847) (lf 16789594468388) (lf 29151847) (lf 29151847)) (lf 212301))))) (node (node (node (node (node (lf 9733) (lf 215375) (lf 9733) (lf 9733)) (node (lf 30783394469) (lf 6556683130660888) (lf 30783394469) (lf 30783394469)) (node (lf 25954186911) (lf 15971288404030) (lf 25954186911) (lf 25954186911)) (node (lf 61198023) (lf 15964957603876) (lf 61198023) (lf 61198023))) (node (node (lf 27022135943) (lf 13421542128656) (lf 27022135943) (lf 27022135943)) (node (lf 5372024291182003210) (lf 8737290388000798) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 10890807817) (lf 15961199505416) (lf 10890807817) (lf 10890807817)) (node (lf 33858097) (lf 17623906058282) (lf 33858097) (lf 33858097))) (node (node (lf 7259957204161670) (lf 14594747181102) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 12866065) (lf 7473266470984750) (lf 12866065) (lf 12866065)) (node (lf 43603) (lf 16240650245132) (lf 43603) (lf 43603)) (node (lf 128755) (lf 16248989601872) (lf 128755) (lf 128755))) (node (node (lf 40185491) (lf 5921851526102032) (lf 40185491) (lf 40185491)) (node (lf 8470160935) (lf 15961736390156) (lf 8470160935) (lf 8470160935)) (node (lf 63003) (lf 16248972300302) (lf 63003) (lf 63003)) (lf 199957))) (node (node (node (lf 6836920372497540) (lf 207763) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24606232199) (lf 17480556805144) (lf 24606232199) (lf 24606232199)) (node (lf 34275683999) (lf 9638996088840) (lf 34275683999) (lf 34275683999)) (node (lf 33481411241) (lf 9023576535522340) (lf 33481411241) (lf 33481411241))) (node (node (lf 11278859) (lf 17474107508240) (lf 11278859) (lf 11278859)) (node (lf 16015885) (lf 17068241514526) (lf 16015885) (lf 16015885)) (node (lf 31329718921) (lf 8388192490790920) (lf 31329718921) (lf 31329718921)) (node (lf 13096848483985460) (lf 8600953361059888) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 12853773) (lf 14182433463354) (lf 12853773) (lf 12853773)) (node (lf 5514450355327091730) (lf 14594346625078) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16796599297220) (lf 18806239244) (lf 16796599297220) (lf 16796599297220)) (lf 67234028)) (node (node (lf 14863981684872) (lf 8738113142679568) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255314473) (lf 14527765717012) (lf 16255314473) (lf 16255314473)) (node (lf 67219664) (lf 31714209812) (lf 67219664) (lf 67219664)) (lf 207141))) (node (node (node (lf 39131781) (lf 215409) (lf 39131781) (lf 39131781)) (node (lf 14105727527) (lf 17065010286620) (lf 14105727527) (lf 14105727527)) (node (lf 101059) (lf 5992631513925640) (lf 101059) (lf 101059)) (node (lf 62772907) (lf 8389845784776742) (lf 62772907) (lf 62772907))) (node (node (lf 14861) (lf 26216517660) (lf 14861) (lf 14861)) (node (lf 14914706983) (lf 8738253802859560) (lf 14914706983) (lf 14914706983)) (node (lf 22825623128076) (lf 10189287729164) (lf 22825623128076) (lf 22825623128076)) (node (lf 33353271) (lf 34393323576) (lf 33353271) (lf 33353271))) (node (node (lf 14317311564936) (lf 33337213048) (lf 14317311564936) (lf 14317311564936)) (node (lf 15718443571) (lf 17069324169288) (lf 15718443571) (lf 15718443571)) (node (lf 126681) (lf 7331837223405580) (lf 126681) (lf 126681)) (lf 67501817)) (node (node (lf 16005653) (lf 11565283686424) (lf 16005653) (lf 16005653)) (node (lf 25684698779) (lf 28364535850) (lf 25684698779) (lf 25684698779)) (node (lf 118467) (lf 11429460593700) (lf 118467) (lf 118467)) (lf 208179))) (node (node (node (lf 43855495) (lf 221561) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 27699223580) (lf 31317118629) (lf 31317118629)) (node (lf 27038279) (lf 11700580406280) (lf 27038279) (lf 27038279)) (node (lf 32138698415) (lf 13491852310570) (lf 32138698415) (lf 32138698415))) (node (node (lf 23526186635) (lf 25811256862) (lf 23526186635) (lf 23526186635)) (node (lf 23533014671) (lf 7049404735319086) (lf 23533014671) (lf 23533014671)) (node (lf 16383071587470) (lf 16239844935692) (lf 16383071587470) (lf 16383071587470)) (node (lf 6777925770117427256) (lf 16383181627452) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 24333593235) (lf 5921439209238544) (lf 24333593235) (lf 24333593235)) (node (lf 15717386773) (lf 14523467587592) (lf 15717386773) (lf 15717386773)) (node (lf 111317) (lf 5992632319232014) (lf 111317) (lf 111317)) (lf 206083)) (node (node (lf 8141329) (lf 8736602387921944) (lf 8141329) (lf 8141329)) (node (lf 97855) (lf 16383601597488) (lf 97855) (lf 97855)) (node (lf 62247653) (lf 12116655366180) (lf 62247653) (lf 62247653)) (lf 209815)))) (node (node (node (node (lf 71301) (lf 212309) (lf 71301) (lf 71301)) (node (lf 8034428933981316) (lf 8949220450527256) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34276212407) (lf 16386402865235) (lf 34276212407) (lf 34276212407)) (node (lf 64868007) (lf 17614231336996) (lf 64868007) (lf 64868007))) (node (node (lf 22722978441) (lf 12388850755600) (lf 22722978441) (lf 22722978441)) (node (lf 16105367754402) (lf 7048852832017438) (lf 16105367754402) (lf 16105367754402)) (node (lf 5912387943877872708) (lf 14311925774344) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12956659812966448) (lf 16791205081136) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 2285640201) (lf 12806024623156) (lf 2285640201) (lf 2285640201)) (node (lf 25950510761) (lf 8951422426589230) (lf 25950510761) (lf 25950510761)) (node (lf 109267) (lf 12113434140684) (lf 109267) (lf 109267)) (lf 66975467)) (node (node (lf 41758355) (lf 13216725880848) (lf 41758355) (lf 41758355)) (node (lf 25683650215) (lf 16374054823436) (lf 25683650215) (lf 25683650215)) (node (lf 108187) (lf 11289874155540) (lf 108187) (lf 108187)) (lf 220441))) (node (node (node (lf 9703941) (lf 204131) (lf 9703941) (lf 9703941)) (node (lf 6415535501558918) (lf 8739900922829848) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8950050334534814) (lf 16236622649352) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 17073763371176) (lf 12254362756134) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 44898955) (lf 13422886408216) (lf 44898955) (lf 44898955)) (node (lf 89647) (lf 7473264323501086) (lf 89647) (lf 89647)) (node (lf 8177644761352328) (lf 8389841758244872) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65399525) (lf 16791473516594) (lf 65399525) (lf 65399525))) (node (node (lf 19499129481) (lf 17480968371258) (lf 19499129481) (lf 19499129481)) (node (lf 25146780339) (lf 13769713946682) (lf 25146780339) (lf 25146780339)) (node (lf 16796195850388) (lf 16786373242892) (lf 16796195850388) (lf 16796195850388)) (lf 6886012574028577854)) (node (node (lf 29031213192) (lf 13219141809168) (lf 29031213192) (lf 29031213192)) (node (lf 5624718383880622104) (lf 14523474927652) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 67219664) (lf 14313536387092) (lf 67219664) (lf 67219664)) (lf 202023))) (node (node (node (lf 51718789) (lf 199029) (lf 51718789) (lf 51718789)) (node (lf 7663276581) (lf 14179586563100) (lf 7663276581) (lf 7663276581)) (node (lf 22319685) (lf 6907425195051016) (lf 22319685) (lf 22319685)) (node (lf 122479) (lf 6697148158074922) (lf 122479) (lf 122479))) (node (node (lf 37821066) (lf 26221245468) (lf 37821066) (lf 37821066)) (node (lf 5444222897855679502) (lf 13769709228072) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14919441935) (lf 16237697443852) (lf 14919441935) (lf 14919441935)) (node (lf 66973427) (lf 17624163474488) (lf 66973427) (lf 66973427))) (node (node (lf 40708755) (lf 34142519422) (lf 40708755) (lf 40708755)) (node (lf 7126927893) (lf 17482446339150) (lf 7126927893) (lf 7126927893)) (node (lf 108183) (lf 9020687096252428) (lf 108183) (lf 108183)) (lf 67501761)) (node (node (lf 81439) (lf 12802238986264) (lf 81439) (lf 81439)) (node (lf 33737762475) (lf 15965762922026) (lf 33737762475) (lf 33737762475)) (node (lf 120483) (lf 9018628733160484) (lf 120483) (lf 120483)) (lf 214327))) (node (node (node (lf 5509489161) (lf 210303) (lf 5509489161) (lf 5509489161)) (node (lf 23800924809) (lf 14595394670620) (lf 23800924809) (lf 23800924809)) (node (lf 54366919) (lf 16240649196552) (lf 54366919) (lf 54366919)) (node (lf 16455422287022) (lf 16378081343530) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 23529857679) (lf 14594742986782) (lf 23529857679) (lf 23529857679)) (node (lf 32123999887) (lf 7049679613228078) (lf 32123999887) (lf 32123999887)) (node (lf 21274185) (lf 11426239368204) (lf 21274185) (lf 21274185)) (node (lf 34559355625) (lf 17623358165052) (lf 34559355625) (lf 34559355625))) (node (node (lf 28628560517) (lf 6554757911556112) (lf 28628560517) (lf 28628560517)) (node (lf 32930883221) (lf 14311929716744) (lf 32930883221) (lf 32930883221)) (node (lf 111305) (lf 11426507803662) (lf 111305) (lf 111305)) (lf 222127)) (node (node (lf 18979) (lf 7470652178059288) (lf 18979) (lf 18979)) (node (lf 8471207455) (lf 55343160) (lf 8471207455) (lf 8471207455)) (node (lf 64346853) (lf 9019315927932964) (lf 64346853) (lf 64346853)) (lf 204101)))) (node (node (node (node (lf 71303) (lf 221525) (lf 71303) (lf 71303)) (node (lf 5298136284355380230) (lf 7049676660438040) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684700847) (lf 32811099764) (lf 25684700847) (lf 25684700847)) (node (lf 31773257) (lf 16245756829732) (lf 31773257) (lf 31773257))) (node (node (lf 5921439234722948) (lf 25807586832) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 12867109) (lf 7471615056047134) (lf 12867109) (lf 12867109)) (node (lf 28104298181) (lf 16785836374024) (lf 28104298181) (lf 28104298181)) (node (lf 64349875) (lf 15966568216624) (lf 64349875) (lf 64349875))) (node (node (lf 4464137) (lf 17066632212532) (lf 4464137) (lf 4464137)) (node (lf 25816292520) (lf 14182029237300) (lf 25816292520) (lf 25816292520)) (node (lf 109141) (lf 8174887770284044) (lf 109141) (lf 109141)) (lf 67499765)) (node (node (lf 78361) (lf 6556269740055568) (lf 78361) (lf 78361)) (node (lf 16929599868054) (lf 28357195790) (lf 16929599868054) (lf 16929599868054)) (node (lf 33609585818) (lf 6204151675507732) (lf 33609585818) (lf 33609585818)) (lf 220445))) (node (node (node (lf 18094597) (lf 201065) (lf 18094597) (lf 18094597)) (node (lf 8104935922943110) (lf 11566088993820) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34544647857) (lf 9776435043336) (lf 34544647857) (lf 34544647857)) (node (lf 17073762832552) (lf 13491315439654) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 53288587) (lf 13425302336536) (lf 53288587) (lf 53288587)) (node (lf 6589009423) (lf 6345166727175208) (lf 6589009423) (lf 6589009423)) (node (lf 40523) (lf 9776971914252) (lf 40523) (lf 40523)) (node (lf 64342741) (lf 16243344571442) (lf 64342741) (lf 64342741))) (node (node (lf 28089589385) (lf 26894762056) (lf 28089589385) (lf 28089589385)) (node (lf 6556824359486610) (lf 17480565718074) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 45591) (lf 15961736378380) (lf 45591) (lf 45591)) (lf 34560925375)) (node (node (lf 15482395) (lf 14182019800080) (lf 15482395) (lf 15482395)) (node (lf 8471737899) (lf 16383598451748) (lf 8471737899) (lf 8471737899)) (node (lf 6381115388755739682) (lf 16787446986772) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197931))) (node (node (node (lf 10228231) (lf 209269) (lf 10228231) (lf 10228231)) (node (lf 14107824677) (lf 12531118139420) (lf 14107824677) (lf 14107824677)) (node (lf 28641168005) (lf 9018487536109576) (lf 28641168005) (lf 28641168005)) (node (lf 33349199) (lf 9019316733239338) (lf 33349199) (lf 33349199))) (node (node (lf 10615529999) (lf 27700010012) (lf 10615529999) (lf 10615529999)) (node (lf 32124526251) (lf 17480560999464) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485730830) (lf 6203738284902412) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8953906156129462) (lf 17617720998972) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 76309) (lf 14596229081166) (lf 76309) (lf 76309)) (node (lf 8202250773) (lf 7473269960645704) (lf 8202250773) (lf 8202250773)) (node (lf 16934037458070) (lf 8389842295115788) (lf 16934037458070) (lf 16934037458070)) (lf 67498689)) (node (node (lf 25677346447) (lf 14588952197144) (lf 25677346447) (lf 25677346447)) (node (lf 17205419660442) (lf 16795916888106) (lf 17205419660442) (lf 17205419660442)) (node (lf 8530729332999330) (lf 11704338502692) (lf 8530729332999330) (lf 8530729332999330)) (lf 205113))) (node (node (node (lf 4757210232804084740) (lf 217471) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 12117354301576) (lf 17482429013020) (lf 12117354301576) (lf 12117354301576)) (node (lf 54365831) (lf 8174887233413128) (lf 54365831) (lf 54365831)) (node (lf 29151825) (lf 16243342474282) (lf 29151825) (lf 29151825))) (node (node (lf 27824823947) (lf 12804414010408) (lf 27824823947) (lf 27824823947)) (node (lf 8386960926004390) (lf 14182027664430) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 21271057) (lf 6204150601765900) (lf 21271057) (lf 21271057)) (node (lf 17144231350488) (lf 17624163474492) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14592728181394) (lf 8947295231422480) (lf 14592728181394) (lf 14592728181394)) (node (lf 32796664980) (lf 14522126453772) (lf 32796664980) (lf 32796664980)) (node (lf 56988313) (lf 8385994272825358) (lf 56988313) (lf 56988313)) (lf 204041)) (node (node (lf 84643) (lf 6415533324393496) (lf 84643) (lf 84643)) (node (lf 17062194735) (lf 28369779772) (lf 17062194735) (lf 17062194735)) (node (lf 64342693) (lf 22027464740) (lf 64342693) (lf 64342693)) (lf 216393)))) (node (node (node (node (lf 83595) (lf 217431) (lf 83595) (lf 83595)) (node (lf 5299825684776764422) (lf 13769705033752) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34275686063) (lf 5779876012365832) (lf 34275686063) (lf 34275686063)) (node (lf 6489412817325690920) (lf 9023164218658852) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7048439728771718) (lf 14590444349456) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 11291149) (lf 8949633572697118) (lf 11291149) (lf 11291149)) (node (lf 28104297097) (lf 8176261622958088) (lf 28104297097) (lf 28104297097)) (node (lf 16271067701) (lf 16243344047152) (lf 16271067701) (lf 16271067701))) (node (node (lf 21242383) (lf 26222881846) (lf 21242383) (lf 21242383)) (node (lf 25816289424) (lf 8739492364062772) (lf 25816289424) (lf 25816289424)) (node (lf 6128983214411523092) (lf 12250872046604) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34425399532)) (node (node (lf 7656974857) (lf 8737700825816080) (lf 7656974857) (lf 7656974857)) (node (lf 16255315509) (lf 14521860114452) (lf 16255315509) (lf 16255315509)) (node (lf 48719) (lf 16241457651732) (lf 48719) (lf 48719)) (lf 205089))) (node (node (node (lf 37032581) (lf 197999) (lf 37032581) (lf 37032581)) (node (lf 5513169417) (lf 11979749609500) (lf 5513169417) (lf 5513169417)) (node (lf 34410429616) (lf 10188751906824) (lf 34410429616) (lf 34410429616)) (node (lf 65919723) (lf 16377544472614) (lf 65919723) (lf 65919723))) (node (node (lf 72205) (lf 14182424550424) (lf 72205) (lf 72205)) (node (lf 6319525391) (lf 7048854174194728) (lf 6319525391) (lf 6319525391)) (node (lf 16108059722890) (lf 9016976244481036) (lf 16108059722890) (lf 16108059722890)) (node (lf 31780467) (lf 31165806648) (lf 31780467) (lf 31780467))) (node (node (lf 28097979021) (lf 27700068430) (lf 28097979021) (lf 28097979021)) (node (lf 92725) (lf 8740317803096122) (lf 92725) (lf 92725)) (node (lf 36375) (lf 17611010111500) (lf 36375) (lf 36375)) (lf 17626476174526)) (node (node (lf 49100435) (lf 8739487532224528) (lf 49100435) (lf 49100435)) (node (lf 5660817894048293914) (lf 31730781222) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 117443) (lf 9023162071175188) (lf 117443) (lf 117443)) (lf 197939))) (node (node (node (lf 52236935) (lf 214393) (lf 52236935) (lf 52236935)) (node (lf 14105727497) (lf 14592978742300) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 8174200038640648) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6597710727469374510) (lf 15965762908202) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 4865508142411944966) (lf 34142485532) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 25682075279) (lf 8953895522463784) (lf 25682075279) (lf 25682075279)) (node (lf 16383207118022) (lf 6696319497816076) (lf 16383207118022) (lf 16383207118022)) (node (lf 16271069753) (lf 16381571008572) (lf 16271069753) (lf 16271069753))) (node (node (lf 11422415381) (lf 17483252431956) (lf 11422415381) (lf 11422415381)) (node (lf 15718443541) (lf 8740320487450702) (lf 15718443541) (lf 15718443541)) (node (lf 23374361) (lf 16799264466956) (lf 23374361) (lf 23374361)) (lf 201607)) (node (node (lf 25543128206) (lf 6344065068055576) (lf 25543128206) (lf 25543128206)) (node (lf 8202775069) (lf 28366108720) (lf 8202775069) (lf 8202775069)) (node (lf 27576869) (lf 16240656536612) (lf 27576869) (lf 27576869)) (lf 198973))) (node (node (node (lf 20573393543) (lf 13420736819216) (lf 20573393543) (lf 20573393543)) (node (lf 15966585309320) (lf 6555859302240286) (lf 15966585309320) (lf 15966585309320)) (node (lf 14112034373) (lf 12250336224264) (lf 14112034373) (lf 14112034373)) (node (lf 29139505) (lf 16245758402602) (lf 29139505) (lf 29139505))) (node (node (lf 27829018247) (lf 12805219316782) (lf 27829018247) (lf 27829018247)) (node (lf 12869137) (lf 7261747920015406) (lf 12869137) (lf 12869137)) (node (lf 28105872017) (lf 6696731814679564) (lf 28105872017) (lf 28105872017)) (node (lf 33355379) (lf 16245765218372) (lf 33355379) (lf 33355379))) (node (node (lf 77335) (lf 25807566864) (lf 77335) (lf 77335)) (node (lf 7664854567) (lf 28356669452) (lf 7664854567) (lf 7664854567)) (node (lf 42571) (lf 14312731080718) (lf 42571) (lf 42571)) (lf 203023)) (node (node (lf 84517) (lf 7259958260816920) (lf 84517) (lf 84517)) (node (lf 11197297449262110) (lf 31999188028) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 27577895) (lf 17614231334948) (lf 27577895) (lf 27577895)) (lf 216397))))) (node (node (node (node (node (lf 9735) (lf 216399) (lf 9735) (lf 9735)) (node (lf 12392097727620) (lf 13218338596888) (lf 12392097727620) (lf 12392097727620)) (node (lf 34276212411) (lf 31730793534) (lf 34276212411) (lf 34276212411)) (node (lf 61197991) (lf 31718406180) (lf 61197991) (lf 61197991))) (node (node (lf 20573393541) (lf 11976533892112) (lf 20573393541) (lf 20573393541)) (node (lf 25144678027) (lf 8948396622106654) (lf 25144678027) (lf 25144678027)) (node (lf 14116229701) (lf 31711064072) (lf 14116229701) (lf 14116229701)) (node (lf 25305976197200) (lf 12255704933424) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 7259959083474570) (lf 17068648362030) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25129) (lf 8739903875619886) (lf 25129) (lf 25129)) (node (lf 42563) (lf 8385581687526412) (lf 42563) (lf 42563)) (node (lf 128747) (lf 9023170124238928) (lf 128747) (lf 128747))) (node (node (lf 41759383) (lf 13215383698448) (lf 41759383) (lf 41759383)) (node (lf 5588619561984091158) (lf 15971275296780) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6237280849675981850) (lf 5992633124538388) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 202005))) (node (node (node (lf 68101) (lf 220075) (lf 68101) (lf 68101)) (node (lf 31052354215) (lf 7472851201331224) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 6905775927597064) (lf 34275679903) (lf 34275679903)) (node (lf 31332864681) (lf 11704605889574) (lf 31332864681) (lf 31332864681))) (node (node (lf 11279883) (lf 20418672664) (lf 11279883) (lf 11279883)) (node (lf 16009741) (lf 17480558378014) (lf 16009741) (lf 16009741)) (node (lf 8177645701663940) (lf 8599298724896776) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65399539) (lf 16799273904176) (lf 65399539) (lf 65399539))) (node (node (lf 21242381) (lf 14594750326842) (lf 21242381) (lf 21242381)) (node (lf 5516420955310679586) (lf 17068247806006) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 14872050501780) (lf 15961736376332) (lf 14872050501780) (lf 14872050501780)) (lf 130687)) (node (node (lf 29031214228) (lf 13218604936208) (lf 29031214228) (lf 29031214228)) (node (lf 16255314457) (lf 31730771988) (lf 16255314457) (lf 16255314457)) (node (lf 110800) (lf 16787446984724) (lf 110800) (lf 110800)) (lf 208165))) (node (node (node (lf 43326085) (lf 216433) (lf 43326085) (lf 43326085)) (node (lf 7661178377) (lf 17477328719900) (lf 7661178377) (lf 7661178377)) (node (lf 102083) (lf 6203737748031496) (lf 102083) (lf 102083)) (node (lf 65918635) (lf 9023576803957798) (lf 65918635) (lf 65918635))) (node (node (lf 19364385924) (lf 26218093596) (lf 19364385924) (lf 19364385924)) (node (lf 14910508559) (lf 13219148100648) (lf 14910508559) (lf 14910508559)) (node (lf 22827235316748) (lf 10189288777740) (lf 22827235316748) (lf 22827235316748)) (node (lf 65400563) (lf 17617720998968) (lf 65400563) (lf 65400563))) (node (node (lf 14317311563912) (lf 34141699107) (lf 14317311563912) (lf 14317311563912)) (node (lf 8201201189) (lf 17481641032776) (lf 8201201189) (lf 8201201189)) (node (lf 111255) (lf 8176262159829004) (lf 111255) (lf 111255)) (lf 131839)) (node (node (lf 16005645) (lf 11977602119704) (lf 16005645) (lf 16005645)) (node (lf 25684694683) (lf 14525355555882) (lf 25684694683) (lf 25684694683)) (node (lf 118435) (lf 7329778860313636) (lf 118435) (lf 118435)) (lf 212277))) (node (node (node (lf 52252295) (lf 199555) (lf 52252295) (lf 52252295)) (node (lf 23800925833) (lf 28504533020) (lf 23800925833) (lf 23800925833)) (node (lf 19172871) (lf 6907837511914504) (lf 19172871) (lf 19172871)) (node (lf 34288279215) (lf 14316489177130) (lf 34288279215) (lf 34288279215))) (node (node (lf 27821153931) (lf 26222869534) (lf 27821153931) (lf 27821153931)) (node (lf 32123999911) (lf 7260510969424942) (lf 32123999911) (lf 32123999911)) (node (lf 107089) (lf 8385169370662924) (lf 107089) (lf 107089)) (node (lf 6777679273082794040) (lf 16795500060732) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 28628560531) (lf 6132545443344400) (lf 28628560531) (lf 28628560531)) (node (lf 5552520258781471764) (lf 28355622920) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 56994505) (lf 11289068849166) (lf 56994505) (lf 56994505)) (lf 209815)) (node (node (lf 8139281) (lf 8947708622027800) (lf 8139281) (lf 8139281)) (node (lf 8471211567) (lf 16795918460976) (lf 8471211567) (lf 8471211567)) (node (lf 64344805) (lf 7330466055086116) (lf 64344805) (lf 64344805)) (lf 222127)))) (node (node (node (node (lf 75397) (lf 214357) (lf 75397) (lf 75397)) (node (lf 15692243223684) (lf 7049401782529048) (lf 15692243223684) (lf 15692243223684)) (node (lf 25954180767) (lf 17623358165075) (lf 25954180767) (lf 25954180767)) (node (lf 60657319) (lf 16243340901412) (lf 60657319) (lf 60657319))) (node (node (lf 27017945737) (lf 12526289710096) (lf 27017945737) (lf 27017945737)) (node (lf 16103756350602) (lf 7259959066123294) (lf 16103756350602) (lf 16103756350602)) (node (lf 5911824443228325896) (lf 15961199507464) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 25305974612016) (lf 13080339183664) (lf 25305974612016) (lf 25305974612016))) (node (node (lf 4464141) (lf 25817073204) (lf 4464141) (lf 4464141)) (node (lf 23802499729) (lf 13218614373428) (lf 23802499729) (lf 23802499729)) (node (lf 108227) (lf 6697144131543052) (lf 108227) (lf 108227)) (lf 66975419)) (node (node (lf 41758343) (lf 7048438636105744) (lf 41758343) (lf 41758343)) (node (lf 13081309170838) (lf 16795909023756) (lf 13081309170838) (lf 13081309170838)) (node (lf 128715) (lf 6907426805663764) (lf 128715) (lf 128715)) (lf 212253))) (node (node (node (lf 18092549) (lf 207203) (lf 18092549) (lf 18092549)) (node (lf 8104935923207842) (lf 8740313239693336) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8950050334530718) (lf 8383519566338056) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 16042568028328) (lf 22295900198) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 53287563) (lf 13423691717656) (lf 53287563) (lf 53287563)) (node (lf 6589011471) (lf 8951007962242078) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663880) (lf 5780013988191244) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65399509) (lf 13080607619122) (lf 65399509) (lf 65399509))) (node (node (lf 23794622093) (lf 26893914147) (lf 23794622093) (lf 23794622093)) (node (lf 25146254995) (lf 14182030810170) (lf 25146254995) (lf 25146254995)) (node (lf 48729) (lf 13075507345420) (lf 48729) (lf 48729)) (lf 6886012574026480702)) (node (node (lf 79387) (lf 7471888054907920) (lf 79387) (lf 79387)) (node (lf 10985778092986392) (lf 28362962980) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 52837) (lf 15962810120212) (lf 52837) (lf 52837)) (lf 204071))) (node (node (node (lf 51726981) (lf 200053) (lf 51726981) (lf 51726981)) (node (lf 6587435529) (lf 14591904996380) (lf 6587435529) (lf 6587435529)) (node (lf 26513989) (lf 7329637663262728) (lf 26513989) (lf 26513989)) (node (lf 29152847) (lf 6908254392180778) (lf 29152847) (lf 29152847))) (node (node (lf 37033092) (lf 50415132) (lf 37033092) (lf 37033092)) (node (lf 23802500775) (lf 14182026091560) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485732934) (lf 8384069859026956) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66973415) (lf 15968447265852) (lf 66973415) (lf 66973415))) (node (node (lf 47000211) (lf 14183106911304) (lf 47000211) (lf 47000211)) (node (lf 15717393957) (lf 17070934782036) (lf 15717393957) (lf 15717393957)) (node (lf 126663) (lf 8177086793555980) (lf 126663) (lf 126663)) (lf 131833)) (node (node (lf 16530959) (lf 25809664024) (lf 16530959) (lf 16530959)) (node (lf 13081846043802) (lf 15971283161130) (lf 13081846043802) (lf 13081846043802)) (node (lf 124611) (lf 6204153822991396) (lf 124611) (lf 124611)) (lf 220471))) (node (node (node (lf 9804456457) (lf 211867) (lf 9804456457) (lf 9804456457)) (node (lf 31319216805) (lf 17069305270300) (lf 31319216805) (lf 31319216805)) (node (lf 60658375) (lf 12112896221192) (lf 60658375) (lf 60658375)) (node (lf 17486886575278) (lf 16790399776810) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 27824824975) (lf 17068644167710) (lf 27824824975) (lf 27824824975)) (node (lf 32128196263) (lf 7471892081439790) (lf 32128196263) (lf 32128196263)) (node (lf 10892382737) (lf 8174200575511564) (lf 10892382737) (lf 10892382737)) (node (lf 9024343486091480) (lf 32005741628) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 28635902613) (lf 13214578389008) (lf 28635902613) (lf 28635902613)) (node (lf 32930876053) (lf 31730765832) (lf 32930876053) (lf 32930876053)) (node (lf 127705) (lf 11701385712654) (lf 127705) (lf 127705)) (lf 198921)) (node (node (lf 20003) (lf 8737289582694424) (lf 20003) (lf 20003)) (node (lf 17062196783) (lf 28374507576) (lf 17062196783) (lf 17062196783)) (node (lf 62245573) (lf 12254093272100) (lf 62245573) (lf 62245573)) (lf 209221)))) (node (node (node (node (lf 75399) (lf 210263) (lf 75399) (lf 75399)) (node (lf 5299825684777029154) (lf 7260782894543896) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684700831) (lf 17624163474515) (lf 25684700831) (lf 25684700831)) (node (lf 31773225) (lf 16248978067492) (lf 31773225) (lf 31773225))) (node (node (lf 7047339141565572) (lf 26222862352) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16015915) (lf 13219145479198) (lf 16015915) (lf 16015915)) (node (lf 31327621831) (lf 17610473240584) (lf 31327621831) (lf 31327621831)) (node (lf 125557) (lf 31721551920) (lf 125557) (lf 125557))) (node (node (lf 6581132809) (lf 17478949076020) (lf 6581132809) (lf 6581132809)) (node (lf 23802237072) (lf 14594346100788) (lf 23802237072) (lf 23802237072)) (node (lf 15725791765) (lf 16241455554572) (lf 15725791765) (lf 15725791765)) (lf 67499757)) (node (node (lf 7656975881) (lf 13217531190288) (lf 7656975881) (lf 7656975881)) (node (lf 16930540702870) (lf 14525348215822) (lf 16930540702870) (lf 16930540702870)) (node (lf 47701) (lf 11702189970452) (lf 47701) (lf 47701)) (lf 210207))) (node (node (node (lf 9710085) (lf 204137) (lf 9710085) (lf 9710085)) (node (lf 86569) (lf 25811237916) (lf 86569) (lf 86569)) (node (lf 34410429616) (lf 7328125834763272) (lf 34410429616) (lf 34410429616)) (node (lf 120427) (lf 14315952306214) (lf 120427) (lf 120427))) (node (node (lf 44906123) (lf 25812611096) (lf 44906123) (lf 44906123)) (node (lf 14911036967) (lf 6415535471877160) (lf 14911036967) (lf 14911036967)) (node (lf 61710027) (lf 8172551308057612) (lf 61710027) (lf 61710027)) (node (lf 64342709) (lf 8386961177345074) (lf 64342709) (lf 64342709))) (node (node (lf 28097979023) (lf 27699223587) (lf 28097979023) (lf 28097979023)) (node (lf 8527149196461202) (lf 7472855764734010) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 42567) (lf 31712114700) (lf 42567) (lf 42567)) (lf 17626477227246)) (node (node (lf 41760403) (lf 14594336663568) (lf 41760403) (lf 41760403)) (node (lf 8202774059) (lf 14522670142502) (lf 8202774059) (lf 8202774059)) (node (lf 118501) (lf 17612083853332) (lf 118501) (lf 118501)) (lf 211245))) (node (node (node (lf 10231303) (lf 203659) (lf 10231303) (lf 10231303)) (node (lf 14103628297) (lf 25817016348) (lf 14103628297) (lf 14103628297)) (node (lf 15696547384002) (lf 6203875186985992) (lf 15696547384002) (lf 15696547384002)) (node (lf 33349167) (lf 12254899627050) (lf 33349167) (lf 33349167))) (node (node (lf 10611334667) (lf 28496930844) (lf 10611334667) (lf 10611334667)) (node (lf 25682075303) (lf 8739490753450024) (lf 25682075303) (lf 25682075303)) (node (lf 28105873095) (lf 6274107029604364) (lf 28105873095) (lf 28105873095)) (node (lf 127609) (lf 14319978842172) (lf 127609) (lf 127609))) (node (node (lf 7121154581) (lf 17070130262094) (lf 7121154581) (lf 7121154581)) (node (lf 15719494197) (lf 8951013599386696) (lf 15719494197) (lf 15719494197)) (node (lf 111193) (lf 8600948529221644) (lf 111193) (lf 111193)) (lf 197891)) (node (node (lf 25677344399) (lf 17062862796824) (lf 25677344399) (lf 25677344399)) (node (lf 17205014647962) (lf 17620550615082) (lf 17205014647962) (lf 17205014647962)) (node (lf 117349) (lf 6696735035905060) (lf 117349) (lf 117349)) (lf 208185))) (node (node (node (lf 4758336132710927364) (lf 219519) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8174891678910600) (lf 17070915889180) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 60657287) (lf 16241454505992) (lf 60657287) (lf 60657287)) (node (lf 29151793) (lf 8386960103603242) (lf 29151793) (lf 29151793))) (node (node (lf 27829018251) (lf 26222874664) (lf 27829018251) (lf 27829018251)) (node (lf 8385998717799566) (lf 14594344527918) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 41489) (lf 6274519346467852) (lf 41489) (lf 41489)) (node (lf 17625670865112) (lf 16248984883262) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 7471476828873860) (lf 11564209944592) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16791892478100) (lf 14522663326732) (lf 16791892478100) (lf 16791892478100)) (node (lf 48733) (lf 9019312975142926) (lf 48733) (lf 48733)) (lf 206089)) (node (node (lf 85667) (lf 6556270813797400) (lf 85667) (lf 85667)) (node (lf 17062194719) (lf 28371355708) (lf 17062194719) (lf 17062194719)) (node (lf 60132005) (lf 15964957601828) (lf 60132005) (lf 60132005)) (lf 218441)))) (node (node (node (node (lf 99979) (lf 218455) (lf 99979) (lf 99979)) (node (lf 24607806119) (lf 14182021897240) (lf 24607806119) (lf 24607806119)) (node (lf 34275686047) (lf 5990982246471688) (lf 34275686047) (lf 34275686047)) (node (lf 33481412297) (lf 16386953894948) (lf 33481412297) (lf 33481412297))) (node (node (lf 7048439728771716) (lf 14594739316752) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16012813) (lf 13769706606622) (lf 16012813) (lf 16012813)) (node (lf 31325522569) (lf 8387367857063944) (lf 31325522569) (lf 31325522569)) (node (lf 16271059509) (lf 16244149356592) (lf 16271059509) (lf 16271059509))) (node (node (lf 4463113) (lf 14182432414774) (lf 4463113) (lf 4463113)) (node (lf 91699) (lf 13219151770678) (lf 91699) (lf 91699)) (node (lf 6128982939130169364) (lf 12250873095180) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 67237108)) (node (node (lf 14955017) (lf 8948807059921936) (lf 14955017) (lf 14955017)) (node (lf 7664849433) (lf 14522665423892) (lf 7664849433) (lf 7664849433)) (node (lf 65119) (lf 12251946837012) (lf 65119) (lf 65119)) (lf 198949))) (node (node (node (lf 39129733) (lf 205711) (lf 39129733) (lf 39129733)) (node (lf 14103629349) (lf 25813864476) (lf 14103629349) (lf 14103629349)) (node (lf 67207856) (lf 7328538151626760) (lf 67207856) (lf 67207856)) (node (lf 62248651) (lf 16789862905894) (lf 62248651) (lf 62248651))) (node (node (lf 7610893) (lf 17068642594840) (lf 7610893) (lf 7610893)) (node (lf 14910510631) (lf 8948810281147432) (lf 14910510631) (lf 14910510631)) (node (lf 21269005) (lf 5780426305054732) (lf 21269005) (lf 21269005)) (node (lf 33354359) (lf 61896760) (lf 33354359) (lf 33354359))) (node (node (lf 28097979017) (lf 28504573524) (lf 28097979017) (lf 28097979017)) (node (lf 8202250803) (lf 8951424037201978) (lf 8202250803) (lf 8202250803)) (node (lf 6165082517612825622) (lf 7331424906542092) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17557085609150)) (node (node (lf 49100427) (lf 8740312165951504) (lf 49100427) (lf 49100427)) (node (lf 5660817894048289818) (lf 14523476500522) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 117411) (lf 9023574388038676) (lf 117411) (lf 117411)) (lf 199987))) (node (node (node (lf 39657095) (lf 215971) (lf 39657095) (lf 39657095)) (node (lf 14107824649) (lf 25818592284) (lf 14107824649) (lf 14107824649)) (node (lf 15696546595972) (lf 16240112323592) (lf 15696546595972) (lf 15696546595972)) (node (lf 34288293583) (lf 31719977002) (lf 34288293583) (lf 34288293583))) (node (node (lf 4866635141830415366) (lf 12391424747550) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32128197295) (lf 7049267296364590) (lf 32128197295) (lf 32128197295)) (node (lf 14321487285390) (lf 6907425731921932) (lf 14321487285390) (lf 14321487285390)) (node (lf 17345860153) (lf 17618526308412) (lf 17345860153) (lf 17345860153))) (node (node (lf 4973805503337735172) (lf 17488084270200) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8201194005) (lf 8951426721556558) (lf 8201194005) (lf 8201194005)) (node (lf 31765065) (lf 17623898193932) (lf 31765065) (lf 31765065)) (lf 201987)) (node (node (lf 25543126158) (lf 13215385795608) (lf 25543126158) (lf 25543126158)) (node (lf 16021021) (lf 14526162438192) (lf 16021021) (lf 16021021)) (node (lf 30722629) (lf 8385584908751908) (lf 30722629) (lf 30722629)) (lf 203069))) (node (node (node (lf 22720877191) (lf 19344930832) (lf 22720877191) (lf 22720877191)) (node (lf 87595) (lf 13216729550878) (lf 87595) (lf 87595)) (node (lf 9816541705) (lf 7330599735944200) (lf 9816541705) (lf 9816541705)) (node (lf 33870417) (lf 16248979640362) (lf 33870417) (lf 33870417))) (node (node (lf 27829026447) (lf 25815451182) (lf 27829026447) (lf 27829026447)) (node (lf 25135) (lf 7472854154121262) (lf 25135) (lf 25135)) (node (lf 54894225) (lf 6907838048785420) (lf 54894225) (lf 54894225)) (node (lf 33355371) (lf 16248986456132) (lf 33355371) (lf 33355371))) (node (node (lf 8139287) (lf 14587878455312) (lf 8139287) (lf 8139287)) (node (lf 8470687271) (lf 28356671500) (lf 8470687271) (lf 8470687271)) (node (lf 63059) (lf 15962004813838) (lf 63059) (lf 63059)) (lf 204047)) (node (node (lf 13914661) (lf 7471064494922776) (lf 13914661) (lf 13914661)) (node (lf 11197297448213534) (lf 32804497468) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 29150759) (lf 13078728570916) (lf 29150759) (lf 29150759)) (lf 218445))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x634854a6148fdb0238f7b056819d3c6d0ce3de4edb3b68f193f4cc023164fbf3f6907e42948bf22288bd3eec0c21184f830fa9e913d6cb6a3d590d24154f3b4338f513b0c3ea0278bee1064ebb3b08f593accb6a3b39061243d07e3ce47c731e8c7e2ca47072248b291c0c3ea2fa8d2a107801e19b40a36419ec261f9e961c08f7e63484c21c1993216b83ea0288416023985214f99191c1c7023ae8705028dec261f8bea65387021309ea22f589567b599066508dba2eb8b6e3df98d2243993601c88820fa845e11880a2030986e05387063ac99321c698fe0a58d260048d461f18ead3dfc4c20fa859e3df84162db8b727af490f130890e0fa83e20f998d263f859e3df84162db8b72117865a2584f7f005801a1188b821474ebb13083ea1d88eb2634859e25885162dc801a1054eb31da9919258c59e146490f0fa9ea610447071c084c20fa87060239ea610547c743390991c1d8527b0987e1c084c27a899361c1994e28b8bbe641991a65183922f887c63ef8ec24288d4a36b8dba6508c0e31647071c084c20fa8bea105801a0239852646853e65198d2320859e1474703646870664c87026538bea0fa890e1d8876663f86d67a3490f0fa98b61c199323f498d23df99061bf83de7b0987e3ae98520e4890e41e85aa169994a61b8bfe02b843a3d48eb23ee87c5243d8b6641870664c86fe1c0994e2fa83de7b0987e0fa801a0598416107986e11b84de1b580ae65098fe25882962434ec73b18f8141ec3ea1478c826514f7f156858a1619e853aed8b6641870664c86fe1c0994e2fa83de7b0987e0fa808e0568416107846e13786d665098fe2fe82961928f7e3ae8f5610b855a162851e32299493f4d9061c1993262d86fe1c0994e2fa83de7b0987e0fa85761da853e614808e105841e11b84de1b5994263f8bfa0a5842e243deca1924707651991a1c0994e2fa83ea5b5890e634853e614808e105846e1c0994e0fa8bea14f9852023841e1b598fe1db98b60f799061be9ec261f82961928f7e3ae8f5610584de6508bfa3f48dbe654886a1c19e893f4c7026538bea62d83de7b0987e64183ea14f9852023841e1b598fe0a586fa1db864a1d58ed33de90ce3e8490f32085a2146851e38c878e540470362d83ea3f4870265084de2f584160239ed2614470716e8632097853e614470364184922fe8dba2ec9ec261f94ba30e88f67b58d4a4268eb23d4990636e8bb21248bfa52e8c3a23d87061c086fe5b696d23489936220890d348c88a0278bee22d490f24388fa29f90363b4900a439994641e90522fe8bb20f796da2f88c9631b8c763208b6a65298d25428d223399e7a3968cba25a89a17b5ca2a28b9936788c88a0278bee22e54bb6418dba2ec9ec261f906a3ae909e3528a2a28b993641bc88a0278bee22f4fd362d9ec261f99063f4846e13799422ec8dba2fe9e2228a8a2e64d888a0278bee22e88f630e906e3b18faa52e5e2362d9ec23f484de650990636e8bb211b94ba3e98eba4278d4952ede226414fd37b0987e6419ea264d8bbe28b8fd26508dba35284924278eba3e987553f4d9467a899367b0987e28b8bd63f498fe0fa8412105808e614991a0e4801a34b96d652e853e6344f6b4338f6952ecc82148865a29694b97b4d91a14f99466349ecf3208c953f4c3de7b0987e641829634986fa1948f7a3ac8fd24269ece7a899362208bbe01c8a2e35188a636b8dba23d8c666505ecf64186fa0f78d267b0987e0a586523de8eb23e8846e137994236e9e2378887597b0c3ea02599462f8841610784de19e86d21b7994263f994e2ec9ec17b2cf567b1d0d23df5ec334983e6641846e13084de62d99421be8dba350909a3ac8f523de896200386517afc4627aec02a1475eb72a3872d7accace2945eaf34a86717aac5a21455ea72f899457a8c3ea0278bee1055e9f023818d7a6cc9205c85217a5c6aa6465e932fa9e8f34a8672007841d7a2de7a61b5e8761b994a0599e83322851d79fcaca2d35e7b0f880ae15e84313cbd0de3cb42132f78e39083c20e00a821164fc0aa2fe8431555c4f613a8bd6315550305c8b2931acc6a5408c2e5554feb4248fe9633cada2808b4d4f0d3c230a93c9542d50a15f994a241993d542d8d224198cd31acc3230a9509319cc6a2db8c6579dc5ce79ccc8a33657035c08aa979bcc8e1475e6b1eb8e233898e222ea5e3f78f83c2799c37201249632fe8435255c9622a18955798caea0d45e5f2ba8355796d0d64065e570dc8175794d01e42f8f21404c9722724ed73b59011793c9f6792c8da2715e4723689f626f5e433878e75338ce123914cdf32285251e8cce22e08cdd0d6c3661ee87790d1c35a2a383451e7c7a22c9879d78fc31a0db83c178ecbce3155e370dd83b578cc6421c35e2f049895978acac61d18dc92bbccea7744a5f2828a5e2bb8a39789d446593873658c5e2361f83366415e1f055815e2ca589b0a7866d613d89a019805a613589b66f80526265e1b0228191) (ReplayFast.packedGroup 6 0x417c3f2654505b0fc9905413c49664f49630fb896110ac3de10a46530f98651193c3e619346570f98655192c3e619244330f7843110ec3de10e442f0f7842d142c3e214248a722088a528fca0a28f49a32ce89a128eca0a28e4a332828a31396cb3e39643a32d083a1397cb3e3974e572cf8e55399cb3e39949ab2ce89a9267cb3a26749a72ce89a5100c3da100503341390313fbd04e3fb401342b80113c3d0ae3c34ee742b8ee540fd0d240f4eb74348eb5415d0d24274fd74348fd53c2d0d23c24f434348f413fed0923fe503742f9035414d0be42e503b43590393fdd0d63fd4f8f4358f8d2c3d0de2c34fb34378fb13f2cfca420504b3f290753f7cfca3f74f034128f013bbd04a3bb4fc741f8fc53ead07e3ea504743390453abd0ce3ab4fc34338fc13bdd0ce3bd4b6b4168b69411d0522da50434178b6940fd0562da4b0f4108b0d40ed0462c34a7f40e8a7d40dd03629f503340f8a7d3afd03229f40133af8011809cbfa10dc3de10d60231e1851a2e48516807c03619c5fa30c383b5398cb3e3985e2b3609e2904fc3f604f58b70fc98b53eec3ee3ee5e830fc9e817abc3f67ab4f831b58f811c0c6d61c05e773059e7579bc3f279b4cdf0fc8cdd107c3ea107441b0fa841922bc88a22b48bb22288b90a9ca260a944130fa8411105c3ea105440f0fa840d119c3ee119446b0fb8469145c3f214544630fb8461117c3ee117445b0fb8459296ca1a2964a4f2868a4d295ca1a295497b224897922cc88a22c48b722288b523cc88e23c45270fc8525146c3f214645230fc8521147c3f2147589f028989d19cc3f619c46770fd867519bc3f619b466b0fd8669626c3f6626481b2069fa17a2c3f27a2556f0fb956d7a6c3f27a6601b0c28349805cada2d460132b78b51803c8de2aa600b00b82ed801c1c601260030769fff0dd88360ee5edb01e8129367cd9e7b65ebb3819eb97fec6ba1b29be97fdca2e5f34fff4138ffd7badeea3fd5ff340689197cdc3ea7cd4fe73838e0a2ea4fcf42f8fe53cacfce3ca50db37490b24378b3e4368e597fbcd967facd623795ee33808b3e1f58d8a3964fb77b88fb50d6ce021f583597f9ce8e7f05fe31d09fdf3608dd17d1cad67d15ebb2129eb928dca0a28d5fdb2269e017f5c8c62484ad334790ba42f9089294cad22945fd30fa86e57f3c89a2465fcb1b99fca1ba4ecb004904a3b25f4735c9f457f2c0961055fc72a883497eacdd232a9faa430502741390257f0cae22d4500343790017efce123588e3d7c2ce127c25fbb2cf8d7e7ee5eff0fc9efd7eeccae3468e627eddefa4214a532868a517ecca6a29987157ebca0a2ad82ba34f8b3228e5fab346908f424908d7acca1a35c9eb1357c83e7b24a533578a517d1ca1a7d15fa743a8f774248f751c8df8e372471f1c78aa61c85fa33689f997e7c3162b5834d7e6ce927da5f972868d722945f9326d820d7e3de5a42d5f8b04380fa0125f872ba834d3e5cf967e0d0d63ed5f7f01e81953e4d0de3e44cc33308d997dedefa42c5f77231902f437902e29f4d9b3668d9e2ea5f7318f870d7dbd0ea403d0924035f6b3818e717d9cd7238f5f6334b86e97d7c63e0c0870d78ccd821ce9e317d6cae27d5cea62d4435b19083597d4ccfa74b5f4f20f9e357d2ce8e2d45f470b78a517d0cabe30a8dd17cfcc0e3175f3b78780497cdcbd61045f332029e357cbc3720ec4f9b42f8f99363cd923638ba97cace1238f5f272098e722c983b57c8c08a0b880360675f1f1609d317c6ca1a2944a4b2868a497c5cc767a4413f0a7866904ec13a005813d7c4cbca3174cc73308cc62ea5f0f196879d7c2c65a1e95f071cd870d7c0c8160c883b5071c37207183b13e7cfce3e75eff320851d7bed0de4365ef72cf8d8a1fb8e597bcc8da2575eef249901b4069eeb4358fe1407d0be4075ee720b832278d5ee343590e17b4cade7b45edf0c3834d7b6cc0239b5ed70c5834d353cd4e3568ba93cdd04e3cd4f1f4358f1d7b4ce9e2d45ecb0c39e3525dc37e25d8b297b0c9727915e8305685ce7a04f5303c8c1f3d490ce3b74c1b3078c1a2aa5ebf3228cd57aecda239c5eab022819d7a9c15a0635e972f28c597a4cbca3255e8f097818d7a2cc820568521162c6fe2ff85897a1c16e2ca59531688c8214654bb0569ea9068c3f652e419b066801a068594f0b9832a1d7594b2b98aa9641cc163229eba11a55730fd9905304cc1226f556f16c8c0e1348fb955ad56e55a865a55c59370f194fd64cc3ca4e759070a786da7ab458b0f68476162842d62dc16662d58ff3028951639de1e06758b7169851d61fcf3a3cf586f11f98b55b6c29e02282e15b5cbfa30e56d32388049542c88228b88a5540c3f62e08b9211a802e19d54bb00a803611a8b8619d50ab2b38aa93b3c09a29182f137ccece42a4de33788a8a37c50a70df837a0124eaf3ab8011428c5ca030851e2e0846941ec37a1e950630f786fa1934eb73ad80110ebc3ae08040a364680a2639852e)) (q (ReplayFast.packedGroup 6 0x32098b589bc5da1474f971cd8f957facea27fa626b35f8e8639561e334a866d84acb96878a12a334626701e825a828626332689c9897c93e2f4808622e600b2aca009896c29a0588049822ce02822625732a90ba362a0b5894cad604382da0d2624f3499061892cc82891cbe2325624330a91a5718c5aa1475b9362e9bee6e4848e62858bb718847612998b9718d90a11e9c6188fc8f63155b832f78be639258af30b9481621d8ae128848a12e988562bdb8212b847e62b5b836e0988d733dbda1539a356ecdbb27349c0a14a9d296ecdbb214b85426ed5bb36f485367285ba3322a14567bd9ee7029a6a1519d2967bd9ee68a854267159ef153854a6f459af66b9ba272b854e67b5ba314d853a68f59af6e89be214f99ad699dbb2701853a6995bb314f85366705a037339a021539bb188ec6f20a7867588dda6e703853a735623388c853e1539bb988cda0a14d99c988bc01a00d82e588ac01600b82e5889c47e1229bc9888c40a35b86e5887cbe2105621b01b80760199991885da4a36f9a79104cbea10462137019a661519d25883c08e103620b1dc9a5d6e1c02206359d76e19c6686f99d5084cd6a0848a49881c5aa880cc8a1465b831259b8187fc4da1035f9b7e68a8a7d561fb2f8841187dc08a0bc61f32cd818a0e561ef2b28b5180ecd7e80e61eb024a0a1879c0960278a4d878cb8a2e58cd9877cc02315a1db2dc8cd9875c3f60fc879e486499f2c0899d873ca4a8739f19874df1a292829e873c09a0b844471118c21872c01606461c725c8049870cb823155e6702280922935b2b0cc9b2929fd00e29f4e7b86a83be0ee831e79941d73668e79072c1ca075804986fc08e85c61bb0548209330ce723308e7586dc3760ee61b32a38aa225661af2e48d7586ac36e0c683b5743c52a7434fb73bb90710d6c35a3ed9ee1869c96a269605b0c7a05942ec9e625a88c642e606f279896a81b61a30f19561867c9fe2d55f770c19f75853c30623187e68535f273a69f25866d6be32c9619865c81e07683bd7c9cb522a28a8e7c9503340c8dd1864cada280895d863cada2808b59862cb92325614f06da10b85383a1802cb2e226a1096e7ca8e2d459ab66aa00a6e79c9615399e9802c52a151854267d5b9f14d853a68659ab8029bca66a853e6e7600b80299a61529ba9861c52a1509cd5860c53674b600b14c852e66d5df32e18d75432c0168024f170258edb2fa841d240ce8632b9df123ecc2a424434328288fa405902a796902e3b690b60d089023734a5f06983a128fce0a390494302688bd23eca0a2978a3e25083423c58eda40b90ca23e494323f891240b90b2373492f250892e2aa4c0b3028c062aa617f2799eed85ecb2e263a06a28e61532f3a15185dc5361509ca985ccbe2107616f34f8b2e1c850f32268a353e7cf9e43c616b7de9ee13e5c30219087d6362835a3e5870d0bdc1260c59e5d0bac2f600782e9859c01a04b61632aca06d857ccae398615b0598049855c10a01250770599075854cbca392614f3cc89a9852ce021f78e59851c15a147614302d9ed923ec8fa373613f201886d84eca8626e608b1f7a08984dc3767c26133023841d311cc463138ba984bcc762ea612b2088e71849c61a21b451314487a9848cc0e0058465847cbde22d611b01281eb0dc81ea0ec611730a8abe35f8b3e25a88c632a899e402900e43190ea2bf8e55844c2ba6db610f2b8834d842ca3281a8991427d09e263610728ca0fb7e38dc1431cfce40d89220bea0f940cd0324314dcb1ce8dc9840ce1e39f60ff2a7895d83ec0d60d560f73029e3983cc8da26e60ef0c5835583acb0226360e71769e71838c09222c60df2319931836c3c2835c1e607c8049834cc367f860cf0468345832c2aa0358345831c11a0d55fc72a19fc5312cc4a2ea60c30c3835582fcc7632560bb2258d2e2925ebb3a39eb982be0ae39860b740390ea3985eef2268b2e7bb8a351c8c72228e60b302488b582bc1a61f283b982acb3e0c08d8a40c90ee39560a72679f6e39560a30548195827cada2d3609b021812d825cda22128e7d821cd7e821609320fa08f3878e713ccd00e3cc608b32b8e5d821ccaa39560832c08e5581fc50e1ea607b00d82e1406d01a28c5fdf1d19fdd81dc08622c5ec30739ec181ccade3a78b4981bc89a28d898281acffa40860670cc990d7fccb2e2269ff228d60632b29f49817c99e3438ed73b590957bac91a7ba8981816c31a01260570efa0530ec8376215604f2f988b5812c1a60a160477e38a31810ccb226a603f3818e75410ceca4105f972b29f9580ece023965fbb3a39fb980dcbd222d603310f872d654d952370602f30a892580aceae3c15ffb0278bee1075fbb3689f69654ca76246593f3818e6d64cc96a26759071b484ca1ca50df196871d435d00226750d302688b5433ccae1fa8e6142fc43e1c750bb32a899d42bc07e0218a4d428c982267909f4008ff1424ce867ee50830f3993141fc6c67fe50770fc90a1) (ReplayFast.packedGroup 6 0xe88f328554b0f25a90022c3a46729b99318e9cc2a8e964630a389b60a0645f76186be6fd645b86c83498f5cb8a2e78daa8f564572de8b8a315518b2e2888e2e5889246247232ad8721261cb022616453136a415913cc2a7f6644b0cd833e7bb5b836e088ad911cd7e38087e24366443025841990fcbda7b3643b35fa15d90dc09685c623b88e86e590cc152080642f0a78671908cb7e2e68c95907cc2a907618b2b2a04f7c6a04e8de5b4b184818668b4b772dda1892bccc82148499313e8c46908498b2628af226458836209b4990ace9290064272a28a8e1ca642313e84ea3039e398fcce9a8fc641f181909180dc93680d641b3ce842926cc9b22ca444b2a38a8a1caa35211248e3238810a25664172faa305620c3360cf9881819c3366d85b4b8199b49904cc82146640f2fa8419902dce272a85426f0640723a89c9900ce0639063ff07889c18e7c74e8e7604730d8b2e226a045112c44a01263fb07e80498fdc80e7905f733e69f718fcc80e21c63ef1f8a039250cbde2504dcb3608dc98fac4ce02d813186bcb7286b46e30fa86e18f9c8227e661a7140877d42bd0ae0d2531f30a8c2e4c7615732ca1a583ac01600682012b4cad23744af72bda0e97eecada27d88da253895e021a155437c82a43748472119fb9841cc2a2af8b2e2268d3e8415f6b3a39f698f8c96a231a3b18f7cb4e2a189c58f6dbd67f79ca575acd8235f965172cdcb273a9d6a1db9da172ce3da735876672c63db1dc876a75863d72238a1e2aa601b2b582ce80660472ada0458f4de962f2a2ed8f3c5b616b8e7d8f1c65e8f163cb2a08a9a0d263c70c282a58f0ca822a6834d8efc31203463530fd83ee1ca5fab23880d1047c11e8d6a35162bc95e2548bd222f51b301e813146bca0a2cb9039435d1ae46c8049406cc2a62b4d3732a8d363468a624359085371ced63464d3735f9fa92dad01a246465734d8d321958ec62da489f279889e2604a673718a663755eef2798c2a7bb5f6f35f8caa3989f6e86960478118dd5831c31683163b72d48a8a8ed63bb20d9e356e7db9e0ef63b7381884e39c63af279a3ad8eccd7e3808caa82963af2cb889a2b19f4230a90b64309e5a3fa8a360cc89258eac96a8e9c8c681763a32b689f62d3639f2b182b685b639b0c888420ef63973d684318e4cb3e7be902e2bfa3718e3c9fe2d38a862a389be2c883b18e2cb2e43c63872e383ee0fc8b9a33485e98e0cc2e30a93d585fcab285f5eef2ac9eed7fccab27fc636f2b1a36d89dc27e8ba58df12a98dd893c68a89350cf36290cd0c6c31a0ec61831aea2757f7c52a8604be72b19fdd22ecbe622e6143133a141718cc8a71861ff020a1fd84dc82e84d54bb0fc94b9416c5ce416637f0c39f318decaca2934f171b78f158ddccaa2678e5d8dccd7e39661c727189c223aa1c542aca1a42a50a325a90a18dbcd821d18dcd8dac3760ec63670c383560719f898d8cea687b635f3a89d973588e49710dc4276586ae1b09bf1765dd7e77886b67035c437659c421a99de18d6cb8a2de8c598d5caca29252132248b962238b8a27f921226f612b222888e2e28b7a2b68a0225389520488c5970cc3ca46d52130788cd626e518b33589c9456c4da1054b272c98e41440cea67f08b5643e89fe8d69f562b68a8a7b480262e58b8a2de8032315918a4848cd221f8626188827e45684161189101484cb8a381a12a39b518b45d83c68d5517745f8c2a45d515b45683c646251034408cb232a9211440d95a722847a70c50fb43e91520f3910143ec3c60f290f98d6d1aa0f191798d5e24246d6353222888e2ba8959699e1b27975a036999a0188dc53660f623388ca2351e3c78e2ca49eb27aa0098d3ce123905d0f7439be18d0cda28d0634b1379fc98d1c4de8c263430c58aa981bc89a4a058bb0568521073c1ce25c89bd621cb362b082b281b4a4762198ba2919bee12c98a1291d8ba6f448bb29188b9823c83a8234c4b3108c4989bc166322a26d85acac685a9fdd1c4cac636083027f7874642c8f921c4633f005802a065633b024a3372f788bd8ccccaa5a5632f30384c22f5841600584618cac6d21e963275a98cb65a563230569efd413c3de413587f61f8401850c272850631f02d81298c6c3f21488b960126317008819d8c4c08e887630f05685158c2cbd68c1c08e1056303303845d8bfcbd6138a2fb02084158bdcf4a3bb80e98bcc0f23bb8f498bbcb8232562eb13986398b9cc0e7a562e325181318b7c3c645c62db30384658b5d546226953d8b4c3ca4dd629f8a7954d8b3c7e258f4b632d88651116c0c211662cb1fc96698b1c0b611862c302d84598afcc0e11862bb02980f18adc21a02980e98acd87e8a362af1f895a98aac7ee1f5952d8a9c39e06e62a302aa2858a7c7d259a629b30584618a5c6fe10b629302a84358a3c0ae163a2858a2c33e03a62872ff84318a0d54e0f294d589fd2de4c383c64be627b02b8bfa10c62771aa86b270558df12884ae6376273))) (q (q (ReplayFast.packedGroup 6 0x37b525f31284f930fcc3e37b51af3c5a436391506b2898a2219b4ffb3988a768dd4f5b32a960d37fd57606d959d37ecaa21cb4dd3226a02d372c08e7a94d3b2baa45934dc7da58f470728787052c3c53e72a4a6f2de8b9e35d46e30fd86e1299df464db4a632ba9e2d110c4428ef4a5f167879d07bc1ee8fe49873f59069235c61234748cf204a125227cd3e7eb9f8e299477f6509c2611e9c85195c77e43841af83e8a3903ec0fa06b8a5e2338ae27f98b4e75a89ce27f8656841a4b25a846572978ae203e9fe62d389ce27fa3ae2cd88ce75a8abe06b8c2a19588d6227a1165a49646833889a1fb82aa8e2818a261489f5a8969a227a0cd195cc2a298a1165a4926e59192761954a6375a8abe2d096a2594969a28283061d08ff9233c0fa06b8a5e2b89fe62d3a0c627389fe2338c2a8459692234e0ee7b580d60aaa17d233d6a256a969a7b58c36227c8c60aa9ff1043cd3e28c40fb06b8a5e2d08ae27f998ce2d3968e49a92625a189ce27f8d7e2ad96825318caa25a836203e96420c187ee3cc9f6e39895e606990e24399e5a46b90527eb8df638090da589965a566837a046a4ce18783560a08a9a0c49f3903ecb2e2ad8d7e831959a30b80fa5899aee81740fb32a89ce83b810e03e889e4218d0d227d26249a9efa2c38e6238087ca59690a67c241af2348abe34d8a5e82d8ad67f99e7e75a89ce27fa3ae2cd88ce11b8a6e42c90b64308f927be8ff63fa81ae845926e59192760c1873a1fb90ce7bda3921c58e622c08dfe37e889d06bd00275a8abe4a5928e5a68a6230a88c625a81ad29bde7e2739fe675a8ad67d18a6e7d0a1161ce964529bdd6a92b9f41233dd6a2af88d630d8dd2430908e2334a632d096527dd9699235cabe2d095860c18f59234cd36297a0b62d09fe66339e7e75a968e497926659089ce27f87ee53183061ce968281f9f6e0d88b3632a896a2988a6e23488d606d8e6243890e640e90523e68dfe37e8dca436871634ea39534dca5e2b583168948d3623da04e0aaa0b685b9e7e27389fe8eb836284090b63c7a1f1424c6024246103297a0b62b5a0c634d9e7e27f89ce2afa10235f8dd2845959d840ca5e2b58d360c588f685ba0b6831a25281382aa79f89ce27fa3ae0d89f468408dd63c8a1f18ebca5e535a11653263ab2398aa987cc7c287c616f7f98a5d34dca5e2b5a0c67d19fe66339e7e5a389ce27f968225a959a6bb8c2e1838d3582dcad67d19fe66339e7e58d962627389fe8459629374cc361d28dd181fccaa82d9931817c2ba85b46571fb87421955fe33808a15247d00a3f3891d43bd0a681f8049436cc2e7f84f3732a94c9367c2b228e4a5f367836263390da50e89e630a8abe8ea944a817943e27f9e7e2d394422a1889a28c8d2e2979426338a4aa76b838e0e2898a81aa389297c89a2af8b421f88e028dc90e243990ee46b8fce3cd896624689be29e8a5d817cc2a279896a2318caa81763ab633943a30a89e63818e8e7d28b562a289fe39b943e326a3a9436c3c63674f5b56a959e35f8afd367d39e2b182fe2d08d9e5358d7e63394c62bf94ca27f9e7e5338e3b912a3ad2bfc9e642e8caa25a88c6402a0a62bf9035367d39e2b198ce3a394c687b8b5630a89e653389fe2cb889a532896a2319ee91dfdf821df48cf1838d1d232cd9e91e9e3a38e489f23388ca2278f59329cae283148bb02688b9285cd7e436437b0b28379284c83a268df4a2a29f69228c4868a841b30fd83f21e741af83789a22848a16227891a3298c9e06b81b2228491f23189d2247601b8068049936cbde2f68a493b5ccb23b5604302282e5410c9da23181b681048a32289041935c7da57d64470c183a1842d0e6811d05237060431f68cb284250f3231a041195cb2e2ad8a0a0c18d822d08c36811a0d2911903242c90b62328f927be9e5a1c3a37243c8dfe19564d302c8049834cabe8344f5b3d6a285142c58214263c701684010dec37a8f164cf04482d60d164cb0308201931de6606460df274a0dd930cc2a8ea64bf40289a992eca0279f64b72b88b4d3b5cd1a3b589a9375cc2a2af90523758a767d04a332798a31927c74a92764b384596918b3c7ee8b364af58d873a594610358d874a56a5aef589874a566559330b8c2a56646570a58655408d6421d095993fec8c640c4a332cb889a30a8a31396cc2e564498740590227be8ffa2618e5963dda3663d821a6bb600f369a00d20ccda220ca10192acbde22b4a332af8a3162bc8da27e98ad929c1267984d6f35b8d562ea64a335f836a1f88e02911a37243890e67e0905237086ae1a287797f3c9e67f359532b689f62d24a3328c90227968fea42d9951927cc2e299649b1eaa49732489792f9cc2a2f964932db8cd97c6caca7c6648f2b688da27d89515b4c88e5b460bb10f90dd375d0523f38dd682e8919922ca6e40e64873688e6d920c9fe79f647f14a9c1991ecbca315647725a91ad91cd04e02a8f5191bceca3d8646b30a89e63464f3327581b6) (ReplayFast.packedGroup 6 0x7d58a8e7cc483f20f89a1802c18280248cb38188c9072c1ca17b5fef3a78ade7fb499f23189da32a899e89a5f072109f5d3e7cf9e0c086427c164fb170863193dc1820e5648b92290e193cc1fe7ff64ef2b69f550c1c3063cc5b1327f9b11924cc76924a0bd879e1e63b64b6b2ac889a27488c62da64eb169a1011b6cd2a1b643130c483558d2e34a1b964e74b898b1938c09a22c64df00f80460e08705932c3d20e864b334ba02d92bc3ca0e8645f87e8412392645b3a09fc18ddc68a8dd644b15e80ae79ea44306e8f023d8643b0ea81626c7db1e08363fb09e81998f1cede03a629b16da2998edc33a01580f58ebcad6292602b80aa2598e5d04a30e550b01c9509437c29643763933ce90998e3c0aa2fe849610d475b1be87597cfc4d27cf5e8f0549e8d8dfc5be64f4d4728a8d45456c08245661a7062a1a53edcc3a3ed80f58acc1860629301869c1864b05cab72a83b185ee0d678f611b0c3a4ce6f983560d38a0604082ca846612716ca4c97f8dfe21c6610b076a3997eccf9a7ec60b75ed97b21be97717b7cae27b7605320d9ec928dc2b228d60131f78df57f8d016400a0dd367cb323674b072c1a1797f7cea62d54eab3aaa0117f5c1120d45f8f1f790e27e08df5321cc8625e5597725886a7384e671f78cb63808e6553ec9b61e847db53e87da1f7950d53ed4fa1fc95957d7c30e7f55e5f2faa0b5763c3f60fb871d755c376387883e1ea5cf32d984356e3dcf26e384961df5cf30fe84ae1df58d373c8912634584f017984d720cade2d65c1777a9ce215f9c811d6c68a1d6472334f87216f9c1267975bdf7a68c827a185216d4ce0e3255b1705581911ecc3f60fc87b1659cc6613983453b5c1aa3b5594b4dc860657c58f368c823e63c59332e486754dec22a087984123ccc324de40bb24c80ba23c58672f0a3c54e0d86608f99651f4d5d654587d257149b30ea89b14dfcc5e3168d96652536f2f7a11e22b809a87b8e367c6535f77793532bb9dc54d1dc0e8619fde725533735fa10a8fb531300786754b8c4a61239b8941fdb1641fa45d1b0c6c26f746971a59d593b4ced21a286b66f84ed36fa869e7554d671379f351d6c75a3b4a375261c0562ec891228b88a62618c392c2c30e8da4a7764c8a7639543a37b4937e359936e4d1880e4e08e867b4937e2c292e24db8d664d188024d48746203938220193361f293120e890b278a8d2e7ca53474db88724c4cea64db52ff3a9887d44fc7467d0513b2a28b51359d13a44f936e4d18d664df92fe6d49d8e4c452ff4d1936e44f913a4bf937e359cade3aaa35e3588d6630152ff4db8ea67d692e24d792fe1ef83c64c4a07e76287464d453477b4937e4d193126d4cb0a6f992e14d1dc164db913e44e83222059f5e7f592fe4d1936e4b882ea1d382ae3a99b517d7d36e763df263a19381705cb0a4b89c164d492e24d1935e4bf936e3e59f264e04df70d987be8694b0b7d6936d0e8defa7f88f924db8d7e8dca14a3988b0a37d935e76393520e893128df880a0dd92e27d787a5763d36e2009d8d0e8cf923cb83067e3858e0e85fe34db8e923a8938290e937d7f5cae2379e1266d34c0738f8de23798c063f941070c481067975d673f3833e7f55c174c49be70f192fd359cd666d0cbca3785b3f1f79fe13eec5ca3038fb93efcbbe3ef5b132b88b593efca2e5428fbe352492f24b8c65218cb8231746c78ac84011afe052218469b2728a051a4c3ca531413300a801a04c468f1a4869a1af86c21a39b411a4db121a49c161a89be11a4c6921b19be56c4db126c686966c846bf1a69b3e1a79b691a6c6ca1af869a759638b00a801a04a637734986518d9cbc21b2806e100616f2ee8401437c6fa85b4a5f11d840121bc802437865a297886d3fedefa4008caa26a839e3fe436f0c383568d9826a0db83b18a5c31207483b1896c2960af625364b891276f46db1b69899886c96e2725f6f2759f6d85fc3ea0fb84e93b0cec21068bd6256616f3ce8f1a8a4a1572d98651849c3b6841c3560d380b201fa259713c0822f58419675dc5e713853614f99d5840c16614560fb2898a1a0bc50af2b582da42b60b71b7a441817c0a6014821a03c59cb81799c929aca6a29e8921820c7d62855d87120a295323cc8e1485d5b7619be675986a67565d878209c161a09d85820c67e1a39bf526ad0027be89a981fc81621c459b10985996c7c9ba27088ea08059bf02b856a10c597f8869b1e65f807266f5b1f018806a6c7605f81785421519a6d817da2e1539d2d672dbd6672854a703602f3818e8e38f5f8f36287157ddcc8e1465eb70c3a0526d349ab26a89a629da0817a9c1de8e35b4f0c383bd6c5db466d386c26c55e2f0ae87c26635cab0dba365721cade3a58b51324cc9214743270c987256bbccaa59a59433a3a3b5540c9d6855471b2aca3890c6c36e0c641a31c685c61e181a25408525431cabe43143432b083414a5c9d6845528f7ad8ded49bc4d218d4ccb33289c9499cd92)) (q (ReplayFast.packedGroup 6 0x47647733348e861dc5147461884636b834204791c245d917a474a12a4428182009803e0648a2a2e580462e29f5a8fc91560b98cd2451517b7f882b27d6915545dcc9a45d8caa47851773a6a3f5451c2b266748477b48845397c4b612a988d247c62284f4847211811e4948ae224791de0c39ee6357a3d5247d1024a248470d0891e2114c3738d99c9247d1b645fa12a4a898860b892b5211d1462118e5e45f4847451884670c91dd211c11e494803e00c8b0a8148209047c3427b48c3604788464779f264af8caa7d68ea67d5a1ee45f8ada4ad891e4a84e5f0f491b52bacaea222888e2538952049a35932dce028214c37047834230d9f5a3a0a1ee3a18e821d88526460a0163974c370478026011803e00c8c367d68cb60b890d532dc3420478c367d680262e580462e28cb633491760b992ba3a98caa6df838a77a517704790337d682e132dc11e1d8852530dc11e7b48cb60098a2a0118c360b9811e7b487620d08b962e28ea61498cd293b877391590320ac918245d877140cdb7a6df8c2a32a92a532dcea693b888a91591a68909fd930ddf5a04745277c98525211d102047477332a9e150b8c88a00980468dea35635c82e11c4ca1e2238ad68d0411f1c49fe604791aa44b4713047917a44b446b0f291a1047c46a7b4811e3a391ee4a2888a0098b8a2de80327f0a18e87b917249a8c6204da06e30d80e664e411f7b4928a4a68e860d09ed24a2929a1c48d7e380846a1dc811e0c38ae249aa3d623189d225aa10a8298cb648047730d09ed24a2929a11a91ee0098b962e28b7a00c917284a8c5a3348c2e32a926a04d80e6656471347380fa47391a23a09fc28b7446b7b491d644b846a45c928a2b88ca67f08e8203e91ce0c39fe68f5446b475912e7b4928a1d8846a47380fa3a1929a149ce06937446b7b4928a211923a1d1830236087624888ac6475912e0d08b3a2e5803e49ea45649a88c611a852607692261dc97e240c446b0d091d644b9ed24a28ac6488884648e874649e926a231a4560c08b3a11a9202076861e48985e610887121dcce826e747131d183023608ac640c87125e6877260152271f2884e4a68e023a18a1511ad28a48e8d820d08b962e28032156846a336922549eded284a522732c8b3a915926a7409c8a60688c6276857a40da4bd211d222475912e7b4928a1d883422e5803e2e2922623da456211a10a48085263368cb21409d01211d1ce0bf904248088464a6924b3a180f948fe37a3c5a355410c36a410522749a9ed2475a12a44b5223475912e7b4928a30aa12a49a51d745e9fe646ad1720f491a145ec3427b4928a4a68caa380a26a4388b962e28cd20858b3a009803e4688366064896a0608b365c690393e7c7ba48845e317882091b0dd5a3e786c23b44f9f75686ae3b44e5f46e92ba62192a5247c89a2ae9fe283783322474b9f3808caa39743430d0927929bce121c1c3761c143430d08e127d6917a1c191aa0dd83c647543430d092b27c993250d0ded24ab9f5a45e924a48f83021d18ea629b922636080462e786760098b3e46a8f9e87ba0164aa82e64a79f620d0524b7d6917a46a8ea60f1a07e4754a6f29ba3624aa4a6f4929ed219e8a2a29b92ae34f802601191aa0bc82ba1ee9b694cac4e2713532744091d53e7c88a0aa82b28de92a936dd69a32c95f536ccf9e36c8db67459bee1519a4d3e7cf9e4c98dbe6fd8546696532770d85466ab4f9f7528dbe7464cbb1ad986529fcc7232e48d702584151c3e4ee1f2932a2358826207960629f8e8680e90e63e6905220595ca3629f5a7d58ea64fd8aae0c087463e79e2a436870e56f8d2e55e863e3928e3e8889b5129fc81e2358eaa93b9601235c81e20988d629f933e7d69405235c8d67b49f5a2078e8629f933a4fb9401235d4924ca8a7e205881e1f288d64c989f22ac9ed27d695d24faa03a03790e63f38dd1235d32a7b890e64148d8a235913e4389e5a5248ab22079ed22268b2e28d94a1235d32a7b890ea42390e2796949229f881e57895de30a92ce27c88d5578df5a7b49401577c30e1c682aa84354938d88a7e20783a25249f5a4ff54930f4949d501d4060f494a54fbc3d2528532b202881e29f932a7d58ae24fb83d252455db63895cf08d98693d6c152872a1b929fe50a207882629f9ea67d596122b68aca581961a62194a529fcf5a3a0a18e87b9ea694288162079ed27d58aae2cf8e86574960258396160c08d8a23190ba2828a7d3d6e50a20288162078f5a5708d8a7b49f565788ada2b295da38e95dd3d6ded27a98e02942881620788261e895ce209881e1e88816574960e3d69f563a9982e2ab8ada82a88c658055cf1f2a37243990ea414900e3a9a18e76695ce2f995f9766ccaa42e95ca1d19d99942df5a202881e20993ee5019ea64fe9ed27d58ea65008ada2d593f63a189ce8f85fcb7f49fc9941c3de2ff8eb1940d8961219b896d1e5026d1833e61e65030cd833264064ff0e3838a6654f9f3628f9e7b85f33) (ReplayFast.packedGroup 6 0x114864a0f68bba85b86463cf52bb394884a49d8c9a114800e5db8b162a5a2c68b08c0e5e784aa47f8e7e825886a53f52773268452003976e2c58a962a097ae39b92768b18c0e5e78dee12a8dbe56e52773268b162a58e6e11496c612991ff56c8cb255f484b003976e134979e2128ca333997ad212c00e5db84d25e7846e19284ce5b1805a85b8f3e2ee8e5232684520f68b1a2c58b122a58a9a2a083560cf864621a8e7e45d93cd191cbf63268b162888a262a58db639f8ca257a91fe5458c9e411884a75595c619d86465754ca33268a962c58e7e2888a263288cb249d9542411884a755964619d965e191c6465e052b332c9699394ce523268452003976e2c48a922a68a824ac89ca26e826e18d84ce5b183560cf8cae4fc52b33948cae32a845257a51b33a08ea32a08b51394ce525e38a824ae4e5332684522c68b162a687ca1ea83b639487de3a88caa5474ea35e2800e5db8b122a489ca26e826e849815215396ed394ccae5444453003976e2c68b162c48a922a58a9a16da3ce16c85ae27297225e383c21ea84520e795324af9539114c00e5db85ae16c978e5c8839e003976e2888b1a2c585ae1ea8a265e2978e1d9978219d845611492b21868a9a16c83c22a48b1216d89ca5e98a968f391b2541955e12a92a2394979e7a58ea25eb51b34ac86221868a9a003976e16c8b1a16b83c25c885b65e98a962c5a3ce5e2899a5e592be54384aa129854e5e796c65bb894646c52bf003976e16d8caa5e952b3003976e16b978e2c68b162a685b20f097222a48b1216d89ca5e98a968f3839e5508caa55352af09e8b4d483c33e4974d5f09d81992f0c8f6244a0e25e44a5f029822e03c46a724495ad193c22a03a400f003864b1a99789003c4762868a5e3d28eee0038bc62f08bba5e497a25ea979e8cea25e5bb96c601980aa08f80f203a88f60ce88ba5cf400f2978f4a3bb800e11d8a82193979201d864a5bb8d5e1be97820fd92b24aa96c602a920e4ab85ba18c92bb21a8b514abca5e3d28eee193979201d864a5bb8d5e1be97820fd92b24aa96c602a92ae094977d4acc476297864e5e480765c886c65e9800e35786f65e292b24adc5425df52b32a68a822d486bf16f886a39a86bd4abc4768a2520f085826203c890a5e54d5f19296ee2978f463ea84762868a2635787525cf832a810506b22694b522cc07e83e464f3d3904a3d28eee11d8a1a289906a5bb80664ab88b25b180aa08f920e03a864e5cf48b3286a25e5e78bfa4ac979622c88f630e8cfe36e97ae5e88e365ea48b328688b14acca1a24e88b14abc08602696c65cf80aa08f920d41aca1a4ab4a5f286906a297807601997925bb92af8ce97a141aca1a41a400f286800e41acbc65e497a28ce96ee192c54e5e2400f0038f5e3ea8f563d08a962a684221cb864a5e386fe11d8a1a2898a5e013806e5cf8752193c32a0b9400f2a58a9a108872e192978e1bf8476286800e3c68f3e193a02610d979e2d78a5e01d805a5e4a25e5b1464f11d8a1a00080aa297a16e5b18bc65e7a25e5e4464b19e868241a9781003d78a5e386fe2a58a9a108872e11d8b1a2c58a2228986a61ea86765e08766192864e0039cf14aac07a2878a26054a4d14a9cdbe5eb52a314d97a14a7d7460ce96cd4a5d7420ce96c949eca822ca520f11e805a1ac833a8bd8a5d482cc1e03a52074378edd480c99a463e28e41fcf623c081bd3b4c52e69b479368b9ca614f9d2d1b0c5465d946b72db8b72335420300c803e08046af41f86ae8609b1a1ad9b691a5c6963b49d5900bc02e00d82011a5c6961b046af41fa1821a986ae6c8478f1e4878d460c4ce460515f0a782e5444d18e047888a00980327b49f4a3a39fe6483a3a22b288ca2d5915e481920a27f8c2a226911204b80de64e518f4849112480915e0f4918d480df5a48048a72449945178c91222940c3054826226d80c21784fbf01c8fbd374c9e637451ef3a191ed497c0528ad5103095910132dce8632d45278fc85252dacb2e2da4443040844128dcaba28d525b3a79fbd32ec4a632e5253035984d367caba367524f2ef9509462d18a0475213484811d492c1729254c9305c8c9148ecb2e260499349789912bfcb3e2bf52273a19295374cab637441af2ad81ad488ce868ec51ef275a3e1478ce867db51d72cba161470c4561cb51ab01ea0a1466c33a03d518302da29945dcb2a2a683b5451c3f2006803e0598e790eee10214583720ee5103094823e6894d5f0cd8751211e45a03e434335fa045047c342047884644091a1211c34221191020f2929a492912d047c11e2e58b8a2849f4a3a38cda1dcca8a64f411f047924644083432118dae04783420098b960118b8a4518d5e45d919a460925a0b8924e0b991aa805877146ac11e45d8ea649151837c9924545dca6e4514d5f451884636b830e4608d5e2b89175357d14635791830479f5a491517f40290e6267517b360830240b51777b9a3d5455e0922a99f4d451d1ce4519032)))) (q (q (q (ReplayFast.packedGroup 6 0xbb80021b797aa1048a1a0d4a33a5e48bbe22082be1b4978234983e604a977e0fa84ca114976e5e98bfe1f68f5640f8c6e89146530af800e5d582ee00086de5ea841228683528ce97922ef88821b4978234983e619e83ea2888a1e2a58a8236b8dea3128d42132845231b909a5db97a62ff90450d4c00e5d582ee00086de32842bf0039756104a3125e841cb00397560bb80021b797aa1b4978234997862c5867a04a977e0fa81ca8bf84ca5b1976e4188ec63918f5e11487da5e941cb11b800e5d582ee00097861b797aa1b497823498412023867a2868a265e78bb236e8d4237c8fae65340035e8841200397568c480020bb8a962a6978607286d65e082be8bf84c65e7976e1ca86fa3588e364a9964d0afd73e00397560bb81ca1b597820a58b162c687ae00084125e29786286a33a5e480728c4846e19e8a9a2a096c60d4833a50987be3588e360af94465eb8f0636f90de5e784ca5db41cb5e18412286a33a5e4800e5d5a312000973e2a68a825ea865228b8bbe51087520d440035cf800e5d5841202382ee04a977e0fa8a1e2868a262a58a9a2a0978600086d65ea86521a9979228b8bbe1cda3121d483527fa945e36e979e17f861213284524ff81ca0e8475311b84120bb867a04a977e00397560fa92aa8bf84c65c8979e5db8dba2f0a392352473700397560bb80021b58ca11a9c00e5d5867f286906d000d73e00086530cd9785000c6a611b867e5cf97820a597860bb867a1cd976e1be87523e88fa63ce8f1a3c286528968b6600084351cdc6a619f841200397562a68a8213184ca5b1835222c979e19293a11a9c2ee00397561ba8bea8c1841119fc8a25cf441304a977e5e2854a5bb42ef00397562868a262a68a8210482ee2868a2602082f1104d78a2898a222c58b1a10487ae19b87aa20087365bb97865cf86aa0e494ad19cca9a2a08355104ca22289867210487365e196ee5e0978a00397562a58a9a19f872a1a996c602084c6103441310487365bb48b32868a922a0906e2564737003975686f97a1104ca2228986725e0978a003975610496c6020840e131976e5e186fa19f978a22c973e0e494a9104ca2228986725e0978a10486a7035978a00397562a68a825e186a65cf83520e4833a4e446a72868a262a68a820bbc0960d582ed104c67e5e1412b04a96c600397562c68b162a68a821a98f162fa973e1cd84169058412005978a5bb86d60e497821eb97860d4833a4e2939a12384be1d9976e5e7939e5e3a32e204a2d91cdc12a5b1800e5d586a63c5973e015846e13084de5db97865e780aa2fe87365e489124668ede3ce84361bd86fa1c097811cdc0aa00397563c5973e0158a1a7889ffa23d867a1b5919a48197811a9c12a00397562868a962a097aa26186a611b84c2137976e5e1979e37a8bb236e906e5e78bfa5b180aa00397562a48a825e4895a017891230e906641c8f3a3bb843603d87361be963a1b497811a9c00e5d580965ea96c62a48a962a09ea210597925e18bd65e78dea2568dba12f86a5261d78604a96c65cf805600397562868a9a2a0833a0d48dfe11b84c2137976e5e780aa2fe8bb236e89865e49e2223d8fb537fc12a5b1833a00397562c58b122868a922a59ea25e48a2e4f6848e12f976e5e7a32e55b85b68f397a6272946232a945504ac00e5d584da2c5812a797915a2f88e45328cb16391412b5cf9786003975602084da2868a962a0915a8bf9ea22fa979e5e497aa37a8a2e36e95b6124976e8f081292f0cbfa66f48a30e29789212c6ca1b147db15b88a1114cc02114400f00397851c9c27e2d3464f2a092ad192ca1a2f0412b2878a260fb80b60128b1a2c4a14204a826605d400f5e2800e4ad44532888a1e2f2a12d003c64a003976e0fb8a2228784525e98c1646096c601684a61938c762ea8bae2f28bda100979e5ea8f4636e8faa0cf875d193d2a25e246472c58e41116cc763364453114800e5db845a193864655b979e1c98cea5e5472709b8635191c64e11686463268452003976e2c48a925c889ca1c9979e303a2c65b184a637f47272a48b1232689ca5c8864e116864611484aa37f464f1168452192800e5db846e13384d25b1979e016a16e3d28cea3bb97961c99722029833e193472709b8631116c84a191839a32684525e2864a003976e2c68b162a58a9a2a0886a5e38e7e1ea839e5c8956e5e784aa11684ce18996c60d5a1260cf81525bb838e08f92c1116c39a2a58a9a11687da1bd872655f87e255a484b46c97ad191cc9a003976e2c48a9219189ca55b979e3288a922c48c9a19189ca26e826e39484522c58a962128e7e21a8631212c00e5db84522a48b1227289ba55b979e12a884a133826e18c96c62c68b162c48a9a2a0886a0d591760cf93cd212c26e2c68b162a5845a18d886a7c08e7e5434647394845221292ba5b184a647f92ba5b184a6394884a49d8c9a114800e5db8b162a58e7e21a86465e7a30282594f632c9505191d2ba5b184a60168e52) (ReplayFast.packedGroup 6 0x3a98eaa8638b4257f93d52d0df562ab8ea68638eaa2069f9a8f987721f28f32326a0de40290520f1952a55887463608c2a92c8dcd205cea62d09f267d59ed27f7a0162ab89ce205943259f967a59b8d7e9329ea659d8c2a0cbd17e2bf90523f38a6a0cb9f41205dfde2738ea68059ed27c98816513946251791ee5159ea60e8890256b93fd240c81e07f9b9d205c3662cda4ca7d58a8e3a9a0167b49f267a9a1961e88be65aa96be5ae960a30a87de240a16a20596552f9dfde2738ea62ce896a2f98e0232a982e29dd03a40190e229d4be725a9fde2738ea68059ed258696b65b08cb28e94b4354d95323a98b362f993c62d08b9f515a19e56c4b432d0896a27583065188e0232a8b9e508d0e243a903a403a4650c1c81a7e6a3e650887ca0c193fd2f9e4ca3a98eaa863a19e2f9960e57fc3c655891ee5544be73a9a19e5838ea68638eaa4f587722069f9a8f98c9a1f28f32837900a41483c654a8be65584f3355495fe0bf8f31583c3c655655370d8836654d56072c78b221e9552b0f1952957ecb1e38f55e3062898d577c70e6e755c7571945d574ce8659e55cb3a196bd571ce8651855bf868945d56cd5b20e855bb7e3a0893b5c6063b552a753c949e18194ee536949e27c92a556dc9f290755b30f383ca4ea55af1f7a41d0efe1aa83583bd55fcb9a0124df71f38df543cc1b643c556b7b99545559cbd62fa8de9557c9ca047553b07f811d54cd5360f19431547d4628fc9431544c3c6551550f046a0c14f5c3c6559505b41693d5542daa670b854e7744afb8298afa82a4b9f1f88b9d488ccb625aa48a488434b2b88349287c3f20fd88061e742b728782b64e74d4f3538e49541ca1a79998e553de1723b68e4952dc01600a819d52adcda15c9add524d986610833a685546b38487ad501dd22688853e72753ef36f9cb54fad3ea738854a68453eb14c852e69e5347902934691f9d354d1e17614b9bd926ec88e22489ba047507b4d1907a6f5852e6ee507b861a3d9197c65e41e53db0569e8a3238e414e4c15a4e44d533828d5238f53b74ed9cce150854a67453b769e9c1a1519d354e6c03a8c54ed32cea4751e4c7924e685323b4539b735854a68251f700d91f54e4c07a067533f2868b294c9c02201082f14c8c2ba7eb9e5287c530b32b9ced4afe0d639e52bb34f81ad4adcad6292498b279889a26252af49e9f554a9c7de23e52a34a883320cd98c54a8d8760cf9b2d49dc3661955207145a10205b83b1195ce0214087de195a149292dffa8798a4947fc2a20e051f7007819d46ce01e148519b2faa131457c96a47550d32f58c591dcc7722d4420f3bb925d082c0b2083820a0dc9fa28e2445f06a95010c9c45e1188da20c9509b3a98871419d3e20f49321418d06241993b5418d06241992c9418c3ce418506741983ce0f192ed419d30a0f49469418c3ca4e2505b22693d93edcfb612984b26f44fb7745849e6fb4faf2b8a0c13e9ce9a21f434b0c38349343dfb63434dd38328dd1378c2ea45786e534dc51e324851a0df8b291f9e3e68fc85191f4c7d234d87ce1f9952d34dcd365494c4b3128de13e8e3564349f193c6c5da02c89b609a8f193d1c6d69034f1b05982093c2c9b62814c1f03a8c1e8a84f0714e853e5d74e532dba2ed385c26e2d34dff014a4710ebc0be0eb4df32f584de3164d4b84e8b4d350c9fe8ff4cc71728281075ce163868cc60754bc32b2a1cd17ac3ee0fc85e91a9c6a662c4b6787b82e9287c2ba0ab9441261c01a81e48b389f83d20f293bd228c3ca4dc47530c3a29680142b70ad94cd1cdcbd22f38a491a9c6a671c46ef7e283491b0c57a1609c791a9c4ae6e2465320da0d9192c2ea8444413174a101072c56e072400f104853200086c23209e92104800e151976a33b9761159c0ae91b442f605982a36e97e5104c41215297f5104c5328928001050c3f22888a1e3208be22ea412b1228bc1003c00e15297d9003c5320008c8a0fc8a962a6842e0fe854a89b86a604a85d6880851e1e1802a05097465fd972a5fc97d2003806212d83e60a597761ca856a02b8bc21be91f691b412b14c80020fc8c8a10b86a615284125fd97f238d8129104c53200083f2322842e1a9a26e1528a962a0841237a864a19485651a9ca222878c022f58ba9194d7f61948dba5ff46530fc84525fc464b1bf97e9159ca962a684221cb848219e8a22287958a1d5840a3e88baa3ce8bf215999be5cb44131ba9776104865a41645671599d850d4ca962a6835110bc546152975d104ca222898a962a6a20219d835317385d61cb42ef23d924d003cc7600342bf131a2c5072cbfe10b412b3409801003ca2228783ee30584622ea840a1bb8bda5d9400300397560bb80021b797aa1b497823499786104867a04a977e0fa8a1a0af846e0d4a33a5e48bbe07292aa8bf84c65c8979e5db8bc236e8f564158d41072c6520af81ca5e287be00397560bb80025e186de5ea84125b186a65e788b236e864a53746a70039756)) (q (ReplayFast.packedGroup 6 0xd2c30e5969f860aa8e662cd818234683b10c1c30e42b8ae22d389ce845835e0c19ea615443070d788f60d2961e58893427b88366438a18a3c783050d2c35e0d2935a0d6934d0d7c8428e6a1aa07f81f2047927285e434b35fa3d648d83be1f2834a0d98e0280e90e24399f82414868a1de434b23d8b4e273965e58f81fe1ce83b28628dd60d78b3606082aa316413f0c390ae2b88b4e27396364a4929a59a93d60ef965275a87ca1ce86420d2968e6339f864dd813e39981820ec9b1668e434b190873a2af8c2a7d090b242d90c23e48f8e3fa9e3229e8a6a24680d6225834a8d582aa1b3470730a81ad0c1cb360c1466b597a3a2596455358a96460d6965d07ddf5a58d966a5a9836607d845e4a98b320ae9fae34f902a7968f2a42d839692795aa32981824dd41f77d6966a0d996a657d8ae22d3830e28690ae19a81f65a3a3a2803a4ba0bd87a25a6937618d95aa1cd8cb21818c2e75141f74a692922b881f60db937507dc8f65a9929a4a4830e18185525a681ea8628b3606082aa0b3839601281f63c988ea0ec908e2c8a26291a466b59a929a4a4963657d830e7ad885659494fa86a87ce190866a07d92b275b40bb7b98b0a0dd8e121c19eca2b88b4e0c39f5a5a992a628690ae02e933d1a2cabe7d08c2a1a28dc11c8c74a1c853d70c390ae3cc523749092360d6921d4f1c35a59353ab21a9d11192c64a06d52a775a963659496a249fc73a1c84dab35fa15e7de90d9346c35e0e5403b00e9b85316cf220e5420f0838f491cdc7363164b93226941d267c842763899d031c9da30a80c5278e0769388349267db4e54e9f5d25ee5063d945532788c2a15447232cc82ba1c8416b2819e7d031ccaa34690864009efa26740bb26c816a25e8a1a2e08b9a2e48daa2aa80c602ea019488cb360d9891d47bc9ba87145e32ed85e1437c68643747733a3877128dcb3228d517f06d94cd45ec09280d513f170826e7e450f3543a119264e17e26450ef06c90ed437c48e4375093053a449411cb2290e50430359b8d40edb5e0e19a6940dd6d22575007787a4c53ffc22261c4f9b7fe923d213c84e075465381686513dbc7363154dc732a8dc642e4f330c588420ef4ed7369a3a91bbc30e07186ed330c88e224955d075c1d633046cf34b86cd1ecce9e87b46530dd88361ec8651399c2ce0b6a0d52f9c30e07183763848be68a58b2a55f897937dc09e2554dcf26f811d321d2120c38ae232193260d34cdf6e0889a76f4c872b8830e0769ca92f9c1de2c24b9f2f29f3d2d0c8c62749ff10b5c2d67f54b3b27690f12bdd0463b749df2f78955268d3ea74d48cb6b99f1e725431f0c79fa904cc07a04c819121ecc3234641f707a81f601247f32779691117c1b6117969d1c5c96a2758b3632b8b3e0d9a08a3809421074c1d2034445f1c581b623296a235f8e861fc95ee21e83a20f29546268a15e56d90ea5a1900e8e8845e5a449a31f287de7b2966121ecae26338b4e5a189fe48996911fcc7162b881b623296a23a1928249f87f2551a0522d396622738366268964a7b8835a439962e414887a8468b36568891e83496928e89685268d28249f9f051fcc1b623296a23a187f1232dfe61c547f303ea4ad1c5c1b6510969e2bd8e823a196a21c59156544471706d969e2bd8e865a88e821fc964a510a4ca381969e1d18d820c08ac686396862328c2a5449ea67d289a265087725a48a822a387ca57b8c9a2ce88c6071a0de3378c864028b2a3e690360ea87165cc857a5e64af706d87f2510a4ca5a7964a36083022b18af65a883c655198ce7a996862bf96912bdd69e3608ac63a3a18e5a188ca30a913e279982260790b2783917a27f88c65a44a733ce904d1fcc1b65a794421fc8e865a89eba54447f329c81b61fc944129cc1b65a794422b196620f483c60e895467a9a10a633969257b968630a89da7ae96a245f9d666cf491f3808b3e488487b7a998ce5a491ee5a147f30f19569154c8c63b541b77d681b50d0cc2e42443070aaa4f50bfc18a1ef850217f85523db8f723ec8ffe2bd8df506dc1b60bf9f2653c9f323a99ed2530a01653b94da47b94e67a989024a983a10bfc1b651c95b23a981b64ea94720bfa18e8678eaa7d594da53994ee2ab8c2a0c194c28fc9f2a53c8d2e45f8e860d0430741091ee527a3e653c41b70c19f3221e8ea60c193c61d8951e56ca19e3aa891e515945e4ff81b61fc91e121ec3069328ea68fca18e8678eaa7f789ce247887a29c93d60f18e865584a730f195be554a4c2556487b8668caa32b9609205ce9a20388790c1c3067b49f262058a72574967d29cc8160c19f267b48ea68058be6571a4ca7c99ed27a98dce25a8b3a7d58a8e86587a20d99fde2738ea62cd818a2d08e0232aa0de401900e40e90ea29c971a39982625774b4325a961a32c909e83743070c18ea62d08b9e4f14b430c18b429324dcf57296b92f9d6b63a196b12d0cea6867960d0c1d53254d88162d093c60c19ed25714b439329536) (ReplayFast.packedGroup 5 0xba8b360ae836e7d59fde80589fe2a3839686593ca4f08d7e4ae43971e89b7e32b8caa4fe436f869819a66841c702e81c67b483620db8b36117869e2b8839608598ce03e8a6a5a28b4e0ae89e647589fe25a96950e5c91e06283620ae83963c8901e7eb88a11a7d4464c8940d0dbc36e92098ce03e968a5a58b3606289e625a909e42e436f062819a2b28b520f29a6e38da4da82f8fa269ca3a232a93690d7cc7e83c4307703868275841f70a7a1f5071ded202e81f62b881c62d3845e2738306548954a0ae8ab634f818a2c193210c1c0ba07d81c62b8845e2d383064848a0227f8c86278877a1e89dba22582ba6d993260db43071179fc2066818a0d796324dc9e2e1849a1a69b86322dd8e3690da05290b830666d869e68f435f066818a2cc899e8e88ac2814835e58a96222bec3661f34ac31de87a269c499f066818a7f089e2698889678b8d3e0d79a7618c8f1630d489722696250d7e052267835d0c1c19a0629a75071cae22869e7e2738f9a2259212920a4ba192830e0c181c642b877a1e8819e81382ce2f99206292dc1269c853a73648972b8a1ee06688964c3817e69b8e36936a0be3e89a728e88caa55048970668ae23e6830618c99ca66aa4da7b343078148305192d54a550a11654f41f74ef944650381f651082ea0ad8d3e6db9b6a0d2ce366d841f75119e7e27381f67a998ce50f943a32aa4c107dcaca2d48a4a50392de066817e66d9a6e38da4da7b3a1d269d869e66b413f1f18c9502ec0ba2259f5a50688963a9864902ec0ba5069f5a58d40bb02e8eaa04f80ba07d81b67d6946650d83664c841f78d880b904fc0ba7d69f324f340bb5129ed255380ba5a981f604f834902eded202e4a7b374871929ad63203e9341276ca1a40148977b48895247d63203e83ca4d0491b87b845d225d6a603ea2d119ac32a19a464b8d88649036c0da4c680e64d940db03780da56648432cd87cf275891d1deccae32a95e91cddaee59746cf0f4930d1a2c32a1d39e2519ac1b60ba82b26db46432768ac23628caa2318af9166c3d24dc45530f493410efc602166435f35f8b320ae9fae34f927e40581ae58f9efa30a8cb60ef434b4a4929a7c192a50c1df5a0c1928a59992865a996324f593c50c1c30e42b9f5a04f83060d2866a0d783be0d6962a8e896250efd6468e896410d2c30e42b834a265811e2109d8e3cc434b265811e32a8d7e0c390ae2b88b4e27392360ef87ca39890e23c79222596834a6339359))) (q (ReplayFast.packedGroup 4 0x5a5432b89596950bac0fa4ef42bb7b9964d0abc96a32a89d62cf8a7502ec0ba0ca82ae2d982ba0ab80ba6db82b287b866a58b42bb0e582af02e82ae0ae832a0d282ea1b39f221a7434b3a9834a38b8e367c6962e0ac9746154a33a6d598e6225807a280a48e6d689d658a45530ac818a663434b3a9834a58b82b26d8434b2b29f1a38a95061a742bb0ab80ba3a985510abc0ba0ae832a0ab82ea26186ce0d29f22228434b0ca82ea1a7827a79f42af3a782ae0d2845e6d88e36247a1be1ab491f0629e2d0aec2ba02e48a31e499ca46b868b3848c8d166da4a6fa853a72d42bb3a9832a3a782ba11782ea0ab868a38d9b6a34f85991a2c32a0ba82ae6d842bb3a982ae0ca8f9a066834a1b382ba1a299c91b3caca2868e369368bc20a6813d1a2cea60668e9e1b3868a75f46cf3a986323e6a232169a3990d2c34a7c6439702e832a0ab8b666db436f0f195490aec3c61b341c736991c102ec0ba07183967d68ea60aea36206d818a69e819a8638cde50442bb3a99f5a0d89ed28d881b60ba82ba0dba18e8679fde2739322516915e514469f0629a6d0e5ded23a99f5a0e594164ee8d7e7cc9f567f7a0165028a8e49d93e6865890228143973a99f5a8d881b6) (ReplayFast.packedGroup 0 0x34b5a29886))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,14524141822477),(4,7154040715702963204),(11,11978433962127),(14,42803341),(40,14315832778760),(46,17478939867165),(48,16452050296461),(49,4512343262007856),(54,7050091143639561),(62,13213634720287),(65,52769415),(67,8812355686965),(71,105667),(74,20217631886863),(76,13766481746569),(78,13766483845257),(79,31869478042),(80,16317441463973),(90,28642480272),(102,73869),(104,25682597543),(107,1182775522678407211540),(108,49903267),(109,55673428),(113,15899748556438),(114,10351840516657191),(115,14321486209675),(116,3572702457211719815),(117,4620673727438872226),(122,27824827531),(123,3735818307338051204),(125,14592735259277),(128,13423693340815),(130,3717663103425519241),(131,10311773026261513),(132,17625800618197),(169,12252775786643),(171,2310319820614704666),(173,14594338744853),(174,8738943558021174),(175,15828877396617),(181,7612285319457925),(184,55936664),(186,3464334109466227224),(187,22292118931989),(189,27025822361),(191,5505491426845),(193,8315765907288629),(196,29031207047),(198,41756302),(199,7083487600906375),(201,4601777106135371943),(202,1173050365668121043565623),(203,310085868522050229983023641),(208,4476741065661993),(209,40183944),(210,2291114281317623413273),(212,16452322942635),(214,4512334934207005),(215,8390198668926665),(219,8738939655436825),(222,25146241683),(232,28491950096),(235,6732192562617994),(238,13081710778015),(239,5444222898795205134),(256,10280715587439108),(259,24203315844),(260,25684432527),(261,30645766788),(262,15692244011652),(263,30648912516),(266,10347922430381574),(267,16799288632953),(268,10351220965264902),(269,10351222039006726),(270,10351222040579590),(272,6978554304994439),(273,4439931887864602281),(274,2004972976303206110340),(276,16455825729186),(278,16455824940206),(279,33341614109),(280,15828877659782),(281,15829951401606),(282,26222804497),(322,5372203513187933706),(324,8812267649719962),(325,25010198154),(326,31455796395),(327,31452649098),(328,31455794826),(329,66946753),(345,2722085075703178204164),(354,10351841726713381),(358,11704359483448),(376,11406963394220548),(378,16380783058595),(400,2310319818867502617),(401,67229907),(402,307532360352482040672228778014),(403,28366414477),(404,1182384329753501452801156),(405,2310319541435784730),(407,17205419666067),(411,16654588274322),(412,55390856),(413,16655125669522),(415,55413413),(418,65885834),(419,16791486146613),(420,13769684041233),(421,32795871285),(422,4294794287253102734),(423,31712114717),(425,4185192348230111782),(429,34154072750),(431,4638122631760260238),(432,8385296055686671),(433,1025597568283200200196),(438,32931145365),(440,47531668),(443,1995748864086720455825),(448,32931145381),(449,1182775522676794757652),(451,25954172462),(452,17552106155673),(453,4512337619607069),(454,45656347156),(455,25549431974),(456,2310108438557119005),(457,29037503113),(461,8951012541390394),(468,1792258112626897789572),(470,1108914338067463811090),(476,130798),(478,14182027689583),(479,2143575159334322085929),(483,14458252261035),(484,31721608332),(487,25550480554),(488,34154060974),(492,127701),(497,31871313050),(499,4476742680737306),(500,6768205737049151),(502,20218437193225),(505,34286961323),(508,3826313670095573521),(517,34276210352),(518,66945719),(524,34288006839),(527,66942623),(528,4476740930648602),(529,13214712918559),(530,553542475641750233030148),(531,4620673727434933407),(536,16180409634984),(539,9020487260531375),(542,6633809821015760937),(549,7050092738808372),(551,2310107476485237277),(553,4258725757594931781),(555,30657319109),(556,13215385853981),(557,30654171780),(558,32935873173),(559,30657317508),(562,4293630996130062383),(563,17618138128041),(564,7612420598049353),(565,30645766805),(568,8177644760814215),(572,4474617616507621904),(574,2292091427099271215),(576,17620019797663),(579,204577),(582,34424793117),(587,4476242225764061334),(592,31865277077),(597,15970888681608),(600,16105368540839),(605,17211465496203),(606,5318266220830557223),(610,44582605324),(612,2264093879967028693128),(616,9019316736426044),(617,11759150178276366),(618,7444458926201937422),(620,4511002735713009295),(622,62496963),(630,17208916123789),(631,8354669894144648),(634,7982886953484),(644,66942639),(645,1182883750150548782136),(647,25953132195),(652,8812363819593),(653,23376048437785),(654,11970670340647444),(655,67233516),(657,8174891275718697),(658,8385584916651068),(659,29046966420),(660,65383060),(661,16796599290004),(662,32805062804),(663,4758337853920645636),(664,8176613566010009),(665,6767858239449104),(667,51213983),(668,26745981390345),(670,11985247065647689),(671,6597710726926195755),(692,1182775521851622846512),(698,17070400308889),(699,16248964162108),(700,31858448010),(701,4777833921411843106),(702,4476742680737309),(703,2310319545199137302),(706,25140474510),(707,4617890167421952013),(713,67229851),(718,22962927590943),(720,7158254834196),(728,10773365787747858),(730,7985440267849),(733,124653),(740,3609293714403650584),(743,16317841236647),(769,4620463725288195234),(770,16042699105430),(772,8424967100011662),(774,15903245291158),(775,524607676662008246438916),(783,9024343482675401),(785,4367733621030212258),(786,2365677428312044556962),(793,33347178664),(794,8739490763428382),(803,33737496202),(804,53304491),(808,64084179),(809,24606225041),(814,20081805642249),(816,62490254),(817,3176703176267339912),(818,8141842048179854),(824,64084155),(835,26336768348240),(840,52529829),(845,17211331271851),(846,8176613286291592),(848,16383071575697),(849,6708858778852837428),(850,31998451402),(851,4620463176341357730),(852,67233493),(855,54860425),(857,31320007333),(859,8636282440346274),(867,8777913827689634),(870,8989020060222626),(871,23380213643801),(874,1182883712692788157993),(876,4403688127314592377),(877,8951012538252399),(881,2310318582052721200),(882,22994559117),(883,14320815146638),(888,8599577370372740),(889,3897948924718953110),(892,17073763345061),(893,8177094996856965),(894,16931750506150),(895,969752721797568010761),(901,29037503119),(904,8847113526539938),(910,4511930544067097),(916,121575),(917,13449243308649582),(918,3609435556244918330),(919,3176313734648058376),(920,13449243307596862),(926,6838846670838916),(936,131283),(938,127681),(939,7009925527627107332),(940,7335878509758284834),(941,7081983121665035268),(942,203559),(943,7498148007314492438),(944,1995876232958808756356),(945,204595),(946,7298155903778819076),(947,16862759955090),(948,28672418684442),(949,8142461599575702),(950,32930613892),(953,203529),(955,207625),(957,199439),(960,207631),(961,28362954253),(962,16452058947727),(963,203541),(965,64309909),(966,16452051345033),(967,213789),(971,211743),(973,14182015360540),(974,199463),(976,201509),(977,16860340898436),(980,5316783586016496644),(982,14179603914381),(986,199467),(987,8741766842919624),(989,217903),(990,44898948),(991,23801450149),(992,32932193957),(997,4472477100292633),(999,6874170872067613),(1000,32809003720),(1001,66945712),(1002,204601),(1003,41759368),(1004,211771),(1005,8174890991505929),(1006,16034633436815),(1007,4230174511228949),(1008,199487),(1009,204607),(1010,208751),(1011,215881),(1012,17074569463976),(1013,201541),(1014,44911245),(1015,208709),(1017,17279518606498),(1019,219977),(1021,213837),(1022,14539958832373279),(1023,2363746079900447283720),(1024,211791),(1027,217935),(1028,16383070510219),(1030,13766475698716),(1032,3609647630862553145),(1033,219989),(1035,7444104811786046486),(1036,55936705),(1037,1097585026463819270525060),(1038,8172963624941597),(1039,7083676930625537058),(1040,4186670233060135433),(1041,4294758343465836687),(1042,208745),(1043,20217631100425),(1044,215929),(1045,201589),(1046,3826100923719241752),(1047,16312200422059),(1048,11566118412328),(1049,4581578660640215069),(1050,7049392789154844),(1051,55675557),(1053,24472538767),(1054,31721608356),(1055,5316995104567464966),(1056,25809665553),(1060,1838984329988415503),(1062,99006),(1064,3876613879794756),(1065,6838640511356036),(1066,16933632445590),(1067,28628561029),(1071,13081309175465),(1073,521695736133447875720623723078),(1074,14592728181383),(1075,26268053302831),(1076,17073763340453),(1077,3824198903642761244),(1078,13238136261865001),(1079,13690644608068105),(1083,2309344500429298928772),(1084,1996020207478249176729),(1086,26212376607),(1088,14317310190089),(1092,51207214),(1102,131319),(1103,16452052925583),(1105,25546276491),(1109,34426680991),(1110,30648126089),(1117,17207031053978),(1118,31327619725),(1119,55617564),(1120,32124522121),(1122,34142510222),(1123,524902932689793821971462),(1126,32930613901),(1130,19364911753),(1131,33601702549),(1132,8530723414828715),(1144,8743634631694),(1147,4294759441364491396),(1149,75405),(1151,12805889144458),(1152,524930602805904386298886),(1153,12805221465750),(1154,5315656586598026244),(1155,9292596614273545),(1156,66684561),(1161,7610355528539721),(1166,22826295792708),(1167,55937189),(1170,54105771),(1171,22280832846357),(1172,13491065852421),(1174,65369781),(1175,9291426235685385),(1177,17625667194584),(1179,8211176638467728),(1182,33611420826),(1183,2310108438557649437),(1187,4620463863257198246),(1189,3807240723739467801),(1191,7434091262669337),(1192,11702210941977),(1194,14521590422153),(1195,33607484058),(1197,28635646617),(1199,3501490389229839492),(1208,5851883828957705),(1215,98992),(1218,4294123575326563882),(1220,16655125669509),(1223,7048438648984080),(1226,31320001161),(1229,1182883714622579308063),(1231,33610372250),(1233,17615853013120),(1236,16248989605436),(1239,16386971770940),(1243,62230725),(1246,6202088480580111),(1247,2153197032738893156502),(1248,3175539957498389006),(1252,44898953),(1254,83597),(1258,9055672137183280),(1261,17615851427968),(1270,34408584845),(1274,17615039823921),(1275,5990224335501354),(1281,6908254411065392),(1306,25145463962),(1316,3175751063730926092),(1322,4293417954743442986),(1325,72327),(1326,13150431041165),(1341,34407008900),(1342,17486880005263),(1344,44849454606),(1345,33611164301),(1346,16248978085992),(1365,4475677003494018184),(1369,17144227410085),(1371,31319215759),(1372,32932193941),(1380,13769709253225),(1381,3483510826905657386),(1390,4512343390969373),(1395,5005534751367688),(1398,6202225922679304),(1399,17618131819566),(1400,22827235316765),(1406,67233995),(1409,27296102066),(1461,6489412817049899047),(1462,12393570708109),(1472,2272847610726866517004),(1563,1921456566119264700936),(1567,10386268703705604),(1568,31714250777),(1574,16654588274325),(1575,14311925762056),(1579,3898583416878469252),(1581,31453435535),(1582,31455794829),(1587,103057),(1588,1921998196476869644842),(1591,12112909062693),(1593,33609554564),(1596,4293628933753561105),(1597,2364358781392341983249),(1599,4205497314038876296),(1601,2273153327120027823253),(1612,16174089332370),(1613,6766965530049049),(1615,34426711278),(1616,66936479),(1618,8738941809258545),(1620,67215049),(1625,8741762806133396),(1631,13491068016645),(1642,23666968716),(1643,12254926936114),(1650,31721605260),(1653,12392366370854),(1659,15966583986280),(1664,14316511238224),(1689,15969947824776),(1732,34414080657),(1735,2198916658883004014218),(1738,3176525657859961353),(1744,17625670343397),(1745,19899906073),(1746,31721592849),(1760,34415415493),(1764,8174203805159465),(1768,32123737741),(1772,15966585571432),(1783,17211733931179),(1785,27022144150),(1797,4620071603609303087),(1808,32811075637),(1816,32124524170),(1824,67236560),(1825,130809),(1836,16243344626747),(1859,6274934887179307),(1882,17480564666999),(1891,49901219),(1893,34425133237),(1916,8742591614003380),(1926,20036262538),(1927,33609554571),(1928,28506688165),(1933,25550470806),(1934,17075374771400),(1935,1792762621681473227908),(1936,17626474052795),(1937,27836125838),(1938,16383207117454),(1939,31998186126),(1941,7118946850904203),(1942,213845),(1944,13833189533832),(1946,2125489689979423114394),(1947,33734350474),(1948,16454879108267),(1949,32132126375),(1950,10351220562611727),(1951,109264),(1952,32122949261),(1953,17208107947659),(1954,31858448013),(1955,23794096772),(1956,62248169),(1957,17074301029544),(1958,53310635),(1959,22183746186),(1960,51728549),(1961,54345361),(1962,39131786),(1963,16861283575442),(1964,28641159828),(1965,4582425151189889678),(1966,66940575),(1967,17486885510315),(1968,27835835019),(1969,201523),(1970,25550470809),(1971,62245035),(1972,249),(1973,29039080084),(1974,5921439235773062),(1975,41759380),(1976,26268053304887),(1977,49114783),(1978,960891118228022266948),(1979,8326484338696),(1980,8177645703238280),(1981,13449243308617247),(1982,211839),(1983,31855302282),(1984,25952075418),(1985,6838367380127385),(1986,13081847360154),(1987,13081847360170),(1988,16317849112744),(1989,62773993),(1990,64072340),(1993,66945695),(1994,67233979),(1995,21380013195),(1996,50689695),(1997,31320002725),(1998,2309632869821058452612),(2001,55929497),(2002,130776),(2004,16241447969340),(2005,110785),(2006,98969),(2009,34425383605),(2010,66972862),(2012,7590367892330278422),(2013,33737497771),(2015,19364385929),(2016,213819),(2021,55929492),(2022,66945726),(2023,28636426900),(2025,196399),(2028,14818745019035174),(2029,196465),(2030,2143558378454864438410),(2032,131225),(2033,26749511816),(2034,16798201504936),(2035,11547632704197190),(2036,32796664995),(2039,106689),(2041,130713),(2043,65367733),(2045,4402949244878872597),(2046,51734693),(2047,25144671886),(2048,25144671889),(2050,4087239074396689),(2051,8142461598002838),(2052,11056636599492125),(2053,131273),(2056,13149626260651),(2057,10351428197436934),(2058,81830012032865544211203099652),(2059,130804),(2060,8668436842238614),(2063,34426707134),(2064,14588969297037),(2066,14313149501455),(2068,25144671897),(2069,4582425151189888142),(2070,6836922120737924),(2071,9293627406424585),(2072,130773),(2073,16237676491289),(2074,174925),(2075,14594751894085),(2076,127696),(2079,34410426015),(2080,605636480077080975667255),(2082,26268053304879),(2083,17626476148399),(2086,7050432593597062),(2087,106697),(2088,19364911748),(2091,3526197834648003337231),(2092,30654171789),(2093,7436158243466800),(2094,12875151531689),(2095,62773988),(2097,14868013200017),(2099,22722979985),(2101,3500961729889246852),(2102,917894696594268122326148),(2103,44857597513),(2104,28506688141),(2105,16454879106703),(2106,11978433175173),(2107,29039080072),(2109,17075374756039),(2110,28367202948),(2111,8706511870202504),(2112,25010198159),(2113,3897946999632505999),(2114,24607800977),(2117,1995009075275844591177),(2119,31862131332),(2120,16036109831813),(2123,4367909821669803170),(2125,25146780319),(2126,16384415342282),(2129,31452649101),(2131,1016014860524095028762),(2132,67228389),(2133,10773503226701330),(2134,3500820990655270020),(2137,7047339142091398),(2138,2310319753499799065),(2139,10281059184822788),(2140,31856872068),(2147,67211921),(2148,15969948344968),(2151,67214993),(2153,20438855693),(2154,49888915),(2155,17075375286452),(2156,15969947823752),(2157,25550470798),(2159,31856872077),(2160,17074032593096),(2165,13080902530100),(2166,16454885153966),(2167,8742179559805102),(2168,16860746704530),(2170,26478714509),(2171,131285),(2174,31856873637),(2175,24205675145),(2176,32126885035),(2177,32126886571),(2178,3427665659994854924),(2179,24203315853),(2180,7330466070831164),(2181,9016836249384972),(2182,16386830994574),(2183,31853726340),(2185,6203733590430247),(2186,28494080647),(2187,28494080651),(2188,31720032396),(2189,3067382912750196744),(2190,8601641915345572),(2191,17073763371081),(2192,13770099577372),(2193,62248101),(2194,62215845),(2195,10774465837557287),(2196,4618591518413066812),(2199,31328406153),(2201,37558921),(2203,62740111),(2204,31856088719),(2205,16039740007049),(2206,10351427123695119),(2208,17480558378001),(2209,10351839440555526),(2210,4757809466641222660),(2211,20218434833935),(2212,10351222039006729),(2215,4582425423911616055),(2216,10351839440555529),(2217,4866107376249082886),(2218,6768202503454263),(2219,4582424174192775199),(2220,33323806733),(2222,4758337232224129540),(2223,16035036089990),(2225,15828877659785),(2226,4582425411143097887),(2227,6768205724679711),(2229,7472856589437470),(2232,4204719950711295108),(2233,17074300997799),(2234,16037454356617),(2236,5280754788997532676),(2238,30645766793),(2239,61164169),(2240,16036111405223),(2241,30645766797),(2242,31316855437),(2243,25010198157),(2244,31853726349),(2246,6556063871077508),(2247,5922471102452356),(2248,31855302285),(2249,4584397127699979823),(2250,4510297532946265237),(2252,8739906293395567),(2253,31865277060),(2254,31865277069),(2255,37821063),(2257,31319214733),(2258,4403726887391158946),(2259,67229883),(2260,33065617046),(2261,64072388),(2263,33482179253),(2264,109249),(2265,20081801185813),(2266,25140472974),(2267,13237654558633497),(2269,10774465702553106),(2270,55937172),(2271,9024755789030063),(2272,7048439722725912),(2273,8951012270366371),(2274,11565311006345),(2275,20217633197577),(2277,7336089547271344168),(2278,24607800974),(2279,4511930544056857),(2280,106185),(2283,32805062809),(2285,4758338403678032390),(2286,25144671894),(2287,6977933679333511),(2289,6990995647979850756),(2290,28360124552),(2292,33348244136),(2295,31998451342),(2297,66945711),(2298,7049060217328260),(2299,13449243308357151),(2300,66945723),(2301,17626474054331),(2302,54878861),(2304,67239660),(2305,16383071558791),(2308,31858449579),(2310,13690437778820614),(2312,121507),(2313,29173310630),(2314,66967745),(2315,16655125145237),(2316,6132957785692806),(2317,31856872085),(2319,64346795),(2320,5315868105148994566),(2321,10066998415078414),(2323,4619862278981069385),(2324,16860071664265),(2326,78465),(2327,34407010469),(2328,8423313521318024),(2334,17074301029576),(2337,17626477223095),(2340,32140270766),(2342,4510861583625041034),(2344,1182883713795790498335),(2345,13835337804948),(2346,31865278661),(2349,106649),(2353,14872033172106),(2355,24337789573),(2357,4582424594966410783),(2358,31869743317),(2361,2996169743513440806),(2362,25010984591),(2364,27832180383),(2365,5119330265992800273),(2366,16449771217039),(2367,8172963624942109),(2368,2996169743511343652),(2369,7335878853892539431)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25680,get4 s25680 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25680 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d68526325819604b82e63908b268d38c1a32384161e48cc21869f0244494f2620916627391520bf9169354c1fe53c4cc318682012c3d3ea2c39a35306cb9600fa2326728cc214747131c49d512e0c5fe4444aab0e79091293d5d68b2952d194ddbe0e39a99143c50e194472f36e9cb51c4dde614b9d09084dde67118536742416b05a8da2530416b2b58da21c4816a3818e8e3908d52084a12e64f41c7589963658aa11658c416b05a8a1a2b58316803416b2b58a1a0c58ed605a8ad68319f5a0719f9d115c7c21ed94bd071c72e3698b860c59f4618a84561ca81c620aa42d1cbcda62e18b8242b83162b59f462868e26306872e1caa00e2aa88ee293878646c4a4f2e38b8a2b58a1a66a907a2d9a3ae2938e320b39f391dfd0421df986e627552b61899d212b9ab142bc31642b444f113a425529dad2153997121bd9a667c84aa681444321b844150bc53e72653e3672a30e41e4cc316a85a633053af1539ab129edee221ed0e24399e5a3f38a79180c60221e52670d8a445462dd1236f9d293ffdfde364e0162814c4346293ad30fcd2e35c94a5090d06e699422f63d8ffe08b824265e4b2331092650c4c1020c443c30f08aa223a9e3d0f0d0122728b220f04ae73648ae630f4dab1d0842643387ea36a9fb243943bf1fa8cae0ef505b41693de4f8a3827804b4350a942e30c8b41549c7ba02e551f26f89c22399ebd544d3064c0ce864c0548b5228e8652353e34f78e864f8518b3a193b1237c8de2398a0528ece8643348032ae8a39080c20246244432009f0a7c38b1a2098b2507ec1fa11053ab4ea9d89543c616181957553ccb8a2e58cd626e444323a84410efc3be43354ef7b9934d4c7c3f67f448f34c788f153ac38a0e399a1539e1a669e54db0e28719232c4ca232501f00f901d2f0c2222f04ab32ac9fcd517ce0280449d3274945d533c26282843977b98395031ce8603152b706d95453cdc4c63cd4e277d192b5371c9d63714dff1258dfd07fc1fe047a0d5144ce2614446570d987be1954dab1fa8da90efdfa60ef54c30c5a351379c30e37954b36ce9d3e28b9d4d52ac5fe183957540ac15a40a54a736781b549fcd8249f549b0f2912551dcb6e77c545f2268b2e51754734d994670f494393ffcffe61854630f1953d517c8c6428545b5a38e865a2545702d81354e0c5ba18c464b192954d4dec2aa7b7474f552874e54846af4c086ae51d42eb0ba9445092c24a4de9381092c25208d824a60c544f1f887de5454db72dca1c11dec77a36d544b53fa2ae563543f09e863150dd4228a79651508e2ce50853ff4ff93754afe1aa4af543338095b9508e2aa549541b32a93a5505c0c6526541355283c6534540b0f295494ffc3d251253fb117917d4f9c3ca53f53d70f494454f3e32657c53cb53780e64eb53c72f888d54c9c59e1189ecd427d09e4c953c37049ace1609ba94eec2d27ac537f6b7853a6b353234c89849178c05e1785327770991a2449dad4c8d8ca14e9895373dcd214e9c09223c88e2248dcd209cc82209402b00aa1654aec15a7df45475d797ba15196fd3c1c0023c196fd4accbda6d050077029a6a14e9cd13e4dbfe731853a6974e2b4018e2a71548cb2f580cb032a301158c5622324e673999bca63884ae74a40cf8859a69032cc0e8af80ce03244632db8b723e484614a4d29275f52a712f9d7d4a7c4aa75f52930ce9b613c8d5da3c8822a6b952778a38f62483ceee48352730959dc548dc27a17089b63d6500738a90066f24f3302a8f3141fd07e65a822a61252231239d7d481d9da692848e6124c1332487a27afa26e30440cb032937d475c5a221c51c33038df140acd1a8fd94ba40a515f4a797d940ae3f640a513f3399ddd430c47675f50bb42ea4e671750bb42e847a4b89be942ed89611d9901427d09e76c8916645509f241890a647508f4239c0a62584be6fa508f42384a612a991d423dd7a12b990141fc21e08f98691a9d07e1a950832a7a21941fd07e11f8496625507f702991e11e9c7140acc8e39d501f0099212064500711e98e13facc027af4fbb3a194a53e6e1ee35d43c381683c13e4c02a1474c633008bd63184f8f2448a5d3cdc0828c74f3301480f10ebc16617483ad3cadc7e71a8a2e6c940bf02f82053c9d7fe5fb8a2e5d14f2309495cd158d4aa158855e6c14e67399989612e9c09399c4a2127991d38ae502127847262c4dd72fd8bfe71c4dd30fc8e223234dc30cf9af1209e4123848d35082c27e17089b644f94fa18d88260824d3f095a289346c5aa6e84cdf029823206f4cb71398c0e167a2c5321c4d63ee4c5b41b9f667fe4c3701e82768b84be72f891592f0c14604a80ae41f4b672f7a0b12c1c6fe8094ac326da0e51f5c7d676a4a773cd94d529ad4be53587d652c49e38949dd9267c91e32a8cae526498703e93ad038d2de50e80e24f4491f5298cb253a48a322694e1204c53a69e46cf20488711abc3ce4eb466b51b90824be45534518af10e5e10a0c89205) (ReplayFast.packedGroup 6 0xf0475300987512e3c0263794b8b00992bd2e0c026374484f009884d1bbc0261bb4b7f0099f052dec0263534b5b0098d8d2d0c0263124b0f009a0d9075c0260754aeb00990f12aac02635b4a6f009a059287c02643b49d3009a105264c026264444b009844926ec0267ee49b700990a5268c02639e49830098c4523ec0263f948d70098d99228c02638848930099e691d2c0262ea404b00980491c2c3fe7389a121539bc1194c8a24bf862223587a21c286268d881b67d69f567b49fde3a99b822a0827a09f86521d2818a69c474b7b48c661d2891e1ef838e0f19a962268c6a7cc8e5a59c474b0e39aa9194cc66194874a2248ce60e39855224c38e618474b64b8ce664746533199b82194874a774882623e474b6e086521d281b5194cce619489122248cae32c96ad1d2cc661d2838e0cf9a4d1d2cc666e0905a1ef838a0e3a4fe2d09f2a8d38f161d248fb40e88fa69a49270cf9d7d247e3825148c324f748fb4f18dcd224d57a30b96011c2c8d623e88a222492fe189862217d9f5a1e89ed27f78ea6319870a09f891e2498cae3a193ca656492732b9e15247d4a23ee949650594a123ec8924bf8626188947a32b88a2520a36206d89d252188d727f9fdd224c892228cea686348938d881b67d693b22ae92fe189948e18885f653880e630c88a22cb89e62498fe23f38ff642289823448d1e2598c9a2478e8227fa13a2d6488f7778cee774488b3419dc521bdbf26e5848e629486b21a990e11d98bd21ac4a611e9c65204d566235480b70b853673f474b11b9a6a6719a4e14d847621b9326677473f14f854e6ed976220942ff0bf9dc51ccddd270b8542750470b11b901a30c94dd1a5c7321d2964d1a3c67a00c45eb88c9c6267245e7513a4d655345775ef9ff65d043a786d91760e99e3511ac4c28c143ef21a83ed109dbbe1539a0d0fbc3ee0ffc3fe14d88110ffdc1a14f99d10cddc460cd9de50fbc86a17d9a126f0854e56543371539abd0bfdc2a1539aa10bcc33266242e30cd833e60d42032448dfd05fcbfa2aa411f13480c9010dca2681854a734403b00e8e8e010403b00e921e0fc83f6467811e47180423a080ba1ee92420dd9469010c03a487a1ee010411f00e919e7b492860f1916e2119499010c3ea01080220fd82f2047868d04bc3f20fa99a9047cba22df9ed235d403b047803a0fa83f604b886a1a58ba22df9ed23e6412f0fc83ea9089079047c3f20fd879e00e812e04787c2465411f0fc83f61e79f9a4958b9a2e3811e33591fa05f8cae736411f0fc9f9a0fb811e8e185e617a89b67f7411f04783f20fd879e0fa83ee18691ea0ff9bfe6e2870a763923105fc3f20fd879e4958b9a0fb8b8e33591fa32b9da615d9c79047c3f20fd879e0fa83ee7579cae7169be215d811e0ff91fa18691e904bc3f20fda42272c411f0fa83f6743403b0fc83ee00e811e8759f9a04b86228e181e2179412f48b8b9a0fc8b8e47c8cd614087de4c2411f0fc811e48ba3e620391f248685fe140812e72587be464412f047922e20692168f991f200e812e45883f20fb862647984261cf99d5047c17e3a98e4e00e8b9a0fc83ea0fb8b8e4d185f6188862647c8cd6479811e32b9c4a11d9c8d05fce867b4922900ed1160bf82e247c8a1e48691160fc83ea0fd870e464803a08087be05fa20a66b42e311a82e2486880a875446b44582ff46f83ce7d691610b8c502080d1160fc919200e87be05f99f5071cb6e876419700983f285641933849f75063c54e6ed412f7d69ed22b89fe67f08b4e6338e8227389fe071411f6fe93aa14d9cc1011e23a7f29312105403f0098e4a4ac8ade301402700f802500cc7c202e40270098046222803246891ce29b92468de82e27f982de3e780b900cc03201180fa11a912d00cc03e00c40473a0a1ee009403f40c802500cded24a240270659ed2047888a009804600f8b8a2de803206389f6315812e46d90d6469a2422269e023a991a104bc1920bf921244b8ea604b41930f28b7a2e29ed2047818e27d8c560bf901e484819222291de46191da44291d2060889a30a9a8d063c2fe4848192080819622389ba17685c206391ce06582fe48489ba064820222385da170818e7b4928a22490f9063c02600f8ea60638525224c2fe4849ed22228b8a2de9f5a2ba912e315926a30a89f281b9df5064c1920bf81967b4811e0098b96011803e2e28b7a00c8ea67d6a19e7d59f322248b5624082e60638a8e8c689ce4448cd62e08526325862e2c982120ed84c21f29c1653a91ba46d88fa4694893047802622480462e989f63549e45064c11e7a9912e7b4888a009803e2e28b7a8e88c56468928a49a8c2a064a06e0609a8d149cb0e26842ff1498e8e065928204799527b4928a2228b8a2de8c569139269065cb7a2e29ed20478e826548c5604b91a24a2926a3a18c2a279929a065845e80b9b1234ba00a44b41977b4888a00980460b9917211782b22269b7104bc11e65480262e5804600f8b7a00ca19e)) (q (ReplayFast.packedGroup 6 0x15386ad112c44a1514043010853e14c9d29292cdbe1539ac9247cf9214f86ad240c90214e853e6c649036cc854e6c348f350185321529cc921cce5e50b4807501852e67f47e768190ae69a478f2958e5e68746af3e499fa14d99b9112d6f215096e5109c5aa7af4213749854e6f3402f00b8ea61f9887d00bcfa639488727b48ea68059fc291e887e1e3865200b821206386ae8ac901a33983ce82f86b62f6861a201891e0f488f10f3c426292402f3a98fa621f878e1948ffe3949ed2805a47a2d48a862a0a1ee92a81b67f088722dda4222f8862e2f9874a82f88fa130861a1f1a21a38f802e83a816235d86d63c5844a2e48c422409ab26799a126b0857e0f34c436d194e52e4cb926d18c42869903a3399a712e4c9022e48ce6693a4fe0b88c412e4da566789a9669182e21be8b91240c53e4a8a1a50a8c2a20a686e9109c42614f8c7921cc8727a48fa63258be20638ea67c99ed21948ffe084a2b2240901a1ad8ce669c842631ec53667348733a9887231d8c7a1cf9f262d486524ab8ffe2a183aa27250d750693b13e9c19a3e9a3fa7f74dfb6c683326254da73698dfa3084e5f152852e67e44bf12f8e5d423c18e42390d612a853620850d7435853e40784be60e50d720884be62250d36c19ad614d9ae10f3c3ce30a933a1ab83d2500506725484e6253505b04484f1407d01e69246b71ada0bd0eedc1e6a1854e76843a732483ba4519e6e0e95033245890a6a343cf4cc93f60f39519154c5a686d855140ad7e61249779401dd7e1249c75368ca9a2a48a263684e9b7718db373e853670a4d9b77492a664848776a8853e73e48174df8dbd202dcfe14f9aa50ffdcba75e853e14d9a4e8c49bed084cea60ff8816084903240a878e36643ff08483fe4169d7d0ffc81636b8e521e386520ffa01691e478f2029f99063d006063853e1e343ff21d82120ff88236e999f21539cb50ffc21221d83fe2059f5a3a68ce636ca0be1ad861a2084e9b401853e6934db3760853e69543ff0ff9cc121dc8161f9e272320a43e1f99f2a194a2062bc9f563ff8a8640448233a18dae30b9065205cdb23a6819a194881621d88224f88772867a491410cbda82f4e9b3a690331948199084c21240c819a3e9cfa619450330848db304b99ca66a8e522dd8c823a9874a4ed8bca2f68db1188dab6777854e70f42133a982110fbd7f65c5854e5d9421336b83ee8638652188862621ca3f23198212202c80a1dc4213410a30e0844dbf658995e14d99691e3c536671473f31f873d0fbc78e0668e5236b88728059f563ff880a91e8a860fb89ca886873f57e8bda32543ef16ea2720fb8dbe401873e671853640c480b82f85be2f6a02e1ad42132028dbe084478f1e3819a475a231419d066522478f3ee9091145cc921e38515424c19a88c480b2029dd1410d09241040cf14980ce301d0d2152853e3018dbe72440cf149918a03385324fb9cd1434d0d2685852e67c50d340c8dbe42bc52e68a50a706696fe457a1a5424c3365428dbe416da521539bf1410c3365428dbe75f50336818dbe684501f67c853666c501b0ff9a11145cc927dd9e861454fe37b48fe23194fe706d962d3f8d8ce2b69f5618e418f0639a0521bd4a66c0486b21a886d3eec1923904f9f8d393da672498b1c6a06a2624f9b88d98393aac97a10e403f3a7803d009c3f200948f311b88f12c1c4922c14dab3a18da92f0c56a2f048477d6884520adf5a03e450f0fc850d205c81619446e302394cd199d31e00e45131b8803906cc82a06c88a21e98512199874939ec3f634a8749396ce868454e234c7a34937fe4aa41ba0e26724de723e8e41374c002373d7f614b97c5036c21603647f31fc9685368c0d201240e31b4a435036c0da0384d9b75f9cbe14d9bf1227d46e55292b62279521261c9864e148b363b98a6150992119ac8b219a4d8f139826618d450b31c814e1424d6f26d87ad354d7c22ca450f300850d353cd621bc445711596221ef94ad344c3a2226936533bc49a63a4a4f4d693761f7932d179c5e62934cc33ed8cc212b9bc5330c4ba3ed4c8f020956610742cf0b3804929bdda274e852e73a41d329b81d20124b8f3088749295dd1e6978532731492f6f785f1022c07a02292926484857295892d0b5c2ca2158b8d0b2c30e0b5834e0c482ca07f8c6b7cb804914ac00231a852e14a975d31ad7ba14d9759312c2727df4c4730390d1306cc1a2eacbaa152852e60f4c1b306854a14f9b29306d49214b99f20ce9981301da2a14f9ca12ead84214f98c12e6dd7e36e9dd12aadd4214b9cfd24bc1b6207cb9a52c854a6a49aba28b9999201d06280b865118bc3ea3a99f563aa9fde917887221f8a822a18a8a2a3892e18b881e20185be16b8c222ea8e4a3908e0e2aa4bab91783ea2f8841623e801a0078e3e0e087c62aa462f3a9862e194a19e1dca49290a4ba70cf83d52e8c48e8a84b9b6d89db628b9de12e5e2f2100450f3228749009c02614341ef00981ed0f0c026) (ReplayFast.packedGroup 6 0x11785765be445f2868072143864e5f789ee0e840a32f983ea2c48a262a4845e023850e1938632028856207b89bd158c072286864e0e8800e1fc40a35d2833a028445f2f9915e2f98be215d82e1034cbe68f280722868c4101cc072034845e143cbe20038b122a4827a1b8a0be1a6445f2a08b4d034c45e01c8be2286800e7888a822d49ece0008e363c9853e5c180d25b8445f01c80962f98a1a28986720b944532c68a262a686322c3943510bca922a58a9a2a097ea14f9701048cb1a2c481210e4c4c21378a922a581428818c2105dca962a6a4361b493c6130872a1378f162c68b162a4a32a1eba2720508c221af8e3d048c176368407301c8b1604886d639141232868ca22c58e422fa8a223a78d75034ca2e5c740735f597e6286800e78898120348a962a697f601c80023df872a5de86fa048839241a41233df977a11497e61be83e6286800e78898122208f1660a8bbe34981221d8a24e3e28ec63d78eb210b8c6e62d9735114ca222ff8bfa60998162f5850d10bd77a02b800e2a58a8210e8436163846e40a98262048c62605412334986fa881a4ea60997362ff858e02b843a3aa8f5631b9ec6146a24e168876660340d310b808e0fa8b1a2c58a262a48a9a1eb81223df815a2dc804a4569e8e034442f10b8f16328442f11480028d18a1a0039e22117a3ca60497e65d397d660596de244833a10b876e50a445f91486ea87f445302383ea3df815a62ea4ea2dc915a368442f8d18a1a0039e222a58a9a5f68f265fb97d25fc8bea914846a8f296ce457872a5dd89121be941d048cb1a2c587ae1e985a2851407322497f5003c67e1ae800e1b486de2a48a8204884522568be61ae800e1b786d2048845201c97f610b88923df8001114cbd6388442f1ae800e5f986d25f5977a1be8a962a6872a1b78a922a0895a37a842e60584da40a9589048c07200381224f1845e5c541232a58a821ae800e1b7845237a8a92256807231e80021b4840a04884c6397845e17e8141117d7f615297c5114c00e0258a1a2898a9a2f584166f982e501cc00e02583ea2a48a8201c88563748dca056860a0988276368895a132a30901cc00e2a48a824f180721378be6256407300393c61ae86d21b783ea28880725fb97fe5ee97d22208bbe349845e8bf845226084ca5b397fa31b977625e87d9117ca922a0845d01cca922a08072117cd5e256407300393c61ae86d20fa8b1a2c58a922a58a9a2a0a2fe6418452132895289286e200087ae17b852e5ec97ca5dca0b65c9876e16395c1003c6ba2c68b162a48a9a2a0845e1b5800e01c895a79885662078fda8d180021eb8dd25ed97b200b8561207c00e2078c7a000a24a5f1481f2c68a9a01c9e622a08a92254895a137881e18e8e1642b489314f9715207cea63a845672a680727988a822a4895228090a5158d2961db942501cc6ba11786d600380722f997b25ee8bea0fa8b1a2a48a962a6a2fa8bf84c65dc872a82da0be5f28c2205088920008c7a1db857e4aa85ee5704073003845e2fa915a5f1400f1ae845e1b585f6158800e000881e37383ea4aa83e28c4852e8bf84c65d197ee5fc97d25ca977601c88820a5814e1598129207c00e00085f631e400f15886ba003845e2fa8a922a58fda5c581428bfa2fa13185fb82f8c21158c6ba00385623f6a24a5c545631ae845e2a69e622a08a92254895a00385f62fa83ea20796fe4578dd28c1802e11486e2132856217b93f1117cb9217e845e3f680025f3852e5ff4b9311788572a48a828d1895a09c819917ec45e3f688f617e97425ef924e01c8fde3bc8dd2066a312085860a11b812209896ca8ae972517ec45e3f6800217e852e5fb45fb11788f62c68a1a2a688565d18f2649380723f78ef217e860a09d82628f283b206d9019182ca922a089528bf894d17eca1a0e88fda02388f62a68dd282885fa1828be200ba31282f972a57b8a5e92985ee3cd96cd215c45e3f6881f14b8001117c45e328a24a3ff445f2a08a92117895a2f5881e5c797fe15d9829207c6ba2a08a92117895a19e88f62158ca21378bd615da3d25d1881e5fb485713796e25c18ca28f4881f36b8fbd15ddece14f8001117c6ba3288be6117885615d881e003971d215ca1a45f445f1ae8ca22f990ee2078b1638f8e9e286845d207c576003881d0e4d7165fd83925d3481f5b88a2e5c146bb2868a962a08ec24078b9240e80823b6a17232386ba207885611794ad43bd7525c783925ff50af0ec901940eca822a4895a2f58b924078ec22888a1a7cd8c7a314800235da24a20793f920bcb1a2c58a2228987aa1eb882e19b46bb5f9974e1ae9829407ca922a0a1fe3598959406ca0219a4ec386f808e2a48a82406895a3b08bd63148a1a2888d76328501b2a48a824ca8d5f357894d3ffcc7a0004e5f2a58a9a1ca971e5be96f25bd96ea5c386fa36e86124d54c7b31e96fe14b96f131ec53e14c97b9310c1b65104b93025a0f9208d01e14f8821247c5365b946af2479bae))) (q (q (ReplayFast.packedGroup 6 0x7a6480714b98d91fcdb3614b9b391f9dd7e6d89d6271d9922437805602aa3c51e3c88e74b404301087e519dca5621c878d00dc67600d8af11f8cd0674b43130b38ad60c4436b0cf83691f6c08285c450f2ed850d1f5ca922888b8d1edd90a63798911e0d68a03e953d1dbc59e331476715e820117fc0aa244805e03c85fe29c8edd0b6c0aa3d4a38d0b3c2da0b347230238bd6107470f0dc8049043d4d2531810e45f4707015805e66446eb01480e91b9c4ca31146e30609319197e4b62d38b5619a8ade3a082e9009c37620d865e00987a91b7c6ae02e46cf0569ea9143c9122fe850e30e46bf2f68e3607588d68df46bb3d88f028a946af7b481b50dbc3ce339818d06dc6ae91694461ae96a606d86ae91694461ae86be5a59ea60db46bf26586ae91694461ae8e82863834a24641b70f481b51aed4d21abce823a186ae30aa0165a346af3a0a0163a194d63a086ae2d59fc227f93fd1abcdae5168e865358b363a0969a24688c625a8abe279889a7ba469b8fe8b551a5dcde14e9a7519ce1ae35d8c9628f45fb1ab8f910e8c3ea0fc90790c8e49a2ca42130849a250bdc69a06b42df7908e720b5cc7623541af07a81ad07bc1ee901804906bc66a17e93762b881ea4c392fa4499ed292d93722738d7e2cd82d628a8ab606b934e1fb927e4d082de4c6831293382f64d98d122818c2a21e9ef67b88b024d6837a01285fa4dd91260c88c9a32b932e7ba88c207b90110c8cd0e39842f74be85fa92d89ce4dd81ea4c38b368e8936a25a8ffa3fc860a26342df07a930e4dd87ee7b493722ad8a2a35f85fa4be86be30b874242c90b62858f2e7be8ff62c092663988ffa48e81a6326936a7938d1106bc2d64be93767b493722b88b3635f85fa07a930e0d882de4d0a0ee7b580d60aa9eee4d9a3a20bd936a4c687ce30b935a06b865a34b86e64f18ce10b7d2fa1c8810e4c682f64d942d717e92fa299867107ad2fa44982de0e8869a4dd85fa07a935a0c886961ae86f67b890e641482d64c686bf7b493722ad90d90b5cae20b546bb1a58ae21a693764be81ea4d68322449934e2df932e2939fee92d86be4dc46971a686b907ad4ee4be82de0e8869a17e86963a7937249f93424dd912607a8ae27b2a05292d87ca4cb86bf27383422ba931907ad2fa0b783a21a58e9e4dc869a17e81e91a5ce127f08e3e0da8d2e1a59ed24dc469b0b792fa72193723a39fc21a642df2b282de7d293750b7c2de06d8e4e19c92f91aec5fa7b481ea4dc469b0e8836a3a3a02e34b86964d39eba19a46973679e5a42da36e30aa0164d942df35c82dd19fc37a0c4a4ce28742df4be81b639382de19cc68e4d042df1ec93727c681b60b781e90c8c1b639395264d041eb4be836a19a83224dd81ea19f93590c8ce8e80b9eba87ba01634b934e0e8936636082b22cc870507ad2fa0d9866a0da8dae35f8b361f3936a8e8936630a8e3a85a83a24d38a1a2b283223b581ea3dba4c619c467f7b9934e1d1830220f9d6a4dd83764be8ac62cd860a19f93662798c2a2bf8ad24da85fe93c932d19fcada8e88b4e4da89ce25a8caa2638ff27bea0ae26a46731ef818a69a46573a3a401193c8f220146470208df5182c18a182463f1a28e41182c1864be45fb06d9375166c37207983b115dc8ee8ef45672088599158c696569873a561454770e9b9a12598a9143c91241c8eee0618f31140cbb62ec9e05117c12613c44536d69c6e6be9dce701884a77242f333f9de50b8c2e20bc9845112c8de30844431128546152854e5d6442f3228c7641e436b4b7836a4ba83b73a48e0600b8e410dad2de3a9836a4b692de00ba34d0dad2c24b783b64b181b67b48b524b98aae35fa3ee19590e243992ce7e090520da861a21f436b0ed92c60da87e238081b618b92ca4368c2e4b593369288d2e4b486e618f87821408ea61b392cd0edc3b64b69f324b743b706d92de3a992c281f94321ef92d61c387d50e4c0b201241b77b481763a1937105dc02e7d68e8205da35e3928b264c0a34e3a192e64d88c3e0f190164c58fb27d5945e2a3870e0ed41773a08e4a00e9f5a39381764bca34e39092f638387b65448d5a2b78b7a2d68dee2b98b22303813a18b90ba4bb41777d68e823a19ed24d292e605d93568d38f964d841773a08b267d68e864b983c67c09315048d12a43f81764478ea620681b605d911e7b491423a9839244c881a45281224488e8630a9432776910e2338c65048c1764479f5a43d9ee604843931f087be446844244841b745290fe220888665491362cd8caa27590a105dd0fe05d914a2cf8d8a7d690f606d8ac62ae91421ec83a106dc3022208a0e2218ebe7968a368d883a105dc1767d690f505ddf2644183c643f41230f19105028c1020124073286807206d80a201c86463a78a1a4fe40d313085b618d40a32a080a21438b4d028ca962a680a24f184c290d86d21ca80962f983ea2c58a8205d83920008122385938293e842e39f8451028cbe62f880d245780a2) (ReplayFast.packedGroup 6 0x4669ffa8839de21409db611b84c22e6805e75f8d3e71d8ef22fea395046c1de6c080fe09c9922029827a7719c0e0169d7e1298d3e3b88f4232e9de2046826a19e83061ac81c234a9b62329989909ac11a03f9d7e09c9922703805a09e9dc60779b0202984a634f8ee23d08ede3cea16e1009dd22d784d271da28e79e9dde3469cd5070c0fe09c992275f833e05d940e75f9c0e0c186b25b69b61046c11a04ac95203f411b03f9d7e09c9922703805a09e9dc60779b0202984a634f8ede3bd8216156811a735814e06f81ba266839e77785be768411b03f9d7e09c9922703805a09e9dc60779b0202984a634f8ede3ce8d1a1679dde8a39c7503fc26a070811a13a812a03f9dde74b827607dccfa771412b0709c7609a846e04a41c30779b020af9922029826a11b81c274b80fe77785720e8821633e8cf61e39dc677984ca703907a6729d7e016815a45e8ea676d833e2f193f203aa0ce3b883123d0840219e81f60c142bf09a80fe135878d04ac12a672426b0709d2e03f9dde33d9de63a994a9070c0fe7779d2e0e881de6c0811a703907a6728cfa33d878e7719de609d8ea6648849e070826a71d85c6768839e53fa10a84889a109ac11a70399ca03f9dde74b8cfa7718276648805a08587e1070c11a70380fe1e399ca7779d2e33e9dc645e9db62f18276648849e0779b02029821613a9c0e016843e75f833e03a8ee23d0840271083061ac86da6d8411b74b811a71d848204ac1de6c080ae74b80fe777a28e3d88eee33e878e070a30a8bf8129070ddc608584e275f992204a917a76d805e8a2412b0778281046c0fe1e39ed21b940ff5fd80fe71d811a04a88ca13285ce8c2879104addd204680fe71d9d2e04a87921a7811a03f9c7604a81de6c09cd60539d2e157821664880a607085de768839e06e8efe2438ba675f41c374b811a03f9c7604a9cd664881de0a281c21e4808e071826a2159db509add2e04680fe71d812a7359922077828a07087a23058cda38684ba6c080a6053855e085805e24480f23b78ef606e839e7688e6a23341c312e81de6c080a6053855e085899627e81be3488efa76d8ee60178f8d04acc161739e766e882be918411b03f9c7641e9e8267240ff04a9d2e03f848611c99228bf9c0d03fc12a30083a20779b0207099228bf907a672842e206815a6e8827601ea00217589827688ea60e794fe04680fe4ef89b675f87a68199e7e37841c304a81de6c080ae08580d60a2828245e9db601781c224980e9070c12a07780d60a2828245e9db63009b0274b856a02b82163b78ef63f0826a41e842e2069ba21d885d6768839e1fe81c23938996334426b0779b0202b9d2e15a8ede3ce842a1bd8eea3ea8ee23f580d610887228c2867a75f833e1be826a1d79d626d88dae1c095560bb9de1122cbce39e426b19e8bd612181de6c0856a02b8f161b49de275886fa10a8f563d78f627b18faa3bba3761d5800a36ba23e297412b774812a1e4907a09a82766489d2e774848a108821617f9db613d9ea109ac88a74b412b74b9dd209a992204a869f09d888904add2e0779b0204a8f623c0856a02b821669b81462f081ba265839e76885d61e88e6a3409de509ac0d674b81de0a0815a122821617f869e76d41df23b81de098879289b81de09a99220989a6e01488ee1e499ca74b82165fd9dde1e3878271d87e3249856d1e0c5ca232456f12180aa15b8c1d077c8ee74b81de79f906e41e99ca024825a1e08ada62b88be2db8bd2839888d1e0de7e37f41df6339dc623b87e27749d2e33e9dde76d89823a98e82077a0722418781077c1de076a1de3a587a1241c8ee24289066489dd20968c6613899c9260ddc674b8d0a77948ef09b9dc626088ee779a18e7208c6633f9dd123bc98223b85a6263cea618a49832609c0e23b8266648825e69b805209b9dc611ba26e93a9dde4d7956e71d9d7e02a8bfe34f8ede3ce858a8a49da21be8786758498323b825e69b826e771a26e25f9db67a884de4d7497b7a8895923bc25e69b826e77188ee256c97e76d495305d862923bc25e88c826e23b491b348906e10990a912cc4b275f48f38bf88dd23bde7e41b44831209d7d237d39241e469f024819d05dcea677983b619488de05d9306066869d237c3b6194819a1849d2e69b88de08f9922136862d237e23269b861274b88de169821e6c048df3eea231235df4a2a28e063a38e6e233ce3e4108655084e212084854215299c11e9cbce2e08e7a1e948931e1993214648877799d0a14f9abd1edccc21ed439301e81520e4487f09c863921ecd964a347430e79515158c56258795821d0963121dc4de18a44272a2a0fd0cdded200b8ea60cd8e490dbc36e1c243373a9a1ee0cd803a35d8b8637943373a983362fa8be2392433700b8ea68548b6e3e98336542a23267283b61098ce618845471538545212c84a79f8a024db48731e8877a0f3485728088b5212c19a18c99a9208c876771481f4089689206d8ba88199c9204d606)) (q (ReplayFast.packedGroup 6 0x15fa2a23d88eee02a80f627c80e903fddb675f8bc610086b27869b61015c0560028199032c99a33740576c09c0e69b99ca88c805603280fe6488176086800a046926e71d858e4cb411b029821a051855a168859e768811e71d40ff67280ca05da275032dc0e774929e0329db67749c0e2ee9a6e019a232672800a03f992208680a6244a05e2e58ede19e8f3a0cda28e71d859e18c40ff88c99ca03f84ce1678951040c00a18d40ff0329db62209c0e7748bba69b8066051a23267283da326800a71d80ae8a386c63d5867a3ad82920cd863a75f9c421ac83066d8a1e27ab807e1e5879a1e18da618c81b2287810235a90c9032dc0e7748bba69b806605199ca0029d7e12a80ca648821a02981220469b6204a80f223d80fe22e9de104adc0e75f84aa69b80660f68ede3b88eae3d0829285b867a3b39c41046c4aa01986b20ce820e85b40ff7749d7e12a8cba4838f49032dd7e703800a021893a8fa9c761b186b271088ba6d84057326935e01599226c09a6e77182260518cb60b69c75015db027719a6e089814633a9dd20159a6e2569dc5015ddc62f481c26c097f60aa9c76134859e032400b00280fe648817e04a400b077800a03f99220bb811a7749a6e0159c0e019a2326c082160bc9c7675f833e4978ee23ba8f42243a16e0c181a2768839e0f542f303f811a015842213c426b02985860e7a44241340ff0bb800a015a2320779b0269b814603f821609f9dc609a861e133862671d82aa777a206304883e0bc9da239a8fb90bcc5861d0426b03f800a08581de6c09a6e05182ee09f9dc609a9c760aa9dde0469dd20bc80fe002805688c85aa263426b03f827e04682690bbc11a77480564a79c0d070c4a675f411b0bb811a03f81c271d84d20028056118a231070c31264882ee0468bce778805670381c23d08cba75f41c30779b020029a6e0159c0e0c4992211e8ee2070431303f82ee09f9dc60468bd276d800a25f9a6d0bbc00a69b8056703a2320779b0205180fe08585aa1679dde71d817e648827e77182db43082a905fc1de6c0800a015a23203f859e71d80ae1689da216a9dde1569c0e69b8146085811f11e86ba8a8411b002805688c80fe5fd811e71d811a11b84e66489d7e05f9dde3fa8c0217a9e727b09c86315417f0779b02002927669b411b5fd80fe0479c760159c0e43080fe05f992209f9dc65fd811e71d800a015a2320779b0269b814608582aa0469ddd05fc1de6c097f603f811e71d8056703800a69b847a05f9dde8a38f623bb81c3249925d05fc056002a232046cfea7218fd1018c0ae163918d015c0626d8809603f80560b69c761308415015c11a01581c20029a6e2fb9db625f89fe771411b0bb800a69b817e64880520779b0202980626d88096046814603f8216156861e06f84167a88efa2f59db63b99dd224480f10bbc17e64880626d88096046800a69b80fe0779b0226581c2777805618784161038f167a88bae2f586d27789d7e76d9dd2758833e2208bf60f98d264978c9e2bd4057777817e648800a69b81de6c082160159c760b6858e2fb8bd676d82027744057777811a03f81de6c084c23df80567359dd2160913e7798ea655d41c30189b6202583ea03f81c207187a20b69c761308c1610686d20c98e6a37942db0029a6e05f992201481de6c080a60189b62025811a03f82161058f1610784de778867a1b49d7e2e69dd2758850e2fe8bb21be8d2676d84360b68f5623d90563519e21070c17e64880626d880960029a6e03f81de6c0821618785aa16d9ea21059cd671d9db62f58766774417f04681de6c0800a69b814603f821609f9dc60709c760aa9dde0c482ee265842e735843e16fa2fe768817e774443f03f84da04a442f45685aa2db9e710c4c2160779b020029a6e051811a03f827e77181c271d82aa77784da156857a1619cd6768a202304880e18a42ef0779b020709c7602b811a0029a6e051821606f8efa3ae84322fe82bf8bf9dd10aac0ae1639201070c0fe09f805609a406303f806201581c209f826b460935d070c0fe01884c204699220aa800a69b83860cc83464e24063046800a69b80fe0e18176018861e51f40630779b0203f81c2771827e648800a69b838604683324978ede3ce82aa71d80ae0f78062051821604a84de8339d7e1f99dd24e3914e8098b0615e8eae1bd9da2735829222441c300281de27382860029a6e03f84da25e411b03f811a648827e11ba2fe774817618a935e16d9005046d2a677480564889c75015c0fe7b491c1002c0fe09c811a8d18d9a03f8272648827a77181de6c080a604681c28d19dd209a800a015805e6d89db63c586d22fb9d7e7789d6211a892636e875a71d426b03f827a7718272648811a8d19dd224581760779b02029821603c8ede3ce826a18a855a413935e16d9c7509ac2160779b0203f827264880a609e9dc6046a346774891603c8ede3ce84c275f9c760b68bfa2c186fa79e9da27589cd61e194b9070e3467748916) (ReplayFast.packedGroup 6 0x7f98225093c02e50e83d2531423700b8691089c02e50e83c653141b320e8e8e195a02e2f681b105ac02e5a0403300b822605a931a0f4802e4f4803292d80db00b822605a931a27d959e08d93e600b82260368b367f0830e3a795a68ee8afa563423700b80da089959e32a816a1b8931a393957618d950e1e881aa68c8f5a6ba403300b93d200c9ed2569403300b82260368e4e1ab82367d18032560423700b822605a931a0608dae3199592036959a39386ae2b895a228c8d2e234958608d8ce229e958d08dc89a92a898a0e29db105ac02e036816a4f48ae27b498ce2d395a656689fe489959d05ac02e089993600b80da3939ed27a998ce56981b6567959a5648d7e2b189d60cb40db00b823656a9c86569959231980da818802e56689e6568889a3a3a02e6e08d2e77d8b6a27f959d036c02e089823656695aa1b8931a03695a280b8d2e27a40db00b82261b895aa721823631995a65648aca0368e8e3819f6605a89da1589a4d036c02e2b282264c686e256a9c8608d8c665699592036813a6158e06276423700b8ada7d295a9089c02e51f42237ff9e89083c05671584a26e2420b00b866907dc3160c2866d079d6e21539739065c38e0e296e234d402f00b83b6194402f3a9802e0659f5a390a34e38381e6064863e3e78962156861a169a38a21a95de41841e700b81963e9a231077cb7221841cb51d85760b341c362c9902124991d065c62e4bf8336102909a13084de0ed81963a983ea7d59fde8058a8a2a3802e3798e4a2c9a34e1128f823c2844e0ec886506cce1e0b741a31528005065c61a4bf417f1fc800505dc80663b41530568c4904addc273d8536709412336f881614f8a49047c37620d87a9040c66a53594d25328e5a53140ff0008f0614f891d034c0fa1d382e9031d64259396460319651030de7e92da04102cc31a16ea1a9028d3a24e980c64ec408b0dd88367ffa4f28ee81e62a68321021c71a5a7407f2ee847e5b5406f741853e6ac406701c8825015e22674a8472702400b0de80a1001c00a05d800619581ad001c05674b806e00180668999b01019c05608d9d2d001c0660159d2e0019dde69b87920888f1a6c0406f0949921015c176015806e6484057015823e69b406f01b9b020158006777807e3c6820a136a23101fc05669b824e771406f015821e69b40570019dde3469cd60159c760f785f6002863a11b806e6c0823a08a857a771992289d807a13686327749d7e70385be2fe8bba7689e7a0e786fe3d58f5e3f187f61ff87621419cb21dd8e4e0fd8b8a472942240f8d8601f8e823459fb6395407f779887a06d406f0019dde48d9dc6095a266648406727b9dc5015c006777800a460992205d8056034806608a9b01019cc160308ac288c40570019dde460927264840070019dc67d4800a01f800677180561378aed001c066648800674b825201b800a0bd406f00192fd019c0560018c9a8bf878d001c056002800664884da01f400705d80560198f7e71d80aa01b800a18e84de75f9dd20cf808615685a61688ba26c09da23d8822a09a8eee00180e9019dcd6019992201b8056002808a13784c275f8dd671d833e02a857e10c8f623bb80b208a823e6c09a6e0549e9d02cc6ea8fe9a6d019c06e015800a13681760199a6e1b8947d01bc06e11b808b002807f05d863901bdd2e015806e6489d7e12d82bd01bc4b274b406705d887d015dc0e015806601f846e01b992202c808a672a23205d85a6040408b11b8c364a79dd101bc4ae127847a01b407f015807e672907a74b9c0e002a1ea76d807602285ca71da266648825215b83321b39b61022dc0e0028056672a1ea76d807641e9d2e840a33e90c9ee641da0a24ae9c760229922094856d01fc07e05d8087002863101fdc0e01f99220168056002855a16c85a671da2328a881523d58f4287a80fd01fc05605d800a18c85a646aa231019c0567039d7e019849a12a847601bdd2e774956e71d4067015811e6489d7e04880b2703800a0199b62144806e01f935204aa3661009de22f19db624fa25e021a09a29081960c2834d04ac11e64880563219c767039b627718c9a0028f3e3ce858a76885d2411812a0e49a6e672824e0e184e64bb412b00283ae0a98786104407f047992232681a24d7406775f811e648800a04a9dd206c8f3e05f811e648807e015812202c8c860659c760a4829e75886fa0709d2e0728f560199ec62d841c305d85a636341b304a9dd204799220159d7e7719c0e3ce81a23219c761629da21748cfa74b817636341a3002817f41e81768ba412b33a9dc5019dc0e10080668999a6d048c0b2703867a0c186b200e9b6201f829e065839288c411f07d9d2e7718056326800a4d4811e05985a63249b1e0489a6e0919d7e035800a3eb8369048ddc607d9d2e4d4811e01585a6002956e71d80aa703847a016a1ea76d8bc62429d7e0cf80f63b78ee23ce8f421628402768867a8088305047dc0e015956e71d847a0169cd6249811b)))) (q (q (q (ReplayFast.packedGroup 6 0x67b85f60a4839632098b6107a00206b8a9a34d42934ad8292279889a3719df627f82c9107cc821469bde41785520cb9809106c91205a441366a8442209440f30a81690d7e0be0d79e910fdc5da17099a90b5c65680b8bda3a39f6a0b5a03d031cada253402f00b80c50f9c02e21f410300b81010f5c02e17940d300b80d1043c02e04343d300b88750f1c02e21c43bf00b88490edc02e1ab43b300b86090bdc02e0bd41b700b81b50ebc02e406439300b94ad0dec02e227436b00b89850d9c02e8a0436300b84550d6c02e50f434b00b93810d0c02e29d433700b94450bac02e0ba432f00b94350cac02e512432700b86490c8c02e1de431700b8a690c4c02e8b5430f00b88950c2c02e1cd42b700b82b50c1c02e1f4430300ba4f903ec02e03e42f300ba2750bbc02e18e42df00b86290b6c02e18c42cf00b95e90b2c02e55042bf00b939d0aec02e50342af00b885d0aac02e51b42a700b95150a4c02e553426b00b8851093c02e216423729184ee00c42271988d6d07acbaa244864d06cc0ce02141af00ba055060c02e50d885a29b41332c78e41021c02e06b94d257c80864dc818208981ea06c954a280816a23596a64f381b68378716403966643a9ee604c41b300b81ea273818208980864dc81ae57c94d20d883c6280944605a88c62ce8cb240290028538fce421964e32980321808c323a08ab206c41eb00b8182021937253498ce79fa4b65a7834a511418300b80864dc89fe060a4b651141ab2798169060c02e504802e0219ea64dc4133433964d021c02e53483d2511a45a00b94d20f494467f9802e060822653481320e283d251181ae57c96a606a966682282368e890e27d1816a796808506ac02e06b95f232b8182089860653483ca55283d2511830e2b892867b99e368da964e1f281a643383be43a80323848f762d389b21658aea13f882d060c02e53483d251183ca55281ae57c81aa540900e7f990ea5a9a08a43382ba599413300b94d20f494460f2954a06b95f27f996a602e8cae00b821606b8ae26528b4e7f992862ba818218d9d3268687a253ea3a204c8f2106bc8d606b41d780b86563a38bda07541b387b969d06bc02e07a81b606b966653496a60d98236380824e511826a0899ea606c426b00b8e020f1954a84298ce593864205a424f00b9f462cda4b65a789fe28282ae08941eb00b81ea4dc940a00b81ea4dc93d600b81ae59981b607a96a6093964e7b890e27968f1e08d8e024dc83667d1969e09a8ed2089a3a2536816909ac02e5a78b3206b96660d9937a93d424f00b81ea4dc92862df93d508dc02e1b787ba58c422700b969506bc1ae00b822606d41b300b954a53483c60f2865e27f937106bc02e06b8a125a941af00b81ae4dca00206c964e08d94d106bc61206b41b300b81ae06c96325348a121a341b382e860e00c41af00b81ea06b93720f281b255241af00b81ea800826a28496a609381ae27fa33109ac9ce093c02e07a81b255283c619741af00b954a0f281ae0f196a606d8d164218ffa5a589fe19741b300b88367b2a00206c423700b954a1fb83c6633865e05a89fe0ca42273a0913a82341eb00b94d106cd3d607a416b00b82264d982927a9816a09a968e093823650e81b25319fc27b48e825a291e21c581a62c296590a4c02e08d943a089936654f9ed2211968909ac02e08d9fe650e424f00b81b21f787ea0a9423700b94c609396862cc82363a381b208993665a38e823a7968a0f1953e7a9816a275871625a965a7b9964228e90e23fd95e1093c02e089936606c82365318e8e5a38e823a7968a35f83c654f9ea605a87165968e127b98376590933e1fa83021d18a3a49290e67dc87ad08dc02e08da1ee5a1423700b82367b4968908dc02e53182363848e3e34b8d9e4059efa518802e06c91567b9968e28e964108dc02e0899366531965a0d98b567b48b3627f968a05a87ce235968d00fcd6200f422700b823608994c508dc02e531824e5a1826a08d953e3a082aa58980ba1ee8e9e596968a49f82910aac2aa00b94c692d94650aac02e09a968e08d953e06c94c64988b463a7968a0af965a84d964236a82a90afc02e09a968e273823654f81b253192621f783420aad59a2ba94650a9d65a0a4dee6590424f00b94c6519802e093826a08d953e5319fc27d19ee63a096260aa80b9093c02e286826a5a3823654f81b215694c6590824e7f09f467ad8e8279f962606989ce0d68cae433965a43a8e120dd9eca403933e26c8966269816909ac02e5318e8e089dfc251941b300b94c6089936606c83ca54f41b300b826a5a39ed25a28292579926206c82a62b8a0520b29f462df965a20795925a196423808ab682041b300b826a0a495e6531926258980ba06c82ab1ee965909ace8e09a41b306c868d0a9c02e5319472089c02e53195e6089953e800965a0d999425a39ea605a9ed22109689089c02e7b4968a0a4882a089429300b8e821ab826b00b95e6498a02e9008bda213953e) (ReplayFast.packedGroup 6 0x4d8be21378a020c140af892800501ac4de3198df22808ada63f40170018136130a1fa02b8be2105801e006801602e806902bc1363df806a16b879e1308be2105801e006801616c80723948c9611980ae1f140bb01c813616c8e5232584661f1865a02be39a0e0404704d80ba648932201198b213093c661e984a0d183866d182bd01ac13613082dd011c22202e98ca0f899224c88be200e9916220984a04d804663e80ae64a8bbe349806a61ea4364f18e2211b99020ff991e09b8bfa61a9e7a3d59ec640f8506893406b64a8d2600e99162ef8be2220806a0a586a228b818a0b0a0be3c4992631ca50502bc04663e8422088984a02e98ca05283e24c8803a645888201a81363c5987a64082961a186fa09883fe0f4855a0a380ae61a85ba0d1871e0e19b464e5428f3b28f623e1a15610e4263640987a1a1829609b986a0e19b4602ba029011c22202e98ca4c89922612803a04d80e261e80461b5a1fa359861e0ff826e0d1986a0e19b4615e938d011c0ba4c89922038987a10882222f898ca00e991661296ce04d992a28b818a25fa0be646992609b857e2dd8c9629687c6527861e17ca1fa105878a00680468e691fd088c3b261241c3069907d02ec0063209e926128136001a27261a814664782220bb82de4c9821615685a262c991202b839e06e8efa3ae81c202e4223001813600e83fe088861e094c1ae90f819238f422300180e704da27208840bb15685a689e986900ec03a001409b187851d013ca0205a403b02e8bde32580e6013825200e809a22a8a5205a8db60218c2a063403b00e8bde013825203980ba04da0be0f38e522f788560ef87b2680861e7a58cea06340bb00e98ce348403b04d803a38182620c0834a3a38e7500ec2f6094907e04d82da039804e094803a7d18d727e5809a0b4866607f820900ec3020b68a1a2f79ffa0ed8c961c28c7e1f18e360589ffa0f383b600e8fa27c680ba22a829a07b8341098c2f6094907d039cbde7b3404f2f7804e22b40df03780e60bd861e00c404f0948bde23da09e82f8936394a4223259ece8cd894241b88fa31f8f064c8801a007804e2ca826266d828e08f82f50a3d9b66ea814a4c883ce04d821609b88164f08dfa02980ee3b78f6a3bd850a06e87620e68381098c1367b39322063a0be23d8bba12b8262663828e085826e863881638d80a61a586ca2e5428f04d9ece063932212ba0be0b6855a08885b2676904e3d5836e3d08e368d98695098c3ce0638bf64c888f6240853a0989cde38d836d098c53a12b8bba8d98f4e412872e30e422341f82f504dc1360018222094c0922f7a33a4e6819e055815e39488fa4cf42230018e52088a07200183fe09498ce91e42230a3825200181360988a027b488d6394816a021a47a06d8c2a03e89e276c9bb22d18e2e8c8822254183110a3c25200181360fa808e2f8828e2809ed23948c96067816a23e8db60f99e1d0a3c00639483fe0018b4e2b68ade91e428318482f5094c19a04d413b0248d2204e4137001828266a8252348825205a8282115804204d844a244844d094c28e2808251115c28e0948a027b4828266a8be236d8c950a3c28e094444f6128532632444b698853273243073948c5d09ac30609a86750a0cc8208382820ff843f2f78c950a0c25206b82810f9d6ce5fb89125fc41af3a08c822d18c96892a4da38b8e8e3a781ad0a0c20e3208252280816a325a24a2f793b667b8d0204d42530bd83e609482820bd43e718498e10c3e3fa08d4137638813674a428b7348912732428308f9a19095c2560bd425b0c38fe508ec28208e424b1db85ca08ec24a0bd420f2f29ecd04ecf7a41e40b708a9b05015c0068c4825a01580b63c882f60a2813a00c8e2a3038a027c4413b02d805610f41372449d2102dc0560bb827a3f883fe2d9a33a2b38e2e54140570f9a31208e81367b6813a02d803201589462528b4d015c0560839c7104dc23a38d803209d807a8c498ce79f9ed22d98136515a22a4fe8c660158f2910dcf7a067852a38b9e1d08ec25a8c4803211282f61859ae610d823a749a33e30d443710d9bc9112cae209d8b4d096e31209682ee00ca2663998e2a3a7a2e510dc43674a425b8c4825a0978262633816a2d9909e7c48c0e38a803110fe312399803110dc4aa744442f62c9c6a2449c710ffc95642781690b1c31a31a4267720a18e31940130bb9ea2004827a09ca312255816a09982c62429dfd0b1c2ee004827a8c49e09099c2ee00482728c49955004c0126158be66a940130049a063df842e67740130048efa0bb9ea2099996e69a84fe2028be661580a605382160b7855a00c81ba0e79a8216b843667740130bb9ea2099996e69a84fe2028be661580a64f18706665a1fa19e814e0f89a8e2208f0e004829669086d66ab83fe28b833a93f82c5099c26e0999a9e255985640c816910dc48e693442f693848e00c441f08f991e14f98d50e5ded238b8e8206bc086633816a30a80fa394a4aa91e818e)) (q (ReplayFast.packedGroup 6 0x3bc0ee06a409b1a28e423768c6636d8099046db9200c41132a08a9241940f73259e9227740c72369e4a82f9f162f780c503cc5a616a9e49032c8da0bb80ca13684de2468a8e7bc40ef273a09d03ac73e04c40e775081a26a940d76a481a274f40cb0bb84da137895502ec27e13682ed02dda8a6149a9e255841902bc7ca0f5832e42f832902ac8260f582ae19d40a71d288a2089407f0ae83920ac8fe501dc4fa00c87b612f8fb633b98a1017d9ca01788de22c406330a8085017c0d600599ca017816a04e805a24487320188d563588db62648c65018d07a672815a7aa86f1017d9ca6338199016dd3e1509c21013c8a677e40470e782a500ec0161519529002c1120024017005813600e80468d1804d015cbe282f4047005803a04d804601585b6016835a0ff405b16d84d20b7405701180567c58005015c01600e830e0ff4047005803a01583fe0c38136005803a01583fe09e804616782d9015c016011815a00e813601582ee11b84d20169916625992664098b201d8bc60b685a661a86c61ac9e1a61e405b04d80560bd8046005803a0b685a602d82da16982f6016822a6b3405b0bb846e13482da15685a60bd815a08a9e1a0169af66b69af26b18bc68a886b261f405704d801609e8046015861e8c88005011c01600e8136011805e6499cda76e805a2f18062066821609e825e77290d224280a6015816a11b84d231480f22e59d821b09c7a0218ede1cea419018c03a005804e04d405f005803a04d805e01398ca005819a0058136085827a097991a61a899a053805611b84d201898b1017c046005803a04d805a01783fe0668216097807e6bd9dae732899a053805611b84d20189c6901fc136005825e085803a0ff805611b861e134807e6b69ade6be8dc2046407f029807e02a890a266816a79282cd02adc6e75da2860cf920901fc58e1609c51015c056099405f005a3fa04d40470119c11014e3fa3a6404700e9c0262580160118135013e3fa0ff4047011a3fa70140470179baa24280466b3825e0954047029858205382320328efa3b980f233c846e0159c19005c046005807e01480aa6b3821a0bd828602a801602b9baa01f80460149ace0868146029803a700925204d804e15680ba06387662449b8a16b85fa0e781ba3be8ee642380f102ec13601f8046014801602a9ace086804e02b8146029800600e92527c583ce159833e02e8ede49780ee4b888f62e740bb15680a63ce8ef62e881ba6e2839e16b85f9013c01602b807e04d804601480aa6b3821a6ea814602980060b7846e01384d21599b8a0cf857a4978ede3ce8ef679ea28e06f8bf27048996116404f00580ae01f804601480aa6b3821a0bd803a700804e06340af01f8046014801602a9ace08682f600180ae094807e011805200580aa6b3821a0bd81360018c82187859e00c9e921a940af01f801602a803a700897e70140ab02b803202e80aa001803a04d861e03982520ff40e702a820e00140bb00180e602a40af02a801604d846e0b7859e42e40ab01f853a01180aa1299cb502ac07e0118052005881614e803a7328bc60019252159833e4978ee23d08cba100869619e8bda38da1ee7b48671014c07e04d805209b83b1014c016001813689c80ba0fd83ce16c855a01f804600e9252680824602b9c026e2890a42e80aa01440bb001813689c807e011803a00592520b782da11b826e0ff9a021349f160f385660cf80ae6ea811a6e240af14e897e732407f00e813602b996a01f956e16c83fe09b82d901fc00604d80ae65aa27267d803a698801666d8bc60f68882011925267680aa11e80ba0ff9a6a09b89122fe82da0c0855a69ca2a231c8f563d88f663398f423f5903e3bb904a10085e203d807e35ea39d02ec04600599b6676847a02a800604d80ae65aa27267d803a6988bc64949f1669c8bfe15f84323d58f421009a4a32e86b21a09a766639a3e55c86da20c8e360ed870902bc1c2011803a698801666d800649481360bd80ae02e8a0211b80a62f1816a2449a6a2f28b9e6769a4a0cf80ea3b78ee23ce8f428a38cba1009a7269d868231d8c0239e9a3d02ec01666d804600c84a669240af81282f5014cf528a84017005803a04d805202e80ae0ff9206137803102ec13617d83fa00180521558f72409804600599da02a83de00e9a6201788822f882ee0b6846e137855a69a9a4a41389122fe8bb63d58f623d98c963f58eee4128c6e17880f68ed8c3a40f8b2e34c880102bc006014804600e9a6202e9a6a013c91201340530018016011813601480ae13782ee02e81360118016001805202b84de81ca3d102bc03a04d83fe2f883b2085826e6bd9afe6b69ece82f82026b7857e6c14053011805200e821a05182f605283fe013813600e80ae0118006005828a10b857a0629d7a029833e12380ea3b78f3a3bda28e10c842a06f9dd62fc86fe265845a16f9d9d062c0a6244849689e8f623bb80ea0cf9d71052c04608682f606980060a180bb) (ReplayFast.packedGroup 6 0xfc804616881d60bb82f61698062154818601f80ca65d822a61740cb0d083660f28caa0b240b70199ece0fc80461689ed202180b600e82ee0198c82169859e018802203b8be22f7819a49280ea30a816a03d8ada23881120458b4a38b813902dc20e019403b02d803a81c40b7011861e03b859e00c80b600e808630b8fe203a81521df403b02d8046187803201985a216783f209e827e7b481d606b8fe206d803902de24a019406b81c8069019c0663f6806601185a616883f200880ee02d82ee13684de7b481d606d80160bd80ca04c820a2b89a6604083ca0c9413386d89a203cc4060d840cb027906e2688e2608240b7019804618780327a880b603ba0720218c2e782a2fe01a40b701980461879ea200c85a616883f217d80ba0058fe27b481d6280923e02181b605a8c2e03e8292842a0022689dee0c5809693f4067011859e03b80660bf80b6187827e21a803102dc0ee01982fe01185a616883f20bd82ee7b4808621b821e08a985a0bc950a103807f045812626883ad019c19a0568c4a011859e03b861e09e80323f8877d011c06200880ee0b6804609ea32278487720c840470118066064804602d80163249efe05b927a006a412320a2720b68d364cf8a9a8da807e0d5819288b8d4e02181960aa80fa031c8d606d407f005a0fa8f281e60ad807d02dcc927bf816e49e87260b640470b782da03b804609f84da0bf40470648e4603b80620b680463c582de02da0ce00581923908e8214583a603198820e39ed20da40c70b89ed20ba404702d82fe09b851621b83a60ee8046164862102dc0720fb4063346a20632285aa3848d3601c83ee16a80220719ecd008c0220b689fe00880620648c9202da26e35240b7324951e26f89c232f8a9234d406300882da02d827a52d825e47d939a0188072023804a47b98e60738e0e38188e6335406302d80220b782da097827a09c801603180ee04a8db2032a0be1ad8c762f68e0603d8e3e05a8e8a01840cb09e825e8f740c703b84de36c9e927c58c7e27040b700882da0b780ee02d84de27f9a0102dc0220b689fe00882da0b780ee68084da02d88da86440b703c814e05a409b00580f202d853e634402303b8022187803202689fe81c808630b80ca04c80c631980f305e9dc1032c9fe07885aa8f7409b008861e00c80ca00680ee09c827a023814a16780f2026877d052c0ca023802209e861e00c80ee3a68e520319f1205a8c3204d40c707889fa031413303b882227e816a30c8119026c68a0779e920268e4503ac14a77040230bb80ca007802200680ee7b4808603a813216785a606281aa8928af293c905a08241ab06682ee0bd950a13683b2615822a65b418b03b80ca7b4801a008801e0bb808603a813216a85a6793868a16784e636d9e921488e4678ea4f2082a4ce072996504cc19a0bb801e008801a04c89ba27d8c4e0d7882104cc19a0bb81321378db67a4a23104cc19a0bb818e34884da101809648f80160ec9a8e6659a4e1aa825903acc2626e840d032c0ee03a80ca05a81320bb819a062882288c80ba13780167b48062202418b03a80ca04c819a05a8e520629ed206aa47a068818d06ac0ea0328132066818a7b4a4221c281b633381d680b993e0d290821af418b032818a05a9ed2018418b01c8be232587c631f80ea0328132908816a0bb9ed20218abe03b819a13784da005817a2f8a0be85c84c2847846e156899617d818a5c297126819a8e61599de6aa88fe2ffa2a23d98fca29f8d7e3a18d1e01b90864228e362d1902e0a890c60be81ee1668209062c2ee13684de10782f505eda9e14f9cf504cc16a03b861e00c8c3204c8e527c48136887818d04de3fa8c4812904cc0ee046817a09e8e9a04c8011046c0ee208a23202e81322028015032c0ea03b80ca07889fa7b080c60678821032c0ea03b819a03289f668040cb27d80c903ac3f216a85a216983c204d8b122c780ea7a6897225b88120469e4e03b98e639181ba0bf8d2a168818a0bb81aa2d1848a302820a19f81f506ec6d63b641ab0699509062c16a187809a00c8f4630c9509046c13603a85a616a811a79381a5046c5aa16785a6892820e06289c606a827e187811906ac5a616a818a271813603a8b7616888127a68b1e0fc83c20bb820a2d1867e07e81f6287829e0d341a705a81a33a78061062dece2f78bae04d820e90fa24a2c78b1263985a22049e9a16985aa16780ee23a89ae2368a1e05a829e65f818a7708c32114418b03b814a053cc2a81c8085052dc261539a9d04dc5a6168859e16a83f204d89ca8fe8a862a78a9223a88da05a814a892a43e7b38bca04e8e0638b8dde02181b630a9c3a4eb9dd904ec13a2ca414b04d83f216985aa16883c20528d428fe83ba27288da2a78aa20bb82d60538ce280c832d053c16a7b4808683d8c2a542414b16a85a627288e604d83f216883c202e801627f82ee0518f167f18209051ce4633888fa102836104ec9b624b413716a85a627041337b48c65))) (q (q (ReplayFast.packedGroup 6 0xe801266a80061f6801638f80ce3588085008c03a00499aa2f880060208416005812e008401f00e801266a8be20018082105801604b801e008ce0e3828e2e38c8b4206c401f00e801266a8be2001808210584c63ff800a82fa2461f181620dc85ee02a826a3a3a485002c016004803a0018e120088be2002801e3ff8976325401f0df8be20208416131812e32081722ca8a9601587d5002c00600887da0208e12004803a04b8be2105800a009800600887da2f880821058016004803a04b8ffe010925a02180ce068816a0428e5200740277bf8026000820900cc10a0694023004803a00082f600889ee0844023384803a00499aa3208c962f68e3e10f801667b841200180023a781a2022808605a820a30b893229880d9005c03a00480068bf820e66a4007000819a004800667299aa3208c962f28022104400700c8e8e011803a004a24a3ff8be232587c601380520dd80020bd86120058baa82f80323a7800608e98f227d83aa08f867667a876a0c24053011803a004a24a3ff8be232587c600c80023a7800608e89f6058820a0418205013c04600e801289280162ea800244082f5011c03a004803f0009b4a0bd40330008032372803200082f6004a24a390a4021a2801a05994f608b9d9606d4033004803a1498032027923e02587922f880163258e0e38f9ed286b800630684068f48c0634e833500cc01200e87920fa94f600fa016001c00600c403b0008199007c9b61f180a5001c01605a8d2289281e9000c03a0078002004804641e808e06791f637498ce23598e605a8d2238481a248f804e01488f2001405305f801605d838a0cc83460af404f055907a02383a288b80c21d48ae209da0ee060403b0118002004803a1c44047000801e056868a3908e8200493923f6819e7aa8016017809201698ce7b4a37a09687c204340072aa8005000c01e000807a09d819e3de81560118be22d38a8204f4047004852a7878e2e2d54003007939a0008fda32080123258bca01d400300e8002633801e004819e394808e4d1816a0049ed2068a47a6ec403b7b480c5000c01e004801a000852a10d9e1e4d18e060ed40030078e52004815605798ce05a80162f8a24623e87c649e800214b8b527b481a236d8d51007c01e004803a1e498ce7b488d605a808606d80fa30a80e636da2fe08e81661478d22076923e0c480d500ec01e00498ce7b4816a0218c2a00ccbe28928c9636d8041008c24a08d401f00499aa6729ed223581b64ed81ae79f8395004c0ee00e801200c805203b801200780467828032008816a0188272348804d018c19a00c404700c808e7a3801e008816a004827a02e82f67b4808630a995608a9b0900cc01e004803a03b882288c80ba005880a008816a1959ed206881b6221401f008801200e80ee309801e8fea2321378119008c01200e98ce0bb80221379091008d8ce0b682ee004803a008803288c83ea13684c20058ada01983ae02c80462fb9ffa027892a22f81fe2688d720c782c616f81462a98445011c0160faa1b2238859a8ee80f201240338fe8023633801200e80ee0668821007c8228d18e99004c0460048d667fe8be69088e522f888fa46b801e34ea17219180160d880723258a021f18376082401f011801287ea4223948be223e91ae7fe8be6005836235980720188c9682f803a00880ee05a809a281923e7b4a0ce1dc87c60218c2a06d837603e80d20de401301180729088e522f888fa018a0be2f9801600e802203b85f601f801e027840602582ee0b7803201a816a7c48c32026801214f838e48f87727b498d674081b602180de01b80fa4358b461bb829101ac04601f84060bb809e2f98a0201a895501fc0462f88c9601c87c69088e5223e806231fa0be2f9801600e80ee105846e13084de01f8ada02da3363169f964ee8e8e03880a2109895e40d8aa225d83721ca80ae0939ce614f9a7d028c04602da336389a4222f8841613784c22f98a020b680a208281f20c740b72b680462f88416137a4222f989562388a020b680a3019820a02c870d01fc4167b4808613784c2005803a00880ee17d816a22d8abe48f809a281861e09b8c2a1dc81b603e8d1e0a490960c68fae79581d23fb82e6230892293f899e0289d920ce9b75019ce26090406302398e5011c04638d8e2e9088e5200e802203b8e8e3a7808601882f60bb82da0669a0203f8b46281807e1399f167a480160f387c60ec834201987be08a830a048811e25d820a02f89d101fc2da0bb818e01f81220c0834a16c83ce02d80160d087be0c2811e117820902dc1160498b8a0eb407f0bb82f608a821e019811624e8126159a35637883ae36e86f2047836269d40673e68015018c086019861e00c9e960188c2e2808129019c0860f1835a633816a91e8c2a04a404700e80221a6804623583c5011c03a03b8e5201980460bb4067187a18e018c03205a9f1230c8136063404700e802203b861e0668d92680403b02d803a0088a06019a3fa) (ReplayFast.packedGroup 2 0xe800600080120088e2e3a38e9e6f78a962a48a2211081423328be210584c600384460d480360a0a0b600b40230008006002801e32085222d48ada2b88029007c03a00499aa2f8800602084161f680160108ffe04b801e0088e3600c82a2009804900cc7c6891402700c8005008c022)) (ReplayFast.packedGroup 1 0x4800200e803d000c01e0028c821488166006a4127a68016))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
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
  have Z2681:=m.sepC 52 (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h22 h32 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u56 (R u38 (R u22 (zu 53 0 [55,37,21] (by decide)) 22) 38) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25680 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z907,(zp true [11,22,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1599,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1599,Z1599⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z175,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z175,Z175⟩,⟨(R u22 Z1044 22),(zp true [14,19,35] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1847,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z1847,Z1847⟩,⟨(R u56 Z2858 56),(zp false [20,51,54] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z347,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),Z347,Z347⟩,⟨(R u56 Z1208 56),(zp true [22,35,59] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u112 Z2093 112),(zp false [5,20,39] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk45.2.2.2.2.1.2,(zp false [33,51,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1368,(zp false [5,30] [40] 1 0 (by decide)),Z1368,Z1368⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u54 54) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z968,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z968,Z968⟩,⟨Z1615,(zp false [3,5,23] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2663,(R (zp false [17,53,57] [] 0 0 (by decide)) u54 54),Z2663,Z2663⟩⟩,⟨⟨Z194,(zp true [7,59] [32] 0 0 (by decide)),Z194,Z194⟩,⟨(R u22 Z1106 22),(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1880,(zp false [3,39,51] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2968 u62 62),(R (zp false [23,51,53] [] 0 0 (by decide)) u54 54),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z365,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),Z365,Z365⟩,⟨Z1255,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1255,Z1255⟩,⟨Z2195,(zp false [5,24,51] [] 0 0 (by decide)),Z2195,Z2195⟩,(R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨Z589,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z589,Z589⟩,⟨Z1422,(zp false [9,23] [40] 1 0 (by decide)),Z1422,Z1422⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z994,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,9,53] [] 0 0 (by decide)) u54 54),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u38 Z262 38),(zp true [11,62] [32] 0 1 (by decide)),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1164,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨(R (R u38 Z1964 38) u54 54),(zp false [5,9,20] [] 0 0 (by decide)),(R (R u38 Z1964 38) u54 54),(R (R u38 Z1964 38) u54 54)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1309,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1309,Z1309⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [7,41,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1492,(zp false [20,24] [40] 1 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1016,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1784,(zp false [3,20,23] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2828,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z325,(zp true [14,28] [32] 0 1 (by decide)),Z325,Z325⟩,⟨Z1184,(zp true [22,26,28] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R Z2046 u111 111),(zp false [5,17,39] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3073,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z484,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1325,(zp true [41,59,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,54,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,14,35] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u22 Z1536 22),(zp false [23,51] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z931 u86 86),(zp true [11,25,35] [] 0 0 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1603,(R (zp false [33,53] [40] 1 0 (by decide)) u54 54),Z1603,Z1603⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z181,(zp true [7,22] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1083,(zp true [14,22,28] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1853,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z351,(zp true [22,62] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R u56 (R u22 Z1217 22) 56),(zp true [22,38,62] [] 0 0 (by decide)),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,20,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [39,53,54] [] 0 0 (by decide)) u54 54),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,14,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1384,(zp false [5,51] [46] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 48 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z979,(zp true [11,35,59] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1619,(zp false [3,5,39] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2674,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u22 Z1119 22) u54 54),(zp true [14,35,41] [] 0 0 (by decide)),(R (R u22 Z1119 22) u54 54),(R (R u22 Z1119 22) u54 54)⟩,⟨Z1885,(zp false [3,39,63] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u126 Z2978 126),(R (zp false [23,53,63] [] 0 0 (by decide)) u54 54),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [28,59] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1278,(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),Z1278,Z1278⟩,⟨(R Z2204 u110 110),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [7,26,41] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1434 u32 32),(zp false [9,57] [40] 1 0 (by decide)),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 9 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z998,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1168,(zp true [19,28,35] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R (R u38 Z1969 38) u54 54),(zp false [5,9,33] [] 0 0 (by decide)),(R (R u38 Z1969 38) u54 54),(R (R u38 Z1969 38) u54 54)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z406,(R (zp true [31,62] [16] 1 0 (by decide)) u32 32),Z406,Z406⟩,⟨Z1313,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u54 54),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u126 (zu 63 1 [62,61,31] (by decide)) 126)⟩,⟨⟨Z688,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1507,(zp false [20,33] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.2.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 1 (by decide)),Z139,Z139⟩,⟨Z1022,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z1022,Z1022⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R Z2834 u120 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z331,(zp true [14,35] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1188,(zp true [22,26,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R u38 Z2050 38),(zp false [5,17,63] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3077,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u54 54) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z495,(zp true [7,11,25] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1341,(zp false [3,39] [40] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,17,53] [] 0 0 (by decide)) u54 54),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1584,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z936,(zp true [11,26,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1607,(zp false [51,63] [46] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2626,(R (zp false [17,33,53] [] 0 0 (by decide)) u54 54),Z2626,Z2626⟩⟩,⟨⟨Z186,(zp true [7,28] [32] 0 0 (by decide)),Z186,Z186⟩,⟨(R Z1093 u86 86),(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1862,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u54 54) u94 94),Z1862,Z1862⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z356,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),Z356,Z356⟩,⟨Z1235,(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),Z1235,Z1235⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,23,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(zp false [6,20] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 48 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z985,(zp true [11,41,62] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1623,(zp false [3,5,63] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨Z2678,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,25] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1152,(zp true [14,41,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1889,(zp false [5,6,20] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u126 Z2985 126),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u54 54) u94 94),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z383,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),Z383,Z383⟩,⟨Z1287,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z1287,Z1287⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,28,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1466,(zp false [17,51] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u54 54) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 57 2 (by decide)),Z88,Z88⟩,⟨Z1002,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u38 Z1744 38),(zp false [3,17,51] [] 0 0 (by decide)),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u56 Z2791 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1176,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1176,Z1176⟩,⟨Z2018,(zp false [5,9,63] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u54 54) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1317,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u54 54),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u126 (zu 63 1 [61,59,31] (by decide)) 126)⟩,⟨⟨Z750,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R Z1514 u94 94),(R (zp false [20,53] [40] 1 0 (by decide)) u54 54),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 62 1 (by decide)),Z160,Z160⟩,⟨Z1031,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2838 u120 120),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z336,(zp true [14,62] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1193,(zp true [22,28,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u56 Z2059 56),(zp false [5,18,54] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3100 u92 92),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u54 54) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,11,41] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(zp false [5,9] [40] 1 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [6,20,54] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1588,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z959,(zp true [11,28,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1611,(zp false [3,5,6] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u56 Z2647 56),(zp false [17,51,54] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,(zp true [7,35] [32] 0 0 (by decide)),Z190,Z190⟩,⟨(R u22 Z1098 22),(zp true [14,28,38] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1870,(zp false [3,30,39] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2949,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z360,(zp true [26,28] [16] 1 0 (by decide)),Z360,Z360⟩,⟨(R (R Z1251 u86 86) u120 120),(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2176,(zp false [5,23,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R u16 Z576 16),(zp true [7,22,35] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1415,(zp false [6,51] [40] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z990,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp false [3,6,63] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1158,(zp true [19,22,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u54 54),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 Z2991 126),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z391,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),Z391,Z391⟩,⟨Z1305,(zp true [28,35,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1477,(zp false [18,23] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 59 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1006,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1006,Z1006⟩,⟨(R Z1779 u102 102),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2797 56),(R (zp false [20,24,53] [] 0 0 (by decide)) u54 54),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z318,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z318,Z318⟩,⟨Z1180,(zp true [19,38,62] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2026,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,⟨Z3063,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z472,(zp true [38,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1321,(zp true [35,41,59] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1518,(zp false [23,24] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 62 5 (by decide)),Z164,Z164⟩,⟨(R Z1039 u92 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,(zp false [3,23,54] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2848 56),(zp false [20,33,39] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z343,(zp true [22,25] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1200,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1200,Z1200⟩,⟨(R u56 Z2068 56),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3104 u92 92),(zp false [30,54,63] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),(zp false [5,23] [40] 1 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1592,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1592,Z1592⟩,⟨Z2575,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2575,Z2575⟩,(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z923,(zp true [11,22,62] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1600,(zp false [30,51] [40] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z176,(zp true [7,14] [32] 0 0 (by decide)),Z176,Z176⟩,⟨(R u22 Z1051 22),(zp true [14,19,38] [] 0 0 (by decide)),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1849,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨(R u56 Z2859 56),(zp false [20,51,63] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z348,(zp true [22,35] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u56 Z1211 56),(zp true [22,35,62] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [5,20,51] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [33,53,57] [] 0 0 (by decide)) u54 54),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1369,(zp false [5,33] [40] 1 0 (by decide)),Z1369,Z1369⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z969,(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),Z969,Z969⟩,⟨Z1616,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1616,Z1616⟩,⟨Z2664,(R (zp false [17,53,63] [] 0 0 (by decide)) u54 54),Z2664,Z2664⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,59] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u22 Z1107 22),(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1882,(R (zp false [3,39,53] [] 0 0 (by decide)) u54 54),Z1882,Z1882⟩,⟨Z2970,(zp false [23,51,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z366,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),Z366,Z366⟩,⟨Z1267,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1267,Z1267⟩,⟨Z2201,(zp false [5,24,54] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [7,25,41] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1423,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1423,Z1423⟩,⟨(R u112 Z2478 112),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 55 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z995,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,17,18] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1165,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1165,Z1165⟩,⟨(R u38 Z1965 38),(zp false [5,9,23] [] 0 0 (by decide)),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [31,59] [16] 1 0 (by decide)) u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1310,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1310,Z1310⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u54 54),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1503,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1503,Z1503⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z1018,Z1018⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2831,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z328,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),Z328,Z328⟩,⟨Z1185,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1185,Z1185⟩,⟨(R Z2047 u111 111),(zp false [5,17,51] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3074,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u54 54) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z485,(zp true [7,11,14] [] 0 0 (by decide)),Z485,Z485⟩,⟨Z1326,(zp false [3,20] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 Z778 16),(zp true [11,14,41] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1542 u32 32) u62 62),(R (zp false [23,53] [40] 1 0 (by decide)) u54 54),(R (R Z1542 u32 32) u62 62),(R (R Z1542 u32 32) u62 62)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z932 u86 86),(zp true [11,25,59] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1604,(R (zp false [51,53] [40] 1 0 (by decide)) u54 54),Z1604,Z1604⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z183,(zp true [7,25] [16] 1 0 (by decide)),Z183,Z183⟩,⟨(R Z1089 u86 86),(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1856,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R u56 (R Z2864 u54 54) 56),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z353,(zp true [25,26] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R u56 Z1220 56),(zp true [22,41,59] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.2,(zp false [51,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1385,(R (zp false [5,53] [40] 1 0 (by decide)) u54 54),Z1385,Z1385⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z980,(zp true [11,38,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1620,(zp false [3,5,51] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R Z2675 u120 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R u22 Z1121 22) u54 54),(zp true [14,35,59] [] 0 0 (by decide)),(R (R u22 Z1121 22) u54 54),(R (R u22 Z1121 22) u54 54)⟩,⟨Z1886,(R (zp false [3,51,53] [] 0 0 (by decide)) u54 54),Z1886,Z1886⟩,⟨(R u126 Z2979 126),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [28,62] [16] 1 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1279,(zp true [26,38,41] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2205,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [7,26,59] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1435 u32 32),(zp false [17,20] [40] 1 0 (by decide)),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 55 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z999,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1731,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1172,(zp true [19,28,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1996,(zp false [5,9,51] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u54 54) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [31,62] [32] 0 0 (by decide)) u32 32),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1314,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z1314,Z1314⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,33,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩,⟨⟨Z696,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1509,(zp false [20,39] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,18,53] [] 0 0 (by decide)) u54 54),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 7 (by decide)),Z141,Z141⟩,⟨Z1025,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78),Z1025,Z1025⟩,⟨bk43.1.1.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R Z2835 u120 120),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u54 54) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z332,(zp true [14,38] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1189,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1189,Z1189⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z3078,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨Z499,(zp true [7,11,26] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1342,(zp false [3,39] [40] 1 0 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.2.1.1,(zp false [6,17,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R (R (R u16 Z802 16) u32 32) u48 48),(zp true [11,19,35] [] 0 0 (by decide)),(R (R (R u16 Z802 16) u32 32) u48 48),(R (R (R u16 Z802 16) u32 32) u48 48)⟩,⟨Z1585,(R (zp false [24,53] [40] 1 0 (by decide)) u54 54),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u54 54),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z941,(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),Z941,Z941⟩,⟨Z1608,(R (zp false [53,54] [40] 1 0 (by decide)) u54 54),Z1608,Z1608⟩,⟨Z2628,(zp false [17,39,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z187,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32),Z187,Z187⟩,⟨Z1094,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1094,Z1094⟩,⟨Z1863,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk49.2.2.2.1.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z357,(zp true [25,38] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1244,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,23,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1409 u92 92),(zp false [6,23] [40] 1 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 51 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z986,(zp true [11,59,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1624,(zp false [3,6,23] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R Z2679 u120 120),(R (R (zp false [18,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1153,(zp true [14,41,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1890,(zp false [5,6,23] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2987,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z385,(R (zp true [31,35] [32] 0 0 (by decide)) u32 32),Z385,Z385⟩,⟨Z1293,(R (zp true [28,31,59] [] 0 0 (by decide)) u32 32),Z1293,Z1293⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1467,(R (zp false [17,53] [40] 1 0 (by decide)) u54 54),Z1467,Z1467⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 57 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1003,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1755,(R (zp false [3,17,53] [] 0 0 (by decide)) u54 54),Z1755,Z1755⟩,⟨(R u56 Z2793 56),(R (zp false [20,23,53] [] 0 0 (by decide)) u54 54),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z300,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨Z1177,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1177,Z1177⟩,⟨Z2020,(zp false [5,17,20] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z455,(zp true [35,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1318,(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),Z1318,Z1318⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,51,53] [] 0 0 (by decide)) u54 54),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u126 (R u112 (zu 63 1 [61,47,31] (by decide)) 112) 126)⟩,⟨⟨Z761,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨(R Z1515 u94 94),(zp false [20,54] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 62 2 (by decide)),Z161,Z161⟩,⟨Z1034,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2845 56),(zp false [20,30,39] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z340,(zp true [19,25] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1195,(R (zp true [22,31,35] [] 0 0 (by decide)) u32 32),Z1195,Z1195⟩,⟨(R u56 (R u38 Z2061 38) 56),(zp false [5,18,63] [] 0 0 (by decide)),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z3101 u92 92),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u54 54) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,11,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(zp false [5,17] [40] 1 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,22,25] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1589,(R (R (zp false [27,53] [40] 1 0 (by decide)) u54 54) u92 92),Z1589,Z1589⟩,⟨bk113.2.1.1.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z960,(zp true [11,28,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1612,(zp false [3,5,9] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨Z2648,(zp false [17,51,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z191,(zp true [7,38] [32] 0 0 (by decide)),Z191,Z191⟩,⟨(R u22 Z1100 22),(zp true [14,28,41] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1875,(zp false [3,33,39] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2960,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1252 u120 120),(R (zp true [25,31,62] [] 0 0 (by decide)) u32 32),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2177,(zp false [5,23,63] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u126 (zu 61 1 [63,57,53] (by decide)) 126)⟩,⟨⟨(R u16 Z577 16),(zp true [7,22,41] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,(R (zp false [6,53] [40] 1 0 (by decide)) u54 54),Z1416,Z1416⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (zp false [9,20,53] [] 0 0 (by decide)) u54 54),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z991,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,9,20] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u54 54) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z244,(zp true [11,35] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1159,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1159,Z1159⟩,⟨bk109.1.2.1.1.1,(zp false [5,6,54] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2996,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z2996,Z2996⟩⟩,⟨⟨Z392,(R (zp true [31,38] [32] 0 0 (by decide)) u32 32),Z392,Z392⟩,⟨Z1306,(zp true [28,38,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1481,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1481,Z1481⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 59 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1007,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨(R Z1780 u102 102),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2807,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z320,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨Z1181,(zp true [19,41,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2032,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨Z3065,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u54 54) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z475,(zp true [41,59] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1322,(zp true [35,41,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u54 54),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u22 Z1524 22),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [7,11] [32] 0 0 (by decide)),Z165,Z165⟩,⟨(R Z1040 u92 92),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,(zp false [3,23,63] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2849 56),(zp false [20,39,51] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z344,(zp true [22,26] [32] 0 0 (by decide)),Z344,Z344⟩,⟨Z1201,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),Z1201,Z1201⟩,⟨(R u112 Z2080 112),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3105,(zp false [33,39,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,(zp false [5,24] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,22,35] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1593 u32 32),(R (R (zp false [29,53] [40] 1 0 (by decide)) u54 54) u94 94),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 38 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z924,(zp true [11,25,28] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1601,(zp false [30,51] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z177,(zp true [7,14] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1068,(zp true [14,19,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1850,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1850,Z1850⟩,⟨(R u56 Z2860 56),(R (zp false [20,53,63] [] 0 0 (by decide)) u54 54),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z349,(zp true [22,41] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R u22 Z1213 22),(zp true [22,38,41] [] 0 0 (by decide)),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,20,53] [] 0 0 (by decide)) u54 54),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [39,51,53] [] 0 0 (by decide)) u54 54),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1371,(zp false [5,51] [40] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,51,53] [] 0 0 (by decide)) u54 54),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (zp true [11,31,62] [] 0 0 (by decide)) u32 32),Z970,Z970⟩,⟨Z1617,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1617,Z1617⟩,⟨Z2669,(zp false [17,54,63] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,62] [32] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u22 Z1109 22),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1883,(zp false [3,39,54] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2972 u62 62),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [28,38] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1275,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1275,Z1275⟩,⟨(R Z2202 u110 110),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨(R Z613 u80 80),(zp true [7,25,59] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1428,(zp false [9,39] [40] 1 0 (by decide)),Z1428,Z1428⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R (zp false [9,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 55 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z996,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,17,20] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1166,(zp true [19,26,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R (R u38 Z1966 38) u54 54),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R (R u38 Z1966 38) u54 54),(R (R u38 Z1966 38) u54 54)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1311,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1311,Z1311⟩,⟨bk107.2.1.1.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u126 (zu 63 1 [62,61,59] (by decide)) 126)⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1504,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1504,Z1504⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 59 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),Z1019,Z1019⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2832,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2832,Z2832⟩⟩,⟨⟨Z329,(R (zp true [14,31] [32] 0 0 (by decide)) u32 32),Z329,Z329⟩,⟨Z1186,(zp true [22,26,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R Z2048 u111 111),(R (zp false [5,17,53] [] 0 0 (by decide)) u54 54),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3075,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z488,(zp true [7,11,19] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1327,(zp false [3,23] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [6,17,20] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [11,14,59] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1572,(zp false [23,54] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z933,(zp true [11,25,62] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1605,(zp false [51,54] [40] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(zp true [7,25] [32] 0 0 (by decide)),Z184,Z184⟩,⟨(R Z1090 u86 86),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1858,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨(R u56 Z2865 56),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z354,(zp true [25,28] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1232,(zp true [22,41,62] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1397,(zp false [5,54] [40] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z983,(zp true [11,38,59] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1621,(R (zp false [3,5,53] [] 0 0 (by decide)) u54 54),Z1621,Z1621⟩,⟨(R Z2676 u120 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,19] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1148,(zp true [14,38,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1887,(zp false [3,51,54] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u126 Z2983 126),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z380,(zp true [28,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1281,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z1281,Z1281⟩,⟨(R Z2206 u110 110),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1437,(zp false [17,23] [40] 1 0 (by decide)),Z1437,Z1437⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1000,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R u38 Z1742 38),(zp false [3,17,33] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2787,(zp false [20,23,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1173,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1173,Z1173⟩,⟨Z2006,(R (zp false [5,9,53] [] 0 0 (by decide)) u54 54),Z2006,Z2006⟩,⟨bk107.2.2.2.1.1,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1315,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z1315,Z1315⟩,⟨bk107.1.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨Z724,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1510,(zp false [20,51] [40] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 62 0 (by decide)),Z158,Z158⟩,⟨Z1027,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,20,53] [] 0 0 (by decide)) u54 54),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2836 u120 120),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z334,(zp true [14,41] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1190,(zp true [22,28,35] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u56 Z2055 56),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3089,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z500,(zp true [7,11,28] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1343,(zp false [3,39] [46] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1586,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1586,Z1586⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z957,(zp true [11,28,35] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1609,(R (zp false [53,57] [40] 1 0 (by decide)) u54 54),Z1609,Z1609⟩,⟨(R u56 Z2645 56),(R (zp false [17,39,53] [] 0 0 (by decide)) u54 54),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z188,(R (zp true [7,31] [32] 0 0 (by decide)) u32 32),Z188,Z188⟩,⟨(R u22 Z1096 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1864,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1864,Z1864⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zp true [25,59] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2155,(zp false [5,23,51] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u126 (zu 61 1 [60,63,57] (by decide)) 126)⟩,⟨⟨Z565,(zp true [7,22,28] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1410 u92 92),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [9,20,23] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 51 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z988,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1660,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1660,Z1660⟩,⟨(R Z2680 u120 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1154,(zp true [19,22,25] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u126 Z2989 126),(R (zp false [24,30,53] [] 0 0 (by decide)) u54 54),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z386,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),Z386,Z386⟩,⟨Z1301,(R (zp true [28,31,62] [] 0 0 (by decide)) u32 32),Z1301,Z1301⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1468,(zp false [17,54] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 57 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1004,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1772,(zp false [3,17,63] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u56 Z2795 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z310,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z310,Z310⟩,⟨Z1178,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1178,Z1178⟩,⟨Z2021,(zp false [5,17,23] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z3047,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩,⟨⟨Z459,(zp true [38,41] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1319,(zp true [35,38,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,51,54] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩,⟨⟨Z764,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨(R Z1516 u94 94),(zp false [20,57] [40] 1 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2521 113),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 62 3 (by decide)),Z162,Z162⟩,⟨(R Z1036 u92 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2846 56),(R (zp false [20,30,53] [] 0 0 (by decide)) u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z341,(zp true [19,28] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1196,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1196,Z1196⟩,⟨(R u38 Z2062 38),(zp false [5,20,23] [] 0 0 (by decide)),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z3102 u92 92),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,11,62] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(zp false [5,18] [40] 1 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,22,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1590,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1590,Z1590⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z962,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z962,Z962⟩,⟨Z1613,(zp false [3,5,17] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨Z2652,(zp false [17,51,63] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z192,(zp true [7,41] [16] 1 0 (by decide)),Z192,Z192⟩,⟨(R u22 Z1101 22),(zp true [14,28,62] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1876,(zp false [3,33,51] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2961,(R (zp false [23,30,53] [] 0 0 (by decide)) u54 54),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1253 u86 86) u120 120),(zp true [25,35,59] [] 0 0 (by decide)),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2178,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) 126)⟩,⟨⟨Z579,(zp true [7,22,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1417,(zp false [9,17] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,23,53] [] 0 0 (by decide)) u54 54),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 54 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z992,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R (R Z1676 u80 80) u92 92),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z247,(zp true [11,38] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1160,(zp true [19,22,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1939 u102 102),(zp false [5,6,63] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk43.2.2.2.2.1.1,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z395,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z395,Z395⟩,⟨Z1307,(zp true [28,41,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,35,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1489,(R (zp false [18,53] [40] 1 0 (by decide)) u54 54),Z1489,Z1489⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 59 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1008,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1781,(zp false [3,18,51] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2813,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2813,Z2813⟩⟩,⟨⟨Z321,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z321,Z321⟩,⟨Z1182,(zp true [19,59,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R Z2043 u111 111),(zp false [5,17,30] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3067,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z478,(zp true [41,62] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1323,(zp true [38,41,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u54 54),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1525,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1525,Z1525⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u54 54),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [7,11] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R Z1041 u92 92),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1840,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1840,Z1840⟩,⟨(R u56 Z2850 56),(R (zp false [20,39,53] [] 0 0 (by decide)) u54 54),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z345,(zp true [22,28] [16] 1 0 (by decide)),Z345,Z345⟩,⟨(R u22 Z1204 22),(zp true [22,35,38] [] 0 0 (by decide)),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2082,(zp false [5,20,30] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [33,39,53] [] 0 0 (by decide)) u54 54),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z512,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z512,Z512⟩,⟨Z1362,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1362,Z1362⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 6 2 (by decide))⟩,⟨⟨Z883,(zp true [11,22,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R Z1596 u32 32),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z930 u86 86),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1602,(R (zp false [30,53] [40] 1 0 (by decide)) u54 54),Z1602,Z1602⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u54 54) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z178,(zp true [7,22] [32] 0 0 (by decide)),Z178,Z178⟩,⟨Z1082,(zp true [14,19,62] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1851,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z1851,Z1851⟩,⟨(R u56 (R Z2861 u54 54) 56),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z350,(zp true [22,59] [32] 0 1 (by decide)),Z350,Z350⟩,⟨(R u56 (R u22 Z1214 22) 56),(zp true [22,38,59] [] 0 0 (by decide)),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [5,20,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [39,51,63] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1383,(zp false [5,51] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(zp false [9,17,20] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 10 (by decide)),Z35,Z35⟩,⟨Z971,(zp true [11,35,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1618,(zp false [3,5,33] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2670,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z2670,Z2670⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u22 Z1112 22),(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1884,(zp false [3,39,57] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u126 Z2973 126),(R (zp false [23,53,57] [] 0 0 (by decide)) u54 54),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [28,41] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1276,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1276,Z1276⟩,⟨(R Z2203 u110 110),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1429,(R (zp false [9,53] [40] 1 0 (by decide)) u54 54),Z1429,Z1429⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 55 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z997,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,54,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1167,(R (zp true [19,28,31] [] 0 0 (by decide)) u32 32),Z1167,Z1167⟩,⟨(R (R u38 Z1967 38) u54 54),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R (R u38 Z1967 38) u54 54),(R (R u38 Z1967 38) u54 54)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [31,62] [16] 0 0 (by decide)) u32 32),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1312,(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),Z1312,Z1312⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u126 (R u112 (zu 63 1 [62,61,47] (by decide)) 112) 126)⟩,⟨⟨(R u16 Z685 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1506,(zp false [20,30] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1021,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1021,Z1021⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2833,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z330,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),Z330,Z330⟩,⟨Z1187,(zp true [22,26,38] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2049,(zp false [5,17,54] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z3076,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z489,(zp true [7,11,22] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1330,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1330,Z1330⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [11,14,62] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1583,(zp false [23,57] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z934 u86 86),(zp true [11,26,35] [] 0 0 (by decide)),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1606,(zp false [51,63] [40] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u54 54),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z185,(zp true [7,26] [32] 0 0 (by decide)),Z185,Z185⟩,⟨(R Z1091 u86 86),(zp true [14,22,38] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1859,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨(R u56 (R Z2866 u54 54) 56),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1233,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),Z1233,Z1233⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,23,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1407 u92 92),(zp false [5,57] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z984,(zp true [11,41,59] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1622,(zp false [3,5,54] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R Z2677 u120 120),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,22] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1151,(zp true [14,38,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1888,(zp false [5,6,17] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u126 Z2984 126),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z382,(R (zp true [31,35] [16] 0 0 (by decide)) u32 32),Z382,Z382⟩,⟨Z1286,(R (zp true [28,31,38] [] 0 0 (by decide)) u32 32),Z1286,Z1286⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z618,(zp true [7,28,41] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R Z1439 u32 32),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 57 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1001,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u38 Z1743 38),(zp false [3,17,39] [] 0 0 (by decide)),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u56 Z2790 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1175,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1175,Z1175⟩,⟨Z2017,(zp false [5,9,54] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1316,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1316,Z1316⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u126 (R u112 (zu 63 1 [61,59,47] (by decide)) 112) 126)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1513 u94 94),(zp false [20,51] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 6 (by decide)),Z159,Z159⟩,⟨Z1028,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2837 u120 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z335,(zp true [14,59] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1192,(zp true [22,28,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2056,(zp false [5,18,51] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z3099,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u54 54) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z501,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z501,Z501⟩,⟨Z1353,(R (zp false [3,53] [40] 1 0 (by decide)) u54 54),Z1353,Z1353⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1587,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1587,Z1587⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z958,(zp true [11,28,38] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1610,(zp false [54,63] [40] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u56 Z2646 56),(R (zp false [17,51,53] [] 0 0 (by decide)) u54 54),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z189,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z189,Z189⟩,⟨(R u22 Z1097 22),(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1869,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨Z2946,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u54 54) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z359,(zp true [25,62] [16] 1 0 (by decide)),Z359,Z359⟩,⟨(R (R Z1250 u86 86) u120 120),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2175,(R (zp false [5,23,53] [] 0 0 (by decide)) u54 54),Z2175,Z2175⟩,(R u126 (zu 61 1 [60,63,53] (by decide)) 126)⟩,⟨⟨Z573,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),Z573,Z573⟩,⟨(R Z1411 u92 92),(zp false [6,30] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 51 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z989,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),Z989,Z989⟩,⟨(R (R Z1673 u92 92) u94 94),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2681,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1155,(zp true [19,22,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 Z2990 126),(zp false [24,30,54] [] 0 0 (by decide)),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z389,(R (zp true [31,38] [16] 0 0 (by decide)) u32 32),Z389,Z389⟩,⟨Z1304,(zp true [28,35,41] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u54 54) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1471,(zp false [18,20] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 21 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1005,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1005,Z1005⟩,⟨(R Z1778 u102 102),(zp false [3,18,23] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2796 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z315,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z315,Z315⟩,⟨Z1179,(zp true [19,35,59] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2023,(zp false [5,17,24] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z3052,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z471,(zp true [38,59] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1320,(zp true [35,38,62] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2242,(zp false [5,51,57] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 0 0 (by decide))⟩,⟨⟨Z767,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨(R Z1517 u94 94),(zp false [20,63] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2522,(zp false [17,20,30] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 27 5 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 62 4 (by decide)),Z163,Z163⟩,⟨Z1038,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u54 54),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2847 56),(zp false [20,30,54] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z342,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),Z342,Z342⟩,⟨Z1197,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),Z1197,Z1197⟩,⟨(R u56 (R u38 Z2065 38) 56),(zp false [5,20,24] [] 0 0 (by decide)),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R Z3103 u92 92),(R (zp false [30,51,53] [] 0 0 (by decide)) u54 54),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z509,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z509,Z509⟩,⟨(R Z1357 u92 92),(zp false [5,20] [40] 1 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,22,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1591,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1591,Z1591⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z967,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z967,Z967⟩,⟨Z1614,(zp false [3,5,20] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2662,(R (zp false [17,53,54] [] 0 0 (by decide)) u54 54),Z2662,Z2662⟩⟩,⟨⟨Z193,(zp true [7,41] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R u22 Z1103 22),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1879,(zp false [3,33,54] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2962,(R (zp false [23,33,53] [] 0 0 (by decide)) u54 54),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z364 16),(zp true [26,38] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1254,Z1254⟩,⟨Z2179,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨(R u16 Z582 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,(zp false [9,20] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z993,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z993,Z993⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [3,9,39] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u22 Z261 22),(zp true [11,59] [32] 0 1 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1161,(zp true [19,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u38 Z1956 38),(zp false [5,9,17] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨bk43.2.2.2.2.1.2,(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u54 54) u92 92) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z398,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z398,Z398⟩,⟨Z1308,(zp true [28,41,62] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u43 Z2225 43),(zp false [5,30,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,41,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1490,(zp false [20,23] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 8 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1009,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),Z1009,Z1009⟩,⟨(R Z1782 u102 102),(R (zp false [3,18,53] [] 0 0 (by decide)) u54 54),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2827,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z323,(zp true [14,25] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1183,(zp true [22,25,35] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨(R Z2044 u111 111),(zp false [5,17,33] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3070,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z480,(zp true [59,62] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1324,(zp true [38,41,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u54 54),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u22 Z1527 22),(zp false [23,33] [40] 1 0 (by decide)),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z173,Z173⟩,⟨Z1042,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z1841,(zp false [3,24,39] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u56 Z2857 56),(R (zp false [20,51,53] [] 0 0 (by decide)) u54 54),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z346,(R (zp true [22,31] [32] 0 0 (by decide)) u32 32),Z346,Z346⟩,⟨(R u56 (R u22 Z1205 22) 56),(zp true [22,35,41] [] 0 0 (by decide)),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨(R u112 Z2084 112),(zp false [5,20,33] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [33,51,53] [] 0 0 (by decide)) u54 54),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1365,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1365,Z1365⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 6 3 (by decide))⟩,⟨⟨(R u22 Z894 22),(zp true [11,22,41] [] 0 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1597 u32 32),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
