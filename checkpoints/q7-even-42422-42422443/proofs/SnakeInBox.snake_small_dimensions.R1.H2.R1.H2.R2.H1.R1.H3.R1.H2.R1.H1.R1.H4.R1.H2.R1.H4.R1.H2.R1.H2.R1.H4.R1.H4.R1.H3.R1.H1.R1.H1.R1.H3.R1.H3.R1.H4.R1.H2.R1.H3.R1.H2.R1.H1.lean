import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 15772000419) (lf 9371810766343270563868) (lf 15772000419) (lf 15772000419)) (node (lf 1974479) (lf 135798813687816) (lf 1974479) (lf 1974479)) (node (lf 17248952557) (lf 990869990327156750) (lf 17248952557) (lf 17248952557))) (node (node (lf 92919001325701) (lf 1035935127954047016) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702859460773) (lf 8855211866882985787432) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 1062958375723958342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8191237177614407335996) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429642887) (lf 5829873772398985314328) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899919622172) (lf 9298023798844391161900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668572) (lf 8117450172732132589576) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590897)) (node (node (lf 1297089473536049176) (lf 9150620972045170425880) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1459221260487139394) (lf 1144030867007455316) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925347) (lf 891820487754694724) (lf 1925347) (lf 1925347)) (lf 3326245))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 9150593952646429409308) (lf 15906218149) (lf 15906218149)) (node (lf 6241820755) (lf 108863664783430) (lf 6241820755) (lf 6241820755)) (node (lf 1859763) (lf 8191093043734633545754) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873598986) (lf 1026927929504596020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1368215) (lf 9150449844055423057960) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 693631317556019208) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768189) (lf 8707863105269526151228) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 981886983952629915) (lf 6346436649659320827928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472877) (lf 9298023799943902789678) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 9445723832432693313544) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002305)) (node (node (lf 88255274414894044026257412) (lf 6346436651858344083484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 1117024662405972080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639725) (lf 1071977666989375580) (lf 139104127639725) (lf 139104127639725)) (lf 3277117))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 131403384938639) (lf 7084306415907579953182) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 846775145766289422) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549845) (lf 8707755000186771390490) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161207443) (lf 123158725681248) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 8855446054063609479208) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 8117206978352254140424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345000124) (lf 8781650085962545086532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607389) (lf 7084387477402337886232) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 9298023803242437673012) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 999877191997833230) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171569856)) (node (node (lf 8412526037914533249156) (lf 8264916049926136627228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 9150612004428334268512) (lf 876623) (lf 876623)) (node (lf 110621361578709332567638062) (lf 693632414920163342) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 1080971123422527516) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667130408) (lf 8265006123018195828766) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1549291054145634328) (lf 135800692736036) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141303956283577) (lf 9445579732637779984420) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 810733705035399300) (lf 1035951072684589152) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1548349) (lf 900815594528817196) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 6936714436824497684488) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 1062970465587101788) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 1144024266716463128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744829) (lf 8855392024062220468288) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129454227497) (lf 882795696313892900) (lf 62129454227497) (lf 62129454227497)) (lf 3260687)) (node (node (lf 1384489) (lf 9371729701549977747484) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 9372081028500401651824) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 8707709957593427836942) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293533)))) (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 15772115107) (lf 1035937875927810076) (lf 15772115107) (lf 15772115107)) (node (lf 1974497) (lf 1153057303420731400) (lf 1974497) (lf 1974497)) (node (lf 2056437) (lf 999877189581914126) (lf 2056437) (lf 2056437))) (node (node (lf 13490266249) (lf 1144021519011135528) (lf 13490266249) (lf 13490266249)) (node (lf 93696104730989123072213014) (lf 8264925063722461151272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 120958292394076) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 9445615774628938547260) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 7084252369413516525592) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187741) (lf 8412670155297269645356) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 8781532959386884407304) (lf 15772459235) (lf 15772459235)) (lf 70926889525313)) (node (node (lf 1351843) (lf 9372062965723380514840) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1117010368754810966) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930605) (lf 1062957273595084868) (lf 68727060930605) (lf 68727060930605)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 9298185919634883772444) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916741) (lf 122057804316766) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 8191201130125690634266) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745353871) (lf 109964250529850) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 1026930677478359080) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 891789701160681480) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 1071960072790016060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4093878299) (lf 7895963151853741735960) (lf 4093878299) (lf 4093878299)) (node (lf 139100905906333) (lf 1080973873409556526) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079461) (lf 1062924286098735112) (lf 134706081079461) (lf 134706081079461)) (lf 141304358904001)) (node (node (lf 99517413499043) (lf 900812294920142876) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044231) (lf 1144050658216755320) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 1071978766501003358) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 954870333587488792) (lf 1006706695) (lf 1006706695)) (node (lf 4362461229) (lf 8855193846986918133790) (lf 4362461229) (lf 4362461229)) (node (lf 9076798001593970114710) (lf 891811142040076302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 8781641055673546145818) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295441555) (lf 136352865214584) (lf 14295441555) (lf 14295441555)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 8781289765007005958152) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 9445795923012080205892) (lf 2089087) (lf 2089087))) (node (node (lf 2080595983) (lf 9150422813661565763608) (lf 2080595983) (lf 2080595983)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846534) (lf 1152999579328708622) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163)) (node (node (lf 6912548903) (lf 9297933718055750565916) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 9150666047623862812768) (lf 1695939) (lf 1695939)) (node (lf 132507192058031) (lf 7231862345302922264590) (lf 132507192058031) (lf 132507192058031)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 878307491057238046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482931) (lf 1026930676807270430) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 1112511166368432188) (lf 6376104027) (lf 6376104027)) (node (lf 136905708437688) (lf 8707745998485074772004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087519223940) (lf 1144037463741677664) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723839311931) (lf 8264952087519248678956) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8191093033839028895752) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 1062971565098729566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362330141) (lf 9150539907251877609496) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151800) (lf 9298167925027583557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196222757368004648) (lf 90169349570596) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195163)) (node (node (lf 7046897705) (lf 7822257242551085383708) (lf 7046897705) (lf 7046897705)) (node (lf 1958095) (lf 76974941724680) (lf 1958095) (lf 1958095)) (node (lf 7584211053) (lf 8117450176030667472910) (lf 7584211053) (lf 7584211053)) (lf 3244383)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 128655344107682) (lf 1144024266984898588) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430150867) (lf 135799216635918) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1062927584633618446) (lf 2056439) (lf 2056439))) (node (node (lf 221195) (lf 109964250415148) (lf 221195) (lf 221195)) (node (lf 1515671) (lf 8412553059507934543912) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 135804585050206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492541) (lf 8781541995173441486908) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85232590831888008332066826) (lf 9150287705672744402968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 9298167914032467279916) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442787) (lf 891787499989942280) (lf 15772442787) (lf 15772442787)) (lf 70926620958785)) (node (node (lf 1859747) (lf 6862900449926877265948) (lf 1859747) (lf 1859747)) (node (lf 954873085387358340) (lf 1117015866312949856) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429788193594314407980) (lf 999907978323411014) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 9150666010240467468316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416773) (lf 129754385711212) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 9445579727140221845530) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171593) (lf 963877535526600768) (lf 1171593) (lf 1171593)) (node (lf 4362543145) (lf 1144024267790204968) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 1062926487001071624) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 9445804925813288452156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361549) (lf 8855193843688383250456) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 9150593962542034059310) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 9445795890026731372552) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 8855193845887406506012) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 8412724220483030745172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598572) (lf 140746884644968) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 1116999920173121560) (lf 4765048839) (lf 4765048839)) (node (lf 7583834159) (lf 7895981169550786134046) (lf 7583834159) (lf 7583834159)) (node (lf 8120967255) (lf 98415820996622) (lf 8120967255) (lf 8120967255)) (node (lf 974935) (lf 1062934181703385114) (lf 974935) (lf 974935))) (node (node (lf 10537345157) (lf 1008922877850550356) (lf 10537345157) (lf 10537345157)) (node (lf 11585104751532957909018) (lf 8855473075661373751336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612375) (lf 7231817306008113594376) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634616894) (lf 8707863110767084290118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 9150449835259330035736) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 963880284305670208) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 891797398010511386) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211529)) (node (node (lf 11342766215) (lf 7822203199355556839452) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 9372063005305799114848) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 738668411193950222) (lf 140203773485231) (lf 140203773485231)) (lf 3178841))) (node (node (node (lf 1188972293469052934) (lf 878296496611885096) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482805) (lf 8855446048566051340318) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 1153024870713393212) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 1117019164512288870) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 8264979109117012951084) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838175) (lf 7231970428395444469768) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841377) (lf 9445804952201567518828) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6510092319) (lf 8855446045267516456984) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 882808890453426236) (lf 7449976939) (lf 7449976939)) (lf 3211553)) (node (node (lf 828755251310133384) (lf 9150422815860589019164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893165199) (lf 806229004821676040) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 8781532962685419290638) (lf 70926084186217) (lf 70926084186217)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 8265105201110486532124) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 103366106644540) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 9445795893325266255886) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 878304193998700596) (lf 1171471) (lf 1171471)) (node (lf 1466519) (lf 7896071247040891846696) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 140749501890664) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 8707854098070271393852) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557138605) (lf 7084387489496965791790) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971941) (lf 8191345235418162102280) (lf 59930430971941) (lf 59930430971941)) (lf 116061638501487749844697152)) (node (node (lf 55528894308389) (lf 8264852999531353325596) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1080989268317175908) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1153030365654286406) (lf 139104396091627) (lf 139104396091627)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 140749501988992) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 8707745992987516633114) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237139) (lf 1135014321366990912) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 8265105207707556298792) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 6051171642093026263048) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 8707854102468317904964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 8264916047727113371672) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 7084387492795500675124) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820014244) (lf 846754804666957838) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141303956119745)) (node (node (lf 125906229436549) (lf 6420241642551826022428) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 8855446079352376918102) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 6051225688587089690638) (lf 62129856897071) (lf 62129856897071)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 13355786375) (lf 13355786375)) (node (lf 7583834153) (lf 7084333437505344225310) (lf 7583834153) (lf 7583834153)) (node (lf 6510256153) (lf 1112519959374577678) (lf 6510256153) (lf 6510256153)) (node (lf 2023639) (lf 8117414159328276348964) (lf 2023639) (lf 2023639))) (node (node (lf 14295441541) (lf 1080981571400237142) (lf 14295441541) (lf 14295441541)) (node (lf 16845873339) (lf 9372026945722454507560) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 693629116385280008) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 9445804931310846591046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218043535) (lf 1008916277895102488) (lf 122606218043535) (lf 122606218043535)) (node (lf 532541) (lf 1117002671636545600) (lf 532541) (lf 532541)) (node (lf 66528037642343) (lf 1062934183850901530) (lf 66528037642343) (lf 66528037642343)) (lf 3326217)) (node (node (lf 11745419399) (lf 8486285986010308657180) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 9150666049822886068324) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 7305757407988951777294) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178845))) (node (node (node (lf 13490004103) (lf 109964250382376) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 7822194198753371848744) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 1071964475467087940) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 1071946878650482724) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671546515) (lf 1144046259834699888) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 7822284272944942678060) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 846751503716155400) (lf 15101321437) (lf 15101321437)) (lf 70927023808577)) (node (node (lf 6510092313) (lf 8486529178191163850776) (lf 6510092313) (lf 6510092313)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (node (lf 1941739) (lf 103363489103932) (lf 1941739) (lf 1941739)) (lf 3178789)) (node (node (lf 101166412497032) (lf 8265006121918684200988) (lf 101166412497032) (lf 101166412497032)) (node (lf 16174932169) (lf 1112497968739041288) (lf 16174932169) (lf 16174932169)) (node (lf 13577380161132323242088) (lf 891790798524825614) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 15772115117) (lf 954873082634993692) (lf 15772115117) (lf 15772115117)) (node (lf 16175079625) (lf 1062947927477813256) (lf 16175079625) (lf 16175079625)) (node (lf 140753663541484) (lf 8707854072781503954958) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 110511187370117) (lf 1080971124227833896) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443220149) (lf 9150359772062875484200) (lf 16443220149) (lf 16443220149)) (node (lf 1810525) (lf 1112518863621029958) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 882808888037507132) (lf 16846250171) (lf 16846250171))) (node (node (lf 7895918115861830975622) (lf 6198808653873847435288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714830349899516968988) (lf 1035937877001551916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (lf 70926889590881)) (node (node (lf 1297089473536032792) (lf 9150666008041444212760) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1459212463387459588) (lf 1008923977697722454) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056427) (lf 990899679557025860) (lf 2056427) (lf 2056427)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 12684992653) (lf 9298167905236374257692) (lf 12684992653) (lf 12684992653)) (node (lf 6241820741) (lf 135802974732358) (lf 6241820741) (lf 6241820741)) (node (lf 1728691) (lf 738675008263716890) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044522893318) (lf 1080971125033140276) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2023591) (lf 9371810772940340330536) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 738667313829806088) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 8781650081564498575420) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981886983818403986) (lf 7084306412609045069848) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472861) (lf 1008916279371497518) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 999873891047030792) (lf 130307497681061) (lf 130307497681061)) (lf 141304358969585)) (node (node (lf 88255274414894044227608580) (lf 6420223628153316507676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486189767) (lf 1135039060915486832) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 1153042460282191964) (lf 139104396091621) (lf 139104396091621)) (lf 3309885))) (node (node (node (lf 1613957) (lf 3309953) (lf 1613957) (lf 1613957)) (node (lf 131404458745999) (lf 900812295054360606) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 1112492471583473678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8781541976481743814682) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161240211) (lf 125357748936804) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 9150593959243499175976) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 8190993954647226564616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513899808129212) (lf 1062957271447568452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 7822257240352062128152) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 8855446060660679245876) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 78074721665038) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506746634698944)) (node (node (lf 8412526040113556504708) (lf 8412490002516081475612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 9298185957018279116896) (lf 876611) (lf 876611)) (node (lf 132507192090855) (lf 8707556835206096961550) (lf 132507192090855) (lf 132507192090855)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 1116999920441557020) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667114024) (lf 8855301933377975222302) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1549304248956272664) (lf 1071955128611618852) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 140754200477940) (lf 8117450188125295378468) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 954848893111255172) (lf 1080987068958376032) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738222026805) (lf 8264925065921484406828) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 7231862342004387381256) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 1071977664976060508) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459918) (lf 7896161310237346398232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728441) (lf 9371909865326282195008) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500738601) (lf 891802895568650276) (lf 66527500738601) (lf 66527500738601)) (lf 3293455)) (node (node (lf 2751766537) (lf 6862999529118679597084) (lf 2751766537) (lf 2751766537)) (node (lf 7449731087) (lf 9372081032898448162936) (lf 7449731087) (lf 7449731087)) (node (lf 1974385) (lf 8781496933888400261134) (lf 1974385) (lf 1974385)) (lf 3342685)))) (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 102266259734690) (lf 1080973872201596956) (lf 102266259734690) (lf 102266259734690)) (node (lf 131956429406408) (lf 78074721230862) (lf 131956429406408) (lf 131956429406408)) (node (lf 2007267) (lf 8707863079980758712334) (lf 2007267) (lf 2007267))) (node (node (lf 110512261243017) (lf 878300894926897196) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515699) (lf 8412499016312405999656) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 135804450832476) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 8191246184813662093372) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12416393353) (lf 900805697581842456) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472891) (lf 9150539918246993887276) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 9445615746041636225032) (lf 15369789603) (lf 15369789603)) (lf 70926889394241)) (node (node (lf 15235063971) (lf 9372080980121890029592) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 1144031966519083094) (lf 117111478853765) (lf 117111478853765)) (node (lf 68726792429613) (lf 1071964472849842244) (lf 68726792429613) (lf 68726792429613)) (lf 3326257))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304812884133) (lf 9371972895929856196636) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206597) (lf 135804585345118) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 846761399320805402) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892837519) (lf 1080971125435793466) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 1035937876733116456) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 990868892963012616) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 1153024867290644540) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241361947) (lf 8264898033328603856920) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697948) (lf 1117002670428586030) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 1071931485487693832) (lf 130307497435301) (lf 130307497435301)) (lf 141304358772929)) (node (node (lf 125905692565667) (lf 8264898035527627112476) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093634) (lf 1144052857240010876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 1153043559793819742) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 963877532842246168) (lf 4764803079) (lf 4764803079)) (node (lf 7583686701) (lf 9371702681051725103134) (lf 7583686701) (lf 7583686701)) (node (lf 6510272597) (lf 990890333842407438) (lf 6510272597) (lf 6510272597)) (node (lf 991351) (lf 9445723842328297963546) (lf 991351) (lf 991351))) (node (node (lf 12147990675) (lf 138551888470140) (lf 12147990675) (lf 12147990675)) (node (lf 16711622809) (lf 8855464068462118993960) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 9445372551661757775880) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 8707854103567829532742) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6375596059) (lf 900825488791437336) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 9298023806540972556346) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846502) (lf 738675010679635994) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)) (node (node (lf 6912598055) (lf 9371720694350722990108) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 9298240000213807661152) (lf 1794255) (lf 1794255)) (node (lf 140203907735759) (lf 7305649321597894688782) (lf 140203907735759) (lf 140203907735759)) (lf 3293515))) (node (node (node (lf 1188963496369373188) (lf 109964250300446) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1532083) (lf 1080973872335814686) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 103366106349628) (lf 6241869851) (lf 6241869851)) (node (lf 140754200477880) (lf 9445615761434799013924) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 954862087519273092) (lf 1080989267981631588) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 738665112659066888) (lf 6510338141) (lf 6510338141)) (node (lf 2105473) (lf 8781713150650979549278) (lf 2105473) (lf 2105473))) (node (node (lf 6509813789) (lf 8265105198911463276568) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922748) (lf 9371954901322555981888) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282196226605860044840) (lf 1062939681409040420) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277083)) (node (node (lf 7046766601) (lf 8264979100320919928860) (lf 7046766601) (lf 7046766601)) (node (lf 1695887) (lf 135799082385416) (lf 1695887) (lf 1695887)) (node (lf 70926084202601) (lf 8191237152325639897102) (lf 70926084202601) (lf 70926084202601)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 128655344124066) (lf 8412670146501176623132) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698586323) (lf 98416626597914) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1071934784022577166) (lf 2023651) (lf 2023651))) (node (node (lf 10537246853) (lf 1026927928967725100) (lf 10537246853) (lf 10537246853)) (node (lf 2023609) (lf 8855274917277769089064) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 129754385449064) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889361469) (lf 9445624781828193304636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85232590957989897477251082) (lf 6198817661073102192664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399599773) (lf 9298185928430976794668) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 8707754990291166740488) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926084087873)) (node (node (lf 1351717) (lf 7084261378811794538524) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1135030264822464608) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788191944845590572) (lf 108861047242822) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 135805524869228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 7305793443383040573466) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155209) (lf 1008913531800387648) (lf 1155209) (lf 1155209)) (node (lf 8120705081) (lf 7896161319033439420456) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 1071933686255829000) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 8707755023276515573828) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684861595) (lf 9150341748868272947224) (lf 12684861595) (lf 12684861595)) (node (lf 4362592315) (lf 9298167915131978907694) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 9445804897225986129928) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 8855446078252865290324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366828) (lf 1071986463082397804) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 1135014318682636312) (lf 9597689991) (lf 9597689991)) (node (lf 4362444841) (lf 8264916051025648255006) (lf 4362444841) (lf 4362444841)) (node (lf 6510272537) (lf 135799216341006) (lf 6510272537) (lf 6510272537)) (node (lf 2040055) (lf 1071941381092343834) (lf 2040055) (lf 2040055))) (node (node (lf 12147990681) (lf 1080980471888609364) (lf 12147990681) (lf 12147990681)) (node (lf 12819341499) (lf 9150620980841263448104) (lf 12819341499) (lf 12819341499)) (node (lf 122610245099679) (lf 7305604282303086018568) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985967) (lf 1062958370959196230) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 87421577519247) (lf 9371810764144247308312) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 1008916280579457088) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 990876589812842522) (lf 62129454243941) (lf 62129454243941)) (lf 3227913)) (node (node (lf 15503532199) (lf 7895990175650529263644) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 9372081019704308629600) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 8707601871202370748430) (lf 140203773452463) (lf 140203773452463)) (lf 3211609))) (node (node (node (lf 1188972293469052932) (lf 878300894658461736) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 93091568025198314593337380) (lf 8855464062964560855070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846135515) (lf 1153057306910392380) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 999889284209819684) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671562903) (lf 1135033563021803622) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 9150422824656682041388) (lf 68723570860061) (lf 68723570860061)) (node (lf 794717) (lf 7305757404690416893960) (lf 794717) (lf 794717)) (lf 70927023841345)) (node (node (lf 4362313753) (lf 9150593950447406153752) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 891816089708183612) (lf 16040960235) (lf 16040960235)) (lf 3244321)) (node (node (lf 101166412513444) (lf 9297996768450533867548) (lf 101166412513444) (lf 101166412513444)) (node (lf 16040845519) (lf 806234502379896840) (lf 16040845519) (lf 16040845519)) (node (lf 7584194665) (lf 9445615749340171108366) (lf 7584194665) (lf 7584194665)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 9371909845535072895004) (lf 7315365933) (lf 7315365933)) (node (lf 14698569875) (lf 135802303643708) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 6936714446720102334490) (lf 2056403) (lf 2056403))) (node (node (lf 9961448981879698046982) (lf 878307492533633076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 1071986465699643500) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 8781641074365243818044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073901723) (lf 8264852997332330070040) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138589) (lf 900825490267832366) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731139018789) (lf 990866691792273416) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 8412426952121298173980) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511682) (lf 1117018065336205412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057873069) (lf 999920072951316572) (lf 132507057873069) (lf 132507057873069)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 12819226767) (lf 9372080982320913285148) (lf 12819226767) (lf 12819226767)) (node (lf 122609976631447) (lf 140754065391744) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114389) (lf 8781532969282489057306) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 8855401018067335692328) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 6936615357632695353352) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 8781641078763290329156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 9150359763266782461976) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 8264979113515059462196) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 882783601685987342) (lf 1892455) (lf 1892455)) (lf 141303419248833)) (node (node (lf 6641602578041397330052) (lf 6862963500321660567580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 9150593984532266614870) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574767) (lf 6936669404126758780942) (lf 69826572574767) (lf 69826572574767)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 109964250284060) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474180087848) (lf 8264925058224903012382) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8120868889) (lf 1153019920428040206) (lf 8120868889) (lf 8120868889)) (node (lf 2039929) (lf 8191201135623248773156) (lf 2039929) (lf 2039929))) (node (node (lf 14295670937) (lf 1117010368419266646) (lf 14295670937) (lf 14295670937)) (node (lf 138001394393243) (lf 9298275998224501112872) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 8707556831907562078216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 999920070535397468) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 1035937875659374616) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575997) (lf 1135017070146060352) (lf 8657575997) (lf 8657575997)) (node (lf 62129454243881) (lf 1071941383105658906) (lf 62129454243881) (lf 62129454243881)) (lf 3162383)) (node (node (lf 15503581351) (lf 8855220867485170778140) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 8117414147233648443406) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195229))) (node (node (node (lf 92919001325703) (lf 963877533915988008) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685090997) (lf 7895981175048344272936) (lf 12685090997) (lf 12685090997)) (node (lf 14967070875) (lf 1153029268759904324) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 1153011673151111204) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 7896071249239915102252) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490653) (lf 8707709954294892953608) (lf 141302345490653) (lf 141302345490653)) (lf 70927023743073)) (node (node (lf 1297071879068287000) (lf 8855464059666025971736) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1728707) (lf 9372081002112122585152) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 1062952875548573756) (lf 16040943843) (lf 16040943843)) (lf 3195173)) (node (node (lf 11745468579) (lf 8855301932278463594524) (lf 11745468579) (lf 11745468579)) (node (lf 1695945) (lf 999897532694511624) (lf 1695945) (lf 1695945)) (node (lf 141303419363565) (lf 8707754993589701623822) (lf 141303419363565) (lf 141303419363565)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 15772016803) (lf 1008916278163537948) (lf 15772016803) (lf 15772016803)) (node (lf 1843401) (lf 1071955126732570632) (lf 1843401) (lf 1843401)) (node (lf 111830139851395718072385586) (lf 8781641049076476379150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11342651529) (lf 1116999921246863400) (lf 11342651529) (lf 11342651529)) (node (lf 16443154597) (lf 9371720700947792756776) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 1112519963132674118) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8707746011679214305340) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 1135017068803883052) (lf 106115557187765) (lf 106115557187765)) (node (lf 7181492323) (lf 882780300735184904) (lf 7181492323) (lf 7181492323)) (lf 70926889590849)) (node (node (lf 1335331) (lf 9298239960631389061144) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 1035945575461994582) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 999906878811783236) (lf 1941613) (lf 1941613)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 9371954881531346681884) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785989) (lf 120958292688988) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 7231970438291049119770) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671480967) (lf 1135014320561684532) (lf 10671480967) (lf 10671480967)) (node (lf 2023575) (lf 963880282695057448) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 846753704886894600) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 9445732868219250393148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983952621714) (lf 900812294651707416) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996946589) (lf 1026930677881012270) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 8707863076682223829000) (lf 125909316706469) (lf 125909316706469)) (lf 141304358969569)) (node (node (lf 99517145063587) (lf 6862945485923151052828) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 1144046260170244208) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 122055186776158) (lf 132507057823917) (lf 132507057823917)) (lf 3326269))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 8264898036627138740254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108003719927611542) (lf 882803942785318926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 8191345245313766752282) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537345171) (lf 126457260564582) (lf 10537345171) (lf 10537345171)) (node (lf 16711688377) (lf 9298167911833444024360) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 639585920856735752) (lf 123710025195735) (lf 123710025195735)) (node (lf 9335178535360133824700) (lf 1153029265337155652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 7896044216647034552344) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 1062927586781134862) (lf 127008828350631) (lf 127008828350631)) (lf 9482770504547611443392)) (node (node (lf 8412526040113757855876) (lf 8855211860285916020764) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 8855473106447699329120) (lf 876635) (lf 876635)) (node (lf 140203907735787) (lf 8781343811501069385742) (lf 140203907735787) (lf 140203907735787)) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 1135014318951071772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 434227) (lf 963880282023968798) (lf 434227) (lf 434227)) (node (lf 1549304248956256280) (lf 891816092325429308) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315284664) (lf 8191237164420267802660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087519273106) (lf 1117015865977405536) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 1153042459476688988) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552427150) (lf 8265096191712208519192) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 8855446067257749012544) (lf 106115624304824) (lf 106115624304824)) (node (lf 66528037642281) (lf 990882087370981412) (lf 66528037642281) (lf 66528037642281)) (lf 3326223)) (node (node (lf 7046766629) (lf 8855247889082935050268) (lf 7046766629) (lf 7046766629)) (node (lf 1695943) (lf 76974941167624) (lf 1695943) (lf 1695943)) (node (lf 62129856946281) (lf 9445579720543152078862) (lf 62129856946281) (lf 62129856946281)) (lf 3162463)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 128654538801314) (lf 1117002669220626460) (lf 128654538801314) (lf 128654538801314)) (node (lf 5839167571) (lf 98415821291534) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8781650056275731136526) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793297612932) (lf 878304193461829676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 8412526037910170271784) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 1071977669606621276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 891816087292264508) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101165338640520) (lf 8264843990133075312664) (lf 101165338640520) (lf 101165338640520)) (node (lf 103916399665325) (lf 8855446056262632734764) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 8117459179931387346952) (lf 15772475619) (lf 15772475619)) (lf 70926621089889)) (node (node (lf 1368227) (lf 6198817663272125448220) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1035951073020133472) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314408036) (lf 1153029266142658628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8855473069064303984668) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 12013633640) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 8707709964190497603610) (lf 8121131061) (lf 8121131061))) (node (node (lf 927837191354310790) (lf 109964250579008) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639449) (lf 1080973873006903336) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 999876092217769992) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 8781713131959281877052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569883) (lf 8412471985918548705304) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 8265096203806836424750) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 1152996279988322312) (lf 134705543946405) (lf 134705543946405)) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 8412471988117571960860) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 8265105231896812109908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080994218402152620) (lf 129751768203368) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 4362461225) (lf 7084324430306089467934) (lf 4362461225) (lf 4362461225)) (node (lf 8120885333) (lf 1112510063769780238) (lf 8120885333) (lf 8120885333)) (node (lf 1040503) (lf 8707863086577828479002) (lf 1040503) (lf 1040503))) (node (node (lf 14295474323) (lf 139651400097918) (lf 14295474323) (lf 14295474323)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 6051225685288554807304) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747998) (lf 8781641079862801956934) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6375596047) (lf 8265006119719660945432) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 8855446063959214129210) (lf 17114325179) (lf 17114325179)) (node (lf 1108012517094375590) (lf 846761401736724506) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707)) (node (node (lf 11342766243) (lf 6862972507520915324956) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 9372026976508780085344) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 8117306060842591354894) (lf 140203907735727) (lf 140203907735727)) (lf 3342667))) (node (node (node (lf 1188972292462395396) (lf 1080971123556745246) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466531) (lf 1117002669354844190) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 1062952878165819452) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 891802893152731172) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8707601867903835865096) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841401) (lf 1071986461069115496) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4362330137) (lf 9150548914451132366872) (lf 4362330137) (lf 4362330137)) (node (lf 140750441922744) (lf 8855464081656258527296) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860028456) (lf 1071946880663797796) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326235)) (node (node (lf 92919941079177) (lf 8412553052910864777244) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 806222407751811080) (lf 14966972615) (lf 14966972615)) (node (lf 7584211049) (lf 882783599270068238) (lf 7584211049) (lf 7584211049)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 8855392004271011168284) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 135800021942298) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1152999578523205646) (lf 2023635) (lf 2023635))) (node (node (lf 11611119757) (lf 109964250431534) (lf 11611119757) (lf 11611119757)) (node (lf 1564851) (lf 900825489865179176) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 135805524607080) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 8191345264005464424508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85232590957989897410068490) (lf 7084261376612771282968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100906021037) (lf 9298239971626505338924) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (lf 116061638510497148122693696)) (node (node (lf 29140078370853) (lf 900806797361922076) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 1144037464077221984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788193594314358828) (lf 1062958373106712646) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359031))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 7449468943) (lf 9372026939125384740892) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 130853897338990) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 8117450182627737239578) (lf 7852564565) (lf 7852564565))) (node (node (lf 9530605704) (lf 1080971125838446656) (lf 9530605704) (lf 9530605704)) (node (lf 8120639529) (lf 8265096200508301541416) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1152998479548645384) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 9445624786226239815748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345243) (lf 6862963498122637312024) (lf 14832345243) (lf 14832345243)) (node (lf 4362592287) (lf 8855464071760653877294) (lf 4362592287) (lf 4362592287)) (node (lf 1099004218327990436) (lf 693632417336082446) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304224555201)) (node (node (lf 125905424130181) (lf 9297915703657241051164) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512069) (lf 9150593983432754987092) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1153051256375214188) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 878294296783290396) (lf 10134560903) (lf 10134560903)) (node (lf 7583670313) (lf 8412490003615593103390) (lf 7583670313) (lf 7583670313)) (node (lf 8120885273) (lf 1062947927880466446) (lf 8120885273) (lf 8120885273)) (node (lf 2089207) (lf 8781713113267584204826) (lf 2089207) (lf 2089207))) (node (node (lf 14295474329) (lf 1117009268907638868) (lf 14295474329) (lf 14295474329)) (node (lf 105016045559963) (lf 9150666016837537234984) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 8117261021547782684680) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985951) (lf 1153030364848783430) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218076303) (lf 954873082366558232) (lf 122606218076303) (lf 122606218076303)) (node (lf 9371810785588751483038) (lf 1035937878343729216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500755045) (lf 999883789067599898) (lf 66527500755045) (lf 66527500755045)) (lf 3260681)) (node (node (lf 11745419427) (lf 8264925057125391384604) (lf 11745419427) (lf 11745419427)) (node (lf 128657491869890) (lf 8855473108646722584676) (lf 128657491869890) (lf 128657491869890)) (node (lf 140203773255855) (lf 8781388847497343172622) (lf 140203773255855) (lf 140203773255855)) (lf 3227993))) (node (node (node (lf 10268778631) (lf 878304193193394216) (lf 10268778631) (lf 10268778631)) (node (lf 11363716799950966136882) (lf 7084324435803647606824) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853147) (lf 891820490371940420) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8707863092075386617892) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893319) (lf 1117024662070427760) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 9297996777246626889772) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838173) (lf 8117414143935113560072) (lf 8657838173) (lf 8657838173)) (lf 70927023808625)) (node (node (lf 6509797401) (lf 9298167903037351002136) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 9372026958916594040896) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 990895281510514748) (lf 15906726115) (lf 15906726115)) (lf 3277089)) (node (node (lf 92919873962120) (lf 900825489059872796) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972559) (lf 846775145363636232) (lf 14966972559) (lf 14966972559)) (node (lf 8657969261) (lf 8117459183229922230286) (lf 8657969261) (lf 8657969261)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 8412724189696705167388) (lf 12684992677) (lf 12684992677)) (node (lf 8043744303020015894674) (lf 107764153155652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 7231862351899992031258) (lf 2056371) (lf 2056371))) (node (node (lf 9961593097067773902854) (lf 109964250480692) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564823) (lf 8412580081105698816040) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 1112519965682810988) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768237) (lf 9445723861019995635772) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 837756402579759250) (lf 8855148807692109463576) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472885) (lf 7822284274044454305838) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8707854069482969071624) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002353)) (node (node (lf 88255274414894044227608610) (lf 8855148809891132719132) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027664488512300269574) (lf 1080990367828803686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639781) (lf 120955675148380) (lf 139104127639781) (lf 139104127639781)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 6346436652957855711262) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 806234502782550030) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 9445615755937240875034) (lf 16712114357) (lf 16712114357))) (node (node (lf 1728659) (lf 116561655914580) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 7231763262812585050120) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 999906876395864132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684861581) (lf 8264925054926368129048) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 57731273482311) (lf 891790800940744718) (lf 57731273482311) (lf 57731273482311)) (lf 9482770506747171700960)) (node (node (lf 8412526040113757855906) (lf 7084324429206577840156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514207752328) (lf 8855473100950141190230) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291503) (lf 7231817309306648477710) (lf 69826438291503) (lf 69826438291503)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 954870333855924252) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862459154472) (lf 8855220868584682405918) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8120967193) (lf 882803944261713956) (lf 8120967193) (lf 8120967193)) (node (lf 8658034793) (lf 846766896878944292) (lf 8658034793) (lf 8658034793))) (node (node (lf 14295474309) (lf 1135024766928781398) (lf 14295474309) (lf 14295474309)) (node (lf 12819325083) (lf 9372062974519473537064) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 8781343808202534502408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 8707863122861712195676) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 855771350710796430) (lf 1080973871933161496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575997) (lf 1144024269400817728) (lf 8657575997) (lf 8657575997)) (node (lf 66527500754985) (lf 1153006176398475290) (lf 66527500754985) (lf 66527500754985)) (lf 3211535)) (node (node (lf 15503515783) (lf 9150368772665060474908) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 9298276037806919712880) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 8191201123528620867598) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244381))) (node (node (node (lf 110511187370119) (lf 1008913530189774888) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416622757) (lf 8264916056523206393896) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 108863664488518) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 9445795905419894161444) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 1144050657881211000) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810925) (lf 8265006130714777223212) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821471) (lf 8781496930589865377800) (lf 17248821471) (lf 17248821471)) (lf 70927023743041)) (node (node (lf 1297089471254331416) (lf 9150611964845915668504) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1859779) (lf 1008922878186094676) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 1071960074803331132) (lf 16846282987) (lf 16846282987)) (lf 3227941)) (node (node (lf 12550791341) (lf 9150449837458353291292) (lf 12550791341) (lf 12550791341)) (node (lf 16175079631) (lf 1112511162878771208) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 8781541969884674048014) (lf 16175194349) (lf 16175194349)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 15772115119) (lf 1026930676673052700) (lf 15772115119) (lf 15772115119)) (node (lf 1974473) (lf 1112519958971924488) (lf 1974473) (lf 1974473)) (node (lf 2023669) (lf 9445723835731228196878) (lf 2023669) (lf 2023669))) (node (node (lf 13490135177) (lf 1135014319756378152) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 900815594260381736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 1153030368271532102) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 8781532987974186729532) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 204809) (lf 6862891440528599253016) (lf 204809) (lf 204809)) (node (lf 106115557187757) (lf 8265096202707324796972) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 8707745983091911983112) (lf 15504023779) (lf 15504023779)) (lf 70926889525345)) (node (node (lf 11208532131) (lf 9298275989428408090648) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 1080981571735781462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 107761535615044) (lf 68727060930661) (lf 68727060930661)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 9150611967044938924060) (lf 15906218125) (lf 15906218125)) (node (lf 14832804051) (lf 135804451127388) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 8117414153830718210074) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 878307492936286266) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361316282518) (lf 1008916278968844328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 882782501905924104) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 1062952873401057340) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 7822176175558769311768) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 1035937877135769646) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079493) (lf 8781650052977196253192) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969537)) (node (node (lf 125905424130211) (lf 7084306414808068325404) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007083520135) (lf 1135043458961997944) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091565) (lf 1062971567246245982) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))) (node (node (node (lf 1105927) (lf 109964250251288) (lf 1105927) (lf 1105927)) (node (lf 3154485289) (lf 8412471989217083588638) (lf 3154485289) (lf 3154485289)) (node (lf 1108007568553853078) (lf 1112496869630050318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 990876587396923418) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957907) (lf 131954818703472) (lf 12147957907) (lf 12147957907)) (node (lf 12416524441) (lf 9371954888128416448552) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 8707502788712033533960) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872510601273245884) (lf 8781713136357328388164) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 8264979098121896673304) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 900825491073138746) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 1071934786035892238) (lf 131407143297191) (lf 131407143297191)) (lf 9482761497348356702400)) (node (node (lf 3154452519) (lf 9150359765465805717532) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 9150621011627589025888) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735783) (lf 6936714440123032567822) (lf 140203907735783) (lf 140203907735783)) (lf 3244363))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1008916278297755678) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 999902483382517820) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 882795693897973796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087250788484) (lf 1135030264486920288) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35738222026781) (lf 7084360466799689891884) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 8117306057544056471560) (lf 6510338141) (lf 6510338141)) (node (lf 9445881518900173848766) (lf 8781713149551467921500) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2080612377) (lf 8855392002071987912728) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231151800) (lf 9150593972437638709312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 999889286625738788) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162395)) (node (node (lf 57727112224777) (lf 7084387479601361141788) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 98415687041032) (lf 1827023) (lf 1827023)) (node (lf 70926084202605) (lf 7305793436785970806798) (lf 70926084202605) (lf 70926084202605)) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 128655344124076) (lf 1135017067730141212) (lf 128655344124076) (lf 128655344124076)) (node (lf 102157552558725185994768402) (lf 78074721787918) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 9445732842930482954254) (lf 2007219) (lf 2007219))) (node (node (lf 122891) (lf 878307491996762156) (lf 122891) (lf 122891)) (node (lf 1515687) (lf 8855247895680004816936) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 1112519964609069148) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 8707755018878469062716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 8855139800492854706200) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 9150593961442522431532) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (lf 70926621089857)) (node (node (lf 15235080355) (lf 6420178592157042720796) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696404162) (lf 1080987069293920352) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13429734148749317144620) (lf 990900779068653638) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 9150620974244193681436) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482325) (lf 16577036392) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 8781496940485470027802) (lf 8389566565) (lf 8389566565))) (node (node (lf 1171597) (lf 954870336271843392) (lf 1171597) (lf 1171597)) (node (lf 8120639541) (lf 1117002670025932840) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 76974941601800) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 9445795918614033694780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6241624093) (lf 8486258962213521129496) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808193998979228) (lf 8855446057362144362542) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 8781713103371979554824) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 8486258964412544385052) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 9150548947436481200212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399415980) (lf 130851279847528) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227973))) (node (node (node (lf 4764917767) (lf 1080971123154092056) (lf 4764917767) (lf 4764917767)) (node (lf 7583686697) (lf 900814494077648926) (lf 7583686697) (lf 7583686697)) (node (lf 5839167513) (lf 999897533097164814) (lf 5839167513) (lf 5839167513)) (node (lf 974951) (lf 8781650062872800903194) (lf 974951) (lf 974951))) (node (node (lf 14295670931) (lf 963886881576763476) (lf 14295670931) (lf 14295670931)) (node (lf 11585104751533025091634) (lf 9371972902526925963304) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 6936669400828223897608) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 9445723866517553774662) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915351) (lf 8855301930079440338968) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 9298167921729048674362) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720617126) (lf 882790198755754010) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178761)) (node (node (lf 11745435815) (lf 7084333436405832597532) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 9298276029010826690656) (lf 1794243) (lf 1794243)) (node (lf 140203773485287) (lf 8191093037137563779086) (lf 140203773485287) (lf 140203773485287)) (lf 3162451))) (node (node (node (lf 9740061028098481635332) (lf 1116999920575774750) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466515) (lf 1144024267119116318) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 1112518862949941308) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 990882084955062308) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838725143) (lf 1080990367493259366) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 7822257251347178405932) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 9445471630853560107016) (lf 794719) (lf 794719)) (node (lf 70927023841393) (lf 1153051255569743976) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6509813785) (lf 8486511163792654336024) (lf 6509813785) (lf 6509813785)) (node (lf 140750441906360) (lf 8855473088855513284672) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925227) (lf 1153011673956614180) (lf 1925227) (lf 1925227)) (lf 3178785)) (node (node (lf 101716168319113) (lf 8855274910680699322396) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 1112467182413004808) (lf 16040714439) (lf 16040714439)) (node (lf 8657969263) (lf 8707745986390446866446) (lf 8657969263) (lf 8657969263)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 9298113862040845713436) (lf 4094009381) (lf 4094009381)) (node (lf 14698602707) (lf 98417297686564) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8781713106670514438158) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 1080971124630487086) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466535) (lf 7822284270745919422504) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 130853897093224) (lf 123709890978005) (lf 123709890978005)) (node (lf 68726792364093) (lf 990895279094595644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120407194837147) (lf 900806797093486616) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021021) (lf 7084360467899201519662) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971973) (lf 9445624753240890982408) (lf 59930430971973) (lf 59930430971973)) (lf 116061638510494949099438144)) (node (node (lf 55528357437477) (lf 7895918118056491204636) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 1035953272043389028) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873125) (lf 1071965572361470022) (lf 132507057873125) (lf 132507057873125)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 9298275991627431346204) (lf 11745419407) (lf 11745419407)) (node (lf 6376054855) (lf 135805659086958) (lf 6376054855) (lf 6376054855)) (node (lf 16980582645) (lf 8191237158922709663770) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 1116999922857476160) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 9150539916047970631720) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 5682236760618164142088) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 990899677141106756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 7822194189957278826520) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 9298276001523035996206) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 738668413609869326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141303956250817)) (node (node (lf 125906229502117) (lf 9371702679952213475356) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 9298185950421209350228) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 1153052355886841966) (lf 69826572574823) (lf 69826572574823)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 878296495806578716) (lf 11208302727) (lf 11208302727)) (node (lf 7583834157) (lf 8855211861385427648542) (lf 7583834157) (lf 7583834157)) (node (lf 8120967253) (lf 1071955127135223822) (lf 8120967253) (lf 8120967253)) (node (lf 2023655) (lf 7231970443788607258660) (lf 2023655) (lf 2023655))) (node (node (lf 12147957893) (lf 1008923977362178134) (lf 12147957893) (lf 12147957893)) (node (lf 12685107355) (lf 9298239969427482083368) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579551) (lf 8191047997842755108872) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 9445795924111591833670) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 963880281621315608) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 1080973874617516096) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 84671791431706) (lf 57731273498665) (lf 57731273498665)) (lf 3293449)) (node (node (lf 15503515811) (lf 8412499009715336232988) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 7231970431693979353102) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277145))) (node (node (node (lf 11342520455) (lf 878307491728326696) (lf 11342520455) (lf 11342520455)) (node (lf 11363716797751741530148) (lf 900814494748737576) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070931) (lf 107764152860740) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 1062939679261524004) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 1135039060579942512) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 900825490133614636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1056865) (lf 8191201120230085984264) (lf 1056865) (lf 1056865)) (lf 70927023808609)) (node (node (lf 6510092317) (lf 9371954879332323426328) (lf 6510092317) (lf 6510092317)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 999902480765272124) (lf 16846266603) (lf 16846266603)) (lf 3326241)) (node (node (lf 101166412513416) (lf 7896071240443822080028) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714383) (lf 891811141637423112) (lf 16040714383) (lf 16040714383)) (node (lf 8657969257) (lf 8191246159524894654478) (lf 8657969257) (lf 8657969257)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 8855446047466539712540) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 135802840514628) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8117306067439661121562) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105863866925062) (lf 1008913530995081268) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023615) (lf 8855301938875533361192) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 639588122027474952) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768221) (lf 999902478349353020) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 981871590655615122) (lf 9150296712871999160344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557073053) (lf 8265006131814288850990) (lf 106115557073053) (lf 106115557073053)) (node (lf 107598678076773038304280612) (lf 8781641045777941495816) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002337)) (node (node (lf 88255274378863047984037892) (lf 9371657643955939688476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 1117019164847833190) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307900350637) (lf 1062970467734618204) (lf 130307900350637) (lf 130307900350637)) (lf 3195197))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 6420223629252828135454) (lf 16040452239) (lf 16040452239)) (node (lf 122609976533143) (lf 1112479277443743758) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 8117459189826991996954) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111059) (lf 117661167542358) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 8412724196293774934056) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 7305550239107557474312) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 8707863109667572662340) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832345229) (lf 9150368770466037219352) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 8265006135112823734324) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 990869992743075854) (lf 61029942616135) (lf 61029942616135)) (lf 9482770506747171700928)) (node (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 8855464099248444571744) (lf 745551) (lf 745551)) (node (lf 110620845065368920025317422) (lf 8117261024846317568014) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 1008913529384468508) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667130412) (lf 900825489194090526) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1549304248956272724) (lf 98417297391652) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 113643749955258445950943288) (lf 8707709969688055742500) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295670941) (lf 1026943873429831776) (lf 14295670941) (lf 14295670941)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 9445426594857286320136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824383) (lf 8781650099156684619868) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999886538786652302) (lf 1117002668952191000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1056833) (lf 8265096213702441074752) (lf 1056833) (lf 1056833)) (node (lf 66528037642341) (lf 846766899294863396) (lf 66528037642341) (lf 66528037642341)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 9372063014101892137072) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 846754802251038734) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3277149))) (node (node (node (lf 13490004101) (lf 1026927928699289640) (lf 13490004101) (lf 13490004101)) (node (lf 12685058213) (lf 8412490009113151242280) (lf 12685058213) (lf 12685058213)) (node (lf 16846119067) (lf 135802974437446) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 8117450201319434911804) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429708439) (lf 1144052856904466556) (lf 14429708439) (lf 14429708439)) (node (lf 95507501207548606221221916) (lf 9150449846254446313516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17248821469) (lf 9445579717244617195528) (lf 17248821469) (lf 17248821469)) (lf 70927023611969)) (node (node (lf 1297089473536049180) (lf 8855473066865280729112) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1613893) (lf 1080980472224153684) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 1153024868096147516) (lf 1958123) (lf 1958123)) (lf 3309861)) (node (node (lf 12550774947) (lf 9298023790048298139676) (lf 12550774947) (lf 12550774947)) (node (lf 1843407) (lf 98415418343432) (lf 1843407) (lf 1843407)) (node (lf 17248952559) (lf 8191345238716696985614) (lf 17248952559) (lf 17248952559)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p30892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7a842c40916e5420e094812f1aa5420611f8f02a0ff13d4248507d84d60b7a83dc23f0afe083283cc29106c9111632c8444a0ef1894814837d07a941d67f7817aa0e707ac131507186b2097a837c10700d541b62c18624a0d7087c834c1890421419e2bf820e8f171e9c3c5506588221892831c60d0d7d41862bf86ac9037206c3024fcd9f9a27fa82fc03b026202ec074505d815a007c092505b804206fa812c23f0afe409282cc73b13893fb622a89f69007200c4168feca0af109c82ad02f0c49414e4088754a0a30ddc1cb504f89e6123a826c409080a2d5a825c40716a541260f59047820e01c27fec14b09de041c0be4fd182aa3f423a9c7431ffa1772039c81f0ea601c6039800100e1411677f82c320870a741b2504184c640fe3a9881f0f0d40f62158425205140ee216903786ee40da81cc0f31dfd40de02183969f3319647cc503589b2196407f8444a06706240e050318f5a1dc2817c37d0b020f52816c5830b0218923b3c76710561dba7f3c23f1fcd1dde3d38776a05740a41ea4f978cb23e5a814c57d0af61892813c35902fd409610980210159408e0e0827d054d408609f8ff0a03f11e42be83d4a03b11ec090501b8322084a80cc2cd041d405e2ff90158dae1772809c6370d893fc601e8ff0a0230df4312500f8afe4022806c46f1fc5402e01280e0a013087c7b550078312082a802c4ef020e060a801c189037540063c2879f905a1e7a7ffc2c306c93ff6119835704bd3fee00c81229ff3078c6b14ff786ee0eec7d94fe1807a06247f047a190221e827fac21b1b293fce138810501c13fc610f80969fdf20443ba4fed8f0a097a7f5c57f1f7b084c7de820e9fd320b43ed4fe78afe17727f2c57f042600a41ea4fe38afe0f527f0c21f03753f7623786d71fb93f7e2378fdd89f6137a7edc23f0afe3daa7ecc6410d7d3f5e09784909fab02ec3634fd38afe084a7e8c0bb1f9f11ec08f4fcd812a2c027e5c6590caa138a7e4c6590caa13627e3c15b06a202b27e2c18900553f0e14b86210a953f060f7808c9f7f1ff41c2476b90221daa7dec18904611ab60c482128d431a8435686249f7706240df4fb98b223ede40487e09f6b09bc136802a8f131fb43c44fb3808610b41c84fb183921502404c7ed10111386163810c89bb13841e584dc9f5f0f341e984da8b8b172c2e283d49f5b03ec2214f758caa0d347ba46e58caa1b927d5c66f0c9a1bbc2dd86ce8eb71d6c415874e8f9b1f341e34fa980da3e9e40f87529ea7194c7a9466b8ca619aa7d2c75d1f4720b440146678596199a7d0c3470e520db241bc291051a057241ac8371069199632982c90cc93e7e236815102213e7614e836c8f5b20b43d64f9b8f6e20027ccc0ff1f2f10442224f95854205727c9c7bb103e1d7a3cdc8370f353e460e9854c9f1f058c13a4f8d8ca619927c5c6530ccd3e2631f85a30d793e1e1a2836c9f0b0d442ed4793868e0d9a3a5c74b0f2509d613282749eef195433a86e0904f195c7bb4825904e20927c1c63f0d81058e3c7882282bf057c14e81629f0320b43b84f7f8c321af27bec34706d93dee283852e9ef3194c31c8f77051e199240cc6530c7a0afc332474d8e9a20643024f778a0e15323c7c8330f1d3dd634086e48f2b1d343ca82888fe720dc3f94815902e20527b9c6750c493dc613586550d021892143c269050d0b3e13382ce9edf19d43714f6d8af23dae0c4820c926f24ec22b89368d8f11d408f46c38d8e18243614f698cb203dc20884429ecf194c31c896a9ec718642984abd8ca63d8a550c6410d892a663298abc8a73195c0eb850f0a9514ce5508a99089a2a5a1b7c5330c1614e21b5c36f051a0daa7b2caa315361bdc5504f63859218ec3344f6196d62f343878bd09ebf2dc45ee86f317bd3d7605d811e9eb719142974f59858e07da3fec7b30ace1d263a487fc9eaf3cf479f8f55900a1ebe40f87ae9ea70b1433547d38f5a20b43e94f51807e0e4a1d7c379075d3d3e32982c90cd53d3632c85c507aa105c268867f08860a743724f4b8c12186c2194f4981ee04324b6c6d709fa17741e984d883f3074c2a741f583ea0a3c0fc496b859219a24b4c96b12d225b422589729e8f0b2c3354abd859619a255bcf47157a2b0c2258ab69e8f3d1c55c844d15693d1e2288457156525ae4b1896b089a25924b1c45108ae258a7a2c1db0a0e152a7a1c6390cc53d062f98f3c9e7f0dc428b803107093cf628b858e9e770ae41b44f3990221f7a79bc3710a3a00cc1c24f358c7e1892799c57907a93cc62b983d49e5f06443124f2d844e16b20d0c03306e20e140d0877f8f661fb43bf4f2b88ee1892794c5fd0ae616b2793c04d1e4b08d404f4f2388f60f52104c20907a93c8601981e31e3f012c03646678c6e199a04fc08f013d3c7601981e50a36067a78dc2c306d93c66419881a8f6f20ac3db4f178bd2163a78ac2890f1a20dc3ca4f138052006c1c94f11809a027a784c3530cea3c22787c82b0eb53c3641587669e171da4416875c8efb207c3be469b890a18c434d4f098caa133c38f86e49e0f0314068802a9e0b0d3434082de9e070fdc0564f01834e06d40154eff8586043277ec6550ba63bee0ed855095a73bec5ed856115a53bee2a9855715a93be62a98ba09def074c2a54ef58aa6140c28f4ef381ee110a2a0c5030a81) (ReplayFast.packedGroup 6 0x3cca8d5c42722a144be0c4912ea11708dc84551a982b2056c15351a7883211128d2c24d14f9468e09a91a18176048a86ac28900960f6486a519f88de12aa8cec43b0839466e05e8439083946660d6802aa32f0a340b05195829611b4088519380b6017415350bd87b642f28c8d15107a91d9e235814902221d9c0be518f9f4e41ba8c6c46b0292438c088518b80420702791d0291e4544c61bc9130a313051c04e5187829a13bc8bf918582fa460e7f78760a3031d3c787917f87c2053404e517d8d6a10bc258517b8ae63c8a8bcd1330c4945de0f38f1ea2eb0af40865017820e405a8b9c57f1e4545c61068211039e45be1a48244a2db13a4246516b8076025a8b4c22d007a025a8b3c227012d45963ad806ca2c706442895161886e454a8afc43722bb14fc5c2515b87c205440505159817603840d2802aa2af038432480e2a2ab19ec16f515387b614fc1cd51518aee453e2ba8624a29b0384071914b8c920a1a8a4c1910a69451e1cf82330a76176a8a2c7bb0fb9450e3c4825ca283428c312857707a944fe14e8f6ea27b08fc109513b8f8a1f9a89cc37707a9441e1ed9106a26f010c1c95135a1a21d6c0345133817a1072898c573216d03ae295909281cb03ac00c80e4a25f08840df512d88e611d483e512b8a42149c1c490a3096244a62ce83d4a24f11f43125125847e3db2891c5790b594486295903aa1ef088487b511f8d5e16aa88ec6e90e85446e024806ca23301142959050a22f0d3434086e8a22b141c2a551138e361b02888c05b054d443e2088442a1a30f8c868510da1720e0a87bc04521ed436e23490daa20f146c883510b8a360e12884c5150709441e1c2853f0f561edc1cf510581aa0e42881c2331ed944061a4907ca1ff130487ec7eb0f7943ee08c847d08fe3cbc10850f98a4e16c43209050a1ef14ac0c4905101be070a87ac5b10c821b02879c7b70e9d43c601d80e8a1df163c40287af070943b636b84d8a1d71a1416f50e9854e439e07c80fd00554396787809ca1c71dac3b0809ca1c31a3c2fa8594a1bf14642b34f2387e63c8a86ec6450a61436e273848ea1b3016401550d7805e078c03650d5886e1d3c3db839ca1a71f6424750d180923c92867c3d30bad43362118382a197061c01550c988d6044a41fc4290c491e763ce883ea18f1644862c3c50921430e292852d0c490e8629d83a0a183204c2df50bf9e1a11ac08880130f8542f629f839ea1770e7c2df908990261efa82bc049013940961f783aca02f0124035500b87e2017c0564fe7809a3f7621b839c9f7f08d47884fb182a2207c7cfc00d01393d368058fd29df301341ce496d80b20de485a496387ee4092421c26b20ad21061b88fbe906703cc08645cb8b963d32418c3f312d920b61fb908890570fcc80b481f81223e7a40ec64f1f61206e22e89628a83193c2a0438386e20e0a1c3c371070d0e061b88380870b0dc41c242d184ce0b4232fc64b0cbd1b4632686d08d9b193436646cf8c9a1b3a1d0c37307410456048811482270244089439b86e60e6a1cfc373073d205e2aa8ef88223024408840a1811e0282139c26504e509de13282768137023c04d40a3811e028a04ec08f01390e761b9839c8f530fdc7f347a787e63f723cec7a90f391e963d387a48f031e9c3c0476d8f4e1db23b2c7a70ec91f1641687c48ef720b43bd47f1902e1fc2408c8331035203641988308fdb1fb442147a38fda1e8a3fdc81110811f5e40887d68fcb207c3fd47d5903e1f523ddc81f0f75103e415840e8f8720ac3e147cf905620323e4c82b0fc9181640e8604881f1f3c20743c78f920f1a3e3c7c7078d1f163e283c68f971f2c1e347c38f860f1a788c3dd011e3c427e1c0390725199e32986669f571cdc7a9433d867a3eaa7c8c6571f213eb620c8fac9edf19547b74f478ca63d1a7a1c6531e8525ae329896a9e8b195c7a241f98cae07e21d9c37907650eae1bc83aa8dc3195437046e98caa1ba2371c6550dc510761bd841c8cd3194c33446638ca6198a373c6550dcd153632b854c9df7195c77d45518cae15422a4c6570a913bde32b8ef68a97195c2a5454f8cae153a1d8c37907610eb61bc83ac8a270df4289438f86ee0e3a1cac37707290e4e1bb83929de7196477944418cb21102224c6590891110e32c8442888f1964223439786ee0e5a30bc6171f853db61108f6c9ea30ddc7a847eb90221faa0ffc02503fe048a85cc7ad0ea10e5e022842b0a5a0e5a85bc3ef07a9428e23990a2a16b00dc7e250b38a1600aa409c7ed102542c633d8210a15f015402b82a6a15b14542ca50ab870a3d542c74fb386ee3eca3acc7a70eb142a631f86be9e331a5c2484797820e13cc0c14289809641ba0e2c2890c0a3c643cb41bd838a006c0de50a78c7e1b12852c4130901428e23886248fb71f6c416877102fd1e6614487a90f31404e3a190130e891da64168768a0a701c43bad0530ee942861608364a037160480d509f892242760c18f819f021f6a1c8c3770721426e20388aca13335340958d74a12f07ac0385095836207d2849c377008a0e4a782c26b1e091f7e3ef88110f61424623784ac9fcb08cc7f2508f8cfe1b92846c6970b212b6e56d8ac50dee2b7a845c23b054d422636c82430bb9415e25784ad0cf6190482b5079868a41e40b25087812a2bda16fc26b0696)) (q (ReplayFast.packedGroup 6 0x1dbc3b48f0f0142026c1df9323801a0442990c12f204d4c7e13f81baa63b08747b5531b82663f4298cc1ed030e06ea98bc0b90212039a98ac22b0af24c12989c5290a46189213bc2af04ed4c461f283bca61f0c84361530d85ae083a985c3dd1df14c261109068a28f013478787b7228e027a8efc35904c543fe7f3804d23be1f021cec04b086e43fc1ce530788d604ac0884f19825e13ac2348f18a4ff0ed41c751dd88d21f2478784eb22fe053402391dc9df31edc787804d1df2027421a927ea60b062416b8210873f012c1cf5303a3821892980c3830fbe123297fc41125fb03fc22152fb820e249297cc3b507214bde27e860108154bd63ee87af0701487e23784fb243d1b3633786cca52f4a5c0b2523b827248ea979c15502494bc607984daa5df11bc1f684d8a5db00fc82852eb87b60e72587c0250036039a583cb0f08b62c1a974c18903854b9e8198230a5cb00c480b52e1868e4b8285bc379216d071628181c4a5c7017c1f883aca5c30b0c1b452df81ee111296ec29d051a043296dc3ff07594b660598d7aa5af0dac4fa52d58082039c969c02503814b4621a92cf87ba3be2966c23504b94b2e0a89056a5931aec35c852ea58f050407252c589464b0e32086bca583133c1a986e6a57f4afc6e48dd10a2e374a95fd2bf0a36147470852bf9bde14646f652bd8286025a95dc29b06d94ae606c80c900554a2e221881a9603061c1e7803700ae00aa57ad0c315db01148284aeba5162abc2ac8aaa95cf0124872806c95cb2b945808aeb05c62bd2572cae515da0bbc5734ae585d20be457252b783d62ada95acf050bb94ace5a98b5908a22d42958cf050bc103d607a80f100554abe018806aa55b30f40248bf2a1e309a413790f0847308e411e82a6a5571acc25952a983ca2b2a953c52f044214d285ac3cf21694a9628e85191b0d3ec67868f0f07c23ec2951c5fb24a14a8607d802aa53f09b40c890a2a53b150c1d9529ba51e35ec10b8d6aa53335a428e8daca52f0d3c1a58fd2a52b18ec334495792ae4a544ac845112bd4a5622a84531721255e5c1895708ba2e223a5c74b0c094a4e1458668a52301341ee80a2a51f086410d8d5ea51b0f4c2fd85aaa3af18b48eb4a2d8aba28b2945c5650ab62e7a944c3d307964a1e32b86550bad3c2e1e980970036084262ec061075d2eee02080e0976b0f3c14c80651f692ebe28b851918b92eb612f92151e2125a67878f10903f456c785881e903725a440d8bad08a6113c5da4bad975e11645dd481b88b6206c22a8baca40b010407280e304d24812942d0af01194a0e94192851732158c5d052858ac215945cd5283955a2abc2af8aa8a5030fa42ff840aa4ff051c26d4f9f9f3e04428dfc235237d49f61e9811b042549ee36584c2a4f3089c93bc579042149d63ef84928f4b1e943f1527387061f7c247427b821609ec0705271804a0842937c04b073949b605d82d7024549ae40c81baa4d31b9c370828d0c123e32933c1db0a9549960e781f2a4c700ac7da81d5054d498633b867907a9497e165810ca4bb3d9c55e8394a4b70d0483e52598cde1b3a92bc6430cf641f414683491eda0a1a92ac5c50dc5494e9298aaf155615545545253a4a6158c2ae8b96a4a72e7c2ab8b9aa4a315cc2d7524f8cea1b92926c46f07e60f523e3c3730f8d492e29f92498ace1d243df524786a61ba2922c7c310021642921c3cd1f5e13641a986e2a48315cc2d551cfa39e3d7291fc46f243948f61e985aca47711d425652398d5e1d1a91bc3d3095948d627d90eca46700ec09f8096a46310c441f522f88f648b60988f5ca1db0fcc87650e5a1ca1d3a915c46b091d48a679c848ca29f16cc2d68677229d489e2bb8575085648962128624a447052404e52218f02202a3e3d0bd0ae21f1a90fc6af095548761fa84daa4373e8c2c7521988d61f1290bc25d01424856787878287630de4285850700560ec41d783ed1f593f060858fc0a0570de481550ab86e2145c2f990aaa42711ec0b2521180624332907c75d0f5a0e0a906c5730bb9482e3b287cca4130944560520787220eb42128442836f191c0db513d8afe44f2902c0b9054d480e3be819ea403067c8ffc00f00d93c860188f20a3fb17cc7ab51d9884647628fcc21923f147ee01790d4a3ab00cc8ea51f98ae21f2c8db477f8efe067a8fbc03123eb108c8f9d04f0fbe0e0a8f3c75900d93c868f38f20a3e3141c31251c188f247028f7c47908ee47123e5c8090f9547b6019851d070d47ae02683dd01391f1e3dd87c6a3d3413c3ec87dd1e1a1ebc08880050705479e3a8851d0f5a0e128f2c4ef029a478e1f0804d086e478626087ef23bf1d948bf41b7836e0a1a8c3c107230d47762608435075940ae1f7902aa3b708d405051d9a3b20e0a792c3e31e4947663ef90daa3af0abc32f51d5a2161dfc78e51d3895e12b432086770c494746340834d0dc5463e8c7875ea39f0d2c09151cd84323c5a8e5c7d70f7947263ba817ca38f11fc23e91c58a42149c31243c79e720f1a8e1c7650fc547062c183d4a37f05241f180a10b7e204c3b151bd87ba46ee0a49056a30f01248c351b988d6413e211904ea36f147478b51b5886e13028d9c0ff088d3c5e2b88f16a3630e443228509084a41b23e9c3830fa61182869c46b232a13ac78690d2a35f18fc29851ad88de) (ReplayFast.packedGroup 6 0x13029cbc379272d4cde16b9271023910f607b843d266d4e9e323852e9f0b3e142eb53a5806a0de405d933300553bde2838ef6a74702ec9a0531f80824c7a957c6010b5d46de01f80969fab04d47ea518f876e3f0a8c0c3bb1f85442602592aea19b08648db4d7f8af20b4c107423d847a35fa421c3e709f2210a7c9c4ef086e0f642604f27809a0f747c98f26a0d70b2c7c64cff8a7e210211ec23d016633fa808c3e5075940261f683d49d63108c86d4eaf818e00aa755c49907a908f611e8d7e9d3b01248bf4e8988d21242730c3d51bcb0dec808423d847a3a2401880af1bca01247308eb1231e4342730d0091d3a02bc6f28049027e08f47448eab22123fc47304eab847a3a2401885fd1d5638c4757500f8ae608b42fe85aca01308f47448031219a1ed43ac906f00924e9a7d4c7b50eb20a22749c049230241ba718c1eb23ce3cfa639d233027e00ec05d847520be038c2588643057a087c143479d845a16c211ecd7f047a4e9a1a6c63b0cc508f675581eb201e01243ce83e91d5607ac9d18d7f007e38c47578377047a3984017821904ba08cc2bf834d076a101c0368e9318e34dcc3a7434d86ee3f8c2bf803f1ea20e4432285310c32141c80d85e1069a1b9423d8f04847b08f47d4825c847b085404b857f1fc64024835823d0d0a046483e479d9d5607ac9d18d7f007e38c4757837700ce31cc6388eb10c0615c49d28e61275202bc6f2804921a20f8c3b1875f10261eec2df879d0a7614fc7a883911d260f941d58c5d0822430c8e08442a75308d49d3c0af1bc94e960c9821903ea2a04057836b012a379454f89b107c608d40b49216a74738c475785f31d5546f61bb8fe2a1eb0dcc23483d90f853a9626786e4873f14ec1cf4e31a1ea3a4c02583771afe02bc6f293a30e9e3c3c8de917f21a238c475291731d614e8e8248eaaa73f012c7ee539983d63c7a87ad39907ca4e7c87a83770af216b42d7852724c21b0287ad39f076a0f949cc837718e631c42fe93330af208441ea820d06921a1483e847d238a43d41c753a18af208329cfc2271afd4e761f091dca737010c97c5399a0764e646398c710a4e14848a890a307ca44e29ccc37708e24e5e1f28f32a1d700e41db83908237046c875477f8efe0e128f0c14d07c213ac23491e0a72b02ec09251098062078c024806d0ea21eb479b8eaf0e9e3c3c8688eb10ae635fc11391090b59479e8f387b4a7271044220479d876a42f474945df867619cc167879d0d9d17662ef83cd0bb14e4605d811ca1970de403190ca9fbb0f647ee45d58ba217541ea50998c5e19c42c38698a107420c84c538f839616e42a046298c52158c9c6c2b50cbd4e2e31385650cbd09d63198274a713190c14353878e620b147c553858cba36b29c1c6370cc54e061a886e6a6ff1bcc368c66f0da14df631c8a98a6f704ac04d45c187c617029bcc6a326254dde1a8924e8c7b18f49bb409d813a04429bbc2bf0cd14dd615f863d050d4dce1ee9146a6e30c9c258409d877e02729b7c6b10b5d4db635d85aea6d70de41bd92dea6d31c6c7c54793858a1c9c3c9536787a649b29b2c0b31a0d01a60348d07016636229b1c40916454d8631d8a98a6bf076c1224f939f2642f29aec7650fdd4d6e18f836aa6b3028490a825ea36b11a48da4279806e09e40f781baa57b088c95e535782864d329a9c6b90c4945968b290d09d8f11bc1f38ec6a68f09fc0de5345854e422c169820aa6830b5c08e526d826649b28efc05f005501a60348d88a0e712bc25683d50d721a9c21390109d8f13e426f4eb3842e477a034ceb31c7202bc6f780691cd200f48398ec721a208d43b1878926824d0e0988096a0e701a473485e30bfe3b24761835f03d63ea4130900fa68e1e1a7d4c233201d01a67598e39015e37bc02485e303c600bc0348ec70bfe3b24761835f00764d0c8398fa90f0d4d0e10a8217012e04dc7424069805e078c0578def0092178c86882350ec61d7c3b087891f4e3fbc130806906be05e40b68ec926864d4a80cd0d1046a4d52759d0191d0a02bc6f78eb31d724d148688ec70bfe3b24361869306b60dac27a840916d14b2e1f092caa68b3acc75c90191d0a02bc6f787611fde1d8c3c485e302920d6499084f51d9217fc7638ec3046a07ac1304eb38076406474280af1bde04fc1ac8129080e100475987630f124d1496b4eb3809246f4868917f1d663b1c75f83792019406680c93511d714d5690a825ca69b00f49a6535182864c9601d8223012d40660578def027a052409593511d9213d41af809b02fe08cc11a87711d8e1da4111857f20324c929a8c0af1bde05249a890570ec61e249a9c03b268b02bc6f785ff012e3b1c11a9344a6a30f8c2ff8ec6a69f0d643cb534d8452025a9a5cf0520d54d2616381f0a68f3e9c82353458bc608549a0825d03c639a29a1c127204e04f474253418bc6085411490711d094cfe2bf85e09f8300dc7e045c18b82027a99ec04d21794cee0c4933987a200aa872c53f155501ae872806aa66f455c21980e2a66b1bfc5ac505b802e416a2e0c76310261702999c0210a720eba8bbc02f22ed4cc61ed839ea65f15242a78619203640bc14d847b20f94cb61f283b9265701641d753298a0e1522993d0f300dd4c962358149022515ae32e856a9e3f012c78f90f32179026e0a4817f0ee2))) (q (q (ReplayFast.packedGroup 6 0x537630d86bea9b703dc22354c5860e048a7fdc43702963fec23681290fd31f9c3f487690f76531408854d98a363b829e3c37d07a24f1a67fc51b19fd535e0948d78a9ab03cc8a64c9d8d461ad42d08e609937326c64e82a6a9a703cc0b054d18996110a9a9c6b329251a9e3539352a99f109c05e80e295d72bac5d08b9d0aba2ab2a66c6450866187c29a54cba426048aa64c32501cd441e0269106a98f0f74035501180b20ee480854c5801a3f72931d26303b20a9a9ddd0b127a14c4698893bb077945e68be84b10d4645e2a61c2cd272953061e984b0a97f40e4197509189f24242a5ec3dd07c23a2aa5dc47b24d949ee3ac906e8c2b1854219415187c611b40a8927aa97305348f554b7868e17721a5c34b02c952d6134826d0375451e2bf9146a967107c8cf5023808250cc010805b204551ee134947aa9633e9c9e2484388ea210aa57cfd5028e041c03554ad89521b12a55c26b04da084a877c5710a2e179487745e78d22179aa32d4652421124e79c8492a953186c35e54a786220842a52cc0117fe0a9aa51c5710bca1632035c04900d5517e13f945ea943009400d80e8a93f0f14246545fa8be4c7a2f3c5e7287d52763af87bb1fcd5196a3287aaa937196c232549989fe4a02a4bc05f075941fe347907ea92b25742048958a92711d409d84aea7fb09fc9fe506d8426406c836519f89f2467aa48cf0512c5523e277942aa91b119c827548b87a610748144e8989d63a22a3ad475088539d6774851b1ce91d4e36b8752a55705049554f3d8ae2179479e5489803e005c073418386be060aa43c37d031600aaa42c4f106be0602a41c2d70461097e2fa825ea903076c2a7547f88ea0492a3ec583041951ee15c82a6a4eb49d479b53e387be4f8aa3cc0bd086551de1ef91f8a48b0f7c92254758822038aa39c435028e4ea2a38c27d01c951be10d86970b2951b610d8d7ca56308fc0c492b11fb504b634b812d092151ae7828feaa8d30cbc0fe832aa8cf0e147aa8592a8cb1edc9cf540d8d2e503284ec4eb1e3204bc84e5463825205eaa30c2d90c49517e0128bba8f8715c41ed87c2a3ff00c479b851d0432078c3da877f0eb247faa2ec12b28b711ac8fb54598e760daaa2bc1e128411b9e1a386e6a56308749588fd28f4b1e9418154558dae433c8765453829611b42615451a2c61892a27c547076551363d69210a89704fc25654498f6a1d648234f499f5a03a407182bd1e91511e0c58512a88b051c0c05443842a48caa20c129030550fe2b885909f7700f410f8fbaa18f086c34b812f218d468609f84b0902304c48d047f590221fd440e543d9af24f546ab5367a6ce4c1299fc3f70caa195c11f933ea86b15c42f49434a1830f6c860513b812244eaa14c10b285144ee236913b1ff5430629f85170bd215c41c290ef10821ecc12390c0a87700147869306a3e7108c235812b23e550e61a2831f06c950de05f802aa86b00cc28e821921dd50ce134826d038109de137826901cd058e0b18276a86309a4136860f0c4214bc0e0542f806a042405c80e283df0a6c0b041ed83de07b4153542d8266048aa15c4371ff509261298249151150a613e8bbaa0e3086c838542183125082a13c001284b1edc85e5423a6522e72a10c21d263d507e0a084aca83b08747ed541b8b024e9a8f4c42308d604ac8f44115859a0452974c21d25d1506613f92c6a82f04a481354158486402a9f4c3f127d1504e36b87a8a11b086c84654119f5a00aaa03c46b280d503e2fa835f1f724382a06c1831f021252922c5710bd249129b8d05f026211d4919937118e5502e7dc8594a81304e47f854078256123a8fcc37123f1501600d8fd2a807062416b821d0415500640485929ff7052c23684c09f7350041314f0b9e321a5c7dc413784460b5c09b8f0b1ff6025aa00cfa30f094ffe3658b74a7fb02ec0998bbaa7c702449f1539588f64e529fdc51d0432163a9fcd1d307a94fde7d6896ca7eb0d141b253f382624e429f8c35f04c54fbe09784eb1e323e0481351a388ea468a029c053006e3ed29f6c05300be0ef28ccc1b923314fae9ca8144a7d3195c32c805f07654f9e2088432a7cb16ac1e984aaa4df0f6c93753e388da1f0a9f0c46d0296044a9efc26f04d6048a9eec5790b554f6e0c493d0a7b314fc99853d788ea49b29eac0bb0266010413f80e8a7a711fc89353d18422440410653378af24cda974c04104fe4ba29e7c01d005206ea9e6c647050d4f2e30486190a694f2632c80ff054d4f1e2d685350c7e16ba21ec0fb08791dfe019877e8763184c1d8518d8256463287dc3d321f5456602091588ecf04ac3b350bf812242fa1cec3d9073943fe1ee90fea20f00cc88350d38256434a9e2c03120dd4e2e380938a9fcf0f747f3427b806a09ea5dac2971769442e019910a881f00bc885437586ea103a418c5ff106135fe1128d7ea71f154c9c75317806a4c5a98cc03726314dfe19b937e84ef18b413b52f787ce4bda982c21d26094a761f7929ca4af0c4492b525f81ee497a40ec55710393f1e1fa8fc6a61315e498453c3807e0e428b1c58122c54f0607b8f969f5b19647d653bf8c7219929dec3cd0b5d4eee1bc83d4a77311d485b53b786964ed60798164a7670fb41bc91aca7631abc257425f86be097a9d7c34304894eb635d85b0a75715e42d753a988d2) (ReplayFast.packedGroup 6 0x388a736c6f50dfa1bbc5bb4e67869e091272ec70917c5374638786f91ba1388e37a86ed16e537463828be09ad31bb437b8b6899d70a6431184428ed71dac94c47db8ed601a428c8d608ed7145c28d8d6a813f4d5404f4013a31a399c6b480131ce61f6c711846d02961dac7378fb301660ed467584ef073a39b23b5c0131ce61f6c711876b0ec2374467592cb27d537460598d688ed71f6c3b58e228fb735a48c68e67002639cc3ed80b3015e33ac6e8814d20ae1d847f7918f1cba39ba8c7c42d26e139760098e73029a35a427593211cb91dae09580131ce6052c27584691ad200ec3b58fef1e724c1c9f0817d02fe123c74480b7020a0ba420f955501c546366b480131ce61f6c05980af19d637440a69057009243f6a58875ea1d7019c05a507f88ea04d42564fe5844646da16dc47f05b53be68c783b700b20ec48754e7b9fba43f47c94e7986b24d6272ec1371cb939de28a92ec98c34bb48db85a90961317e11392508f8b00e47e183910c8a552a009c0131cde11bc6b487db07ce02cc05784f919d6374402487c51cda317c73c857f2a5e399c77c874f2789317e3e28e6d009211bcaa98e7721a208d42b885e90b8317043af86c90f764b4426c47c5809211bc8178d692aa639dc6308c5f06f23f8c1ea8e790ade434411a85e90b821d8c364878925de41c421c8e5d0286474a1cfc43125d9004e6b495531cee1f6c1f380b3015e33ac6e8808f009255047f48fe51c4646ec095918d08d61d7c009907f0f761f1473d856f0ae213f473c92810bfe1b5caa185d7073e39b2aa0c75d2aad3f96aac8e5d06b204bcaa98e7704361a5c23d8d69016633ac0578dd100920f9c3ed879f06020b34aa090d1013e3f9473c5541825e35a40598ceb06b25502aacc1371ad1555e6b487db016602bc6758dd12376415c7118147245d54ee1dc840aa7d754ec6e8501da7d64072804c47b06f24022aaac13d1cb9459e01d9166a2d708bc8b555538fb635a405780b31ba233acaab8e6f0076554c1139555012d554e0979553045e3972aabc3e718c2317c64ec46f09f248cc09f8c9caaab04f40988e5d1c460d648dd9541aa821d82792cf0f1e49554e093916aa83f13e4a0f55518c4a10a420e554f802e018c88a8392aa9b15e4aa5c5810a6155262b885e92119551e2f49070a4f7055426f51f188ee11e41e983f30dae17ec95185ad0bae1aa48f8506fa42200c4024927b0f6940f681e952ea01b1ac495147dbaa7637441f18e7920de0f8473995451cf60d7c8068e6f09ea0f74736837907ae45cc2bf8e23029204ac3ed809b1cee08cc2fe840b099a1772aa2c4fd25011f6e1df84f506be1f6c83f506faa7637441ee8e6d07c239cc1dc83b519d6399c02480311ad241bc3a887ad24220e0c737841f08de13e4a25500daa7637441ee8e6d06f20f8c73c83e11ce60f5c80650eba31e43748755543876a47dc73355419fde1e5aa9fc4d50bb954f68f79138993b3274257553b815e35a2287c1d70a1e1532862c14923d5164e8628592aa731cdc7c6408381ee0e9408691a70a9a01f404181d700551fd6331866b0c160a3c2a5464f8c9e140c3fa4fc5880e16ba0c3c0bb28521854a9b8f4b006e42bc7e280db02120a9c0f68187038200ac3228de49f8b02ec30a95371e96455c6f28fc48c2b181c30a55378c46183c21955358a564602a99d5332a6a2d9c37e8bd0aa6b1bec3898b78aa671c3c38686f516d554c6020827f038515d62ba85129f3311bc8768f990f4d54be1bb924ca31700dc8c5808c859f19cc16744cd899a131c1ea552d8d5e4a8a3bfc1e30efd54ae0248149231a0014035418389ea060aa94c63b1f19549e02f83f1075d04463b48110aa4b0a5c14581f72a3d548e307862304d209bc21980e8a02b0fcc80a552184da09a402081c0aa3f09b4134803d045a06ea8efc26d04de0de48ef551d8ae64932a55c5792955546e136826b22795466374873caa2f085493b5509808a08aca84527784da09ac93b54ff85160a64134826f29fd54561ac888eaa27087ca88c297052a09b4135820b042215fc122550faa1e05bc0b389f8aa1f25340b58908aa1b4854838527984da09ac93c550b807e08b4a84547f885a43c29efc26b04de51fa909c295053209ac137811d24264f7aa84c26d04d214ac0e1550784663f4aa82c0430055540e3448490a1b309b4137837921b153ee09c94faa1e304fc87854f986f20164a7c550185160a64086407f80f201fc7da54ff821a0382a7ec22f012d53ee23a93dea9f300d47da549781c60af4074542d8236402aa08c05f07e20de4a4b9333282147268e4807085b702ec16d942ca9c704bca71549b883e526aa7bd10f096153d6286854a8b7324f42dc896ea1df43bc79e8001284b509440054f383f24ca429c81be8ff702ec0a24715817a03a2104c0290411179e34885e70e2a1fec403521d88f6055490e54f18af244e2a77c3f5235953b63de87eb097d53ae7d49210a9d311ec0aa811ea9cf05549ca4f1f805e3c7aa72c0bb28594cc6235812b20fd1f1e1ed87c69e3f079c78f52498a7e17940f3851924924cc2993c04b03ce4c9c85e54e38d2e1252910c60d08852f1e910858e8fff0ddc01c8fb48f03159c3c087fe8fdf3d1c5e3476d8eda1fba85fd0bf0fb1454e21b8f9321fa454aa70c00f2179537e44581991125)) (q (ReplayFast.packedGroup 6 0xa340f847798ef23c72981c227246538c60188e30a3230ddc8f79190a02f201478b476782561d9c0a4800502fa1dd480b52d981d608b42959119080e4b2e2148431229d3f9609e8fe49cc31a8c2cc86b51cc148962b983f32271481e021837707ce0eec8c083910c8a47bc2149190a3bb17742eb81db0a99476e237903b085a0ddc1f3941f233e44e431f92610b3a1afa7fec12b1ff9475e02191c50725474e96e94d299f70f2c67d433b8f360cea8e7c4f9237b0f9c2054f038af24f6a121c2431e0546c60988ff0a34f101c929519b85764e228c4c3a50a9e0a847cb514784d20aec153512b868a059288dc1af26e9443637e8bd296730bf41788b38a0eb0fac2054f8f8c5a3e3c8eb4f5f8df21bf456a4b3d85ca0bec17a8b3c9ba3388c7af8dd116e941ce14782a1021941a694784649df300e477c43b780720edc02c808c9d933b24831c1e3201f07ac0094ec999f207946704ead8a3a004a711c6c91c4535a637c8d689d4f0ddc9e34ea3844a4cda74cc3e9237933de2918cf69d2b0b14a9c4e8f8176473a19dc33b059d3a1623b919a9cbf18ec9f34e5b856a4e2a6f0c0fb234d35ee0a0907299f70ddc8954c7387a6474a636c67d07a915a63a4875688cb31b40308c731d0a15a47d98e9908ca3a3c1f292d919f6403c6bd8ea7015e07ac6f0807107c247743a74c6da5b233ec8078c6d1cbe396c1a58ea698df07ac0394c6d98e63a142b48fb31d3213cc6bd803f072210a42328e8f07ca4b6467d8f510c8a107c807837718de31b40f180710eaa1f5c23084351d2a0eaa72dcc731d0a15a46bd803f072210a42328e8f25b233ec7a8864518de31b4861847920563ab48688ec888cb4b6467d8c731d0a35ec01f85690722107c8078fb31d3213cc75381eb00e21d3c3aa87b71fde1f5c9cf93d908c211940308ead086a41a22b4d00f1d4601841f38e5b1d324b6467d8c731d0a3a9c0f583b51d1e35ec27980710eae1d3c3aa87490f6e3fbc3eb93d91d5a418c21a906908ca107c97685150ada15a42f185f70a7608f427e9454a0d3196c32e823d09fa17fc36b874509ba0d5ca225063a5b233ec6398e85076a3a3c75381eb201e01c43a787b71af64b3c7644ea398e63a141da8e8f25b233ec9cf87c10eb23a8a72dcc731d0a10b496c8cfb18e63a141da8e8f1cb6018423784f9289635ea807d2d9020e33ea639cc731af53a8e84b8ea698e731cc0598cfa9c5b0524279842308d6413c939943b0fb131ce6398e9920de3b22639c0b319f600c40838ea3083e31cc09f80af1c5a37840a4806b07c242440304ea39d463b260578de09d4700c488690169d4302ec8e781869d3f00bc9934e958a0e4c0a745cf0f21893a0600693c49cb7012c7ee87c10eca396c6f091eb2596051c7ea8e2c9cb702bc6bd4ddd89fa01823e1c3730f8535de0ab82dd272933de0c585430ae91f2e2b887cb1e2d103e30f853080c335dc74f80af0166377467b81eb00c23a04018911b0ea21d3c3d68f0f1e7e103c1c290d11d42396c28a900f1d4531a611685ac98cf08640cf40619d9235dc0598cf7015e37740308e9520c61d3c78790d11d46319c2ff8409047a0dac1af84f516a5319e83187570e921d3c6bb8ec91ea24f0c322851506ee3a7c0598cf703d602bc6ee8c6918ce0fa42bf8fe308264dcc74590690a76150c2b386250be6498462f8ea0a0c735dc0598cf720923a7a764ce9f1aee02cc67b81eb015e37741fd8407076a3a2ca5e81071e4e01c475191470e9d38a62eb8f85211d2b9e868944d0eb9244e1af823c8eb717dc9f846c79e860d3481b434b8eb6425a090c42d273501866bb813f246608540598cf7015e37740308e29029204847408e9f006207ac573911b07821d448fe87ad1d42442c8b48e5a824301847148d77015e37740a4815f016633dc09f803b246610b481d8fb31e9210140838e9f212a12cc0f589130c7e2a6455b40f987c6476a05fd0750ec10186090806119ee02cc6bb406180c252f405f8e81006252ba05fc475017e44e407c857f1d4503e607c81219bba02bc6bb40f980c23a2c1ed80f919ee012c74f933d0f821d948c48fd481f311d405f913918d2319c01c9181077646c205fc0611d160fac1f48ddd1d463c9c74f4061826a11d46338c6901f23a0403083b919ee3a7c08383e506f23ccc7f18ea11d463cfc28b87b30f6220243eb94a30d1212c4257841f09ca13fc232865d047901861bc847507ca0f5403081230d0602fa030c3e500c2007c0618443075902fe1f2806106f211d41ea834b02420ebc28680bf095a10448e940bf87ca0de427f80be8243007c02f81208697018497183ad003e04861a586c6817f11d4799906280c3018405f83ad01fe1b1a07cc37908ea0f941ea83b51d9213fc07c86830242006400b86c7075a3ccc07f9063a21e110c83184b082430ed41c992f90c8a142491240f988ea04840918019003e03e49035069875631748874ec9876a0de41f283d5095e12b43209261084a18942868509265a549c7a880b49d8b08748344ec39d8a3b0c2fb8ec89d8b17d42f98ec4a5df20640705089a67a42242f2c5e50a7e15c41ed85bea5a30c2410852998b9a46ee1a886e2a31b4a946b045378c7e3dfc29b496992d22002311c623088939ce1a482109cdf116c4ae4e6d9ba23d7c72ecdd11cb9388e7368f5f1ba2) (ReplayFast.packedGroup 6 0x4a0a0d6c0d7035a06cc4d788270a0e152c4d98f7b06f255045558390835f1ccc1b5414f829e06a406b82bd2712190cab580d3018e068460d83452aca550c1b58733035e12d44cf810d010e01d415a8ef326d6521c30d8eaf07ca4cb4516933329321b120d7c2bd021a021c8de8da483531cd41b5414f835e54e4aa19565183655ac125814f018e3bfc0d4823106d6180439e41a981b60a7c0d4956f00b20a140d480db053e09a4168821320da0f4c20e42d1868a4b7ca6d841709be0f3435642b5896a536c4cf41af857a092c60d829f2a8654e406d93750352043403a956e829f0af412581b701a6068460d834506625594aa1953901b651641b586eb0e720b440a789d1131e27844ee89d713b618d42fc89a3271a208441a86d124b212d425e85b50b6e274c4ec8ef30c3e152a0a7c2bd01b60cc40db82d10b7627b44cd8a2b1426289c15a814f135a06bc983808b140d16ee15e80db066206dc168862f0b7628c44f7899d146a053c2fc89b0829f19c4133814e8b770af406d8331036e0b442dd85f9049e26da339c067021917e60d78085260d16ee2c385bb067a0cee41e88150bf10b464f98a3b13be285c5148a33146e19cc31a85bb0d9e20ec412938d136a04340458a0e849754e4ab281a12ad6034caa18a0d06760b4406d89e9105e086c125824710ae51642598a09134212144da80851eb126860ce8d9e90af28cc17889ee905f283406d9539034255ac06995432aca0cec4f482d1057a215c4e68457138251644e2824f13421936042810c8677036c53989b9139226fc4e589bb138e19c4376823d067620bc34d90990c9926e60ce900720d1215e9ba82bd10ae26e456989a1034a3abc03d81f695a7093c4e2873706d5283606981a12aca54e45064a73a00e4dd2506c2bd2abe275c4e18247135a02140fb49cd93e228dc17889c68c9b41644e042d1939a277c17889b8856b18ac3188a36829f071c32682b5271a20843cd88350f2a0b440a786d0941327acab08a22902f282450645638ac6281a0d0cc1b068a54e4093939103411cee40b8ad283432ec41b587350e76049cab2953901b60af45db81a107a229cc04b801700363aba539c0db17620dac39a8127034253041e882bd183606dc5398b3504023aba59ac36b0e721cecaaa8075260e55a20d0c2bd2a7255945d8836b0e761cd439c8c1b0342083c0db85ab08ca4b745ec8085250604a472841a1aa72559410782bd01b654e4aa1956517620dac39d8735176e306c1a284ff14e60ffc2ee81a094e70af40db80db2a72550c5d8836b0e761cd439c8c1b053e06a40d795692aaa55ba0d0c2bd01b6049cab9956d036e08541388213030a00840568a73034204bc70f41a18a3a0682539ca731c5e36ec70d85e9046a147459a4a738256396470f8ddb0bd214740a48a72976f049c84194c11f7a447c0db85ae9763049c60d83452aca54e406d82bd272255ac84184b3246e559a244cbd708c9121e5d8848709122eda5d8cbb109162f0a72cce4902523a6a70fce1f02523962ab9d2ed036e46daab8c18b0c4955be14280c701ae09a47579487079e0f449b59552aadb55b409781291c6955b673f812b1c4955ae15e80b3021955a69418a2eaacf1ab49c45565857a0d0c1b25563868a0582ab0c2f11381513e03183ef289d557e80393ccaabb0634105555b825636ea4f4c9bf13d20bc450b55598ed6361aa6bd4d71aad522e32986550e79391ea4585dc945f28bc715812b1d2d28be09781291c8d28b64d990cb0a9526ce2a3857307de550c2ee49af936628b44d78559136128b62b28a2c936726cc518855b145d555e1a294ca941326a42ae8a08aaab01f40865553883a1a1c31255438caa0d1ca3d5541818e521c75783790a99532e08e815c9557141c55583a70a994cde57683bc902f205c5cf855f17392f660438efe97af04a46ac4b978dda2b1a2b1c9a90ac62832569cb9b172e15645cc411da9960472555c1d715552b265648ad317b24cdc5eb55398682306e15e8364955707747574a1b955a155c5ce45618ac2286c2ad8b9694372aa42b0c5530ac22aaa50ccc27025e306a4cfc99f1436286425e8a24943712ec25c8a1a933f26644cb84b7133d54be33d925aa9a70e942225199a3324f32757c0d71d5d07360e881cca28b3ac48a28fdca3c7114c9674faf829a13ac23491e28ba30f4c2718faf0ba20d4427e86e2a34313f430150b787560eb428381dd0c4a445423f857d216d42a62378377027e40ec2168c61095a468427d92612151478602491e0a89710b4a2554bd8af2088498481890b5a16bc2948523277619ec6f2862508fa0f52a58c47517a952be3318f430c6e16aaa2ac14d01f1466e0d7919a839b0734015544d8cfa1b82a1dc5fd08153cc60e7824483470fdc798419d8af2083a003c1a3000e06729f8c68527a1403e9f8900f19cd4fc60f281e31a353ade28e85191d6d4fae1ec8ffa8fd313bc236814b07b21fa4a154f638c123d8a9edcb4505c62da28d9c4cb23654f1e30f861909014e2e16286688b273fa47d185928927124c40352f588464bd424a53718c3e182c219535581e6133c0b053378ab62b325eac379266d2b265648bd5159615545684bd58ac615745ea4ac98aca15642af8ac8a66f0f941ea43a99f5a00ac1d48101088d4c9e0cc8012a2d704f48b553078536)))) (q (q (q (ReplayFast.packedGroup 6 0x52ac640425f81060f042df82ed0a624cb41d186350c5e02cc2c285e30c42183c3268f3d04be14bc63a84870a7e16ea12fc57104bd193640087cf0bca308231ac2350c5d0e8e2df8531265a0bb41e08297052a020c1228c57189252ac62a83a321de31143ff8047284a3c5a298c297052a020c12285310c6a52ac62a46358a6216fc1768297052a020c12285e305160a6431a81eb009217e4a558c9a8c6b14c42df82ed052e0a5404182450c1e0a2c6028c03046a158e3008f8d080e158a298c5bf05da020c2f18531181a2f9c0f580490bf230d2298c5bf05da020c1e08297052a0914a8980830bc6031c31a85310a32318c95685f88a63020c31a85850c1e188429880c704da09ac5458235042630142b791fd18f2101c7a846358b0a183c310853118ae2fb461e8571249247f4624848b188916fe04186168b77020c2f18c35046a0f8c2b885bf101e3e8c60b90cd18390bb604185e3052e0a54145829905da325c62894a5046a0f8c024809f018e544c61642eda65a0bb414b82950106091464b8c5118fa52ac11a80130c42183c2988c93230231dc4b490cc85db0f0414b8295010609141458037090e52d42d285bb192e3144a188c6b046a0eec1c8835906ca1874307826b04d22c5c58c82ef05da2c84a5689ce8b770f0401b821d29690f06145829703e609ac98483c08ac72c9c5708b2b0b4a155459243c185160a5c0f983c1036254421e0c5e301060784145829703ee185c99683c1230218bc2dd85631e7a43bc4058c490f164b32317c0b318690f0664b8c51078231f22fcc23507c6027a2ddcc45078231d22b1cc5507823202243c03728650f0602683dd046a027a1adc2af1f1d020e04192790782020c310860f052e0a2c136826b06b6324c2ff81f71f1a121c2988fd30b92469a243c2691fc10d6e1458297078207dc04185b50c42183c14a826b04d217fc7c68487081202bc203836d2a26031c29892531ea2171c5d78a9d151a2a44171835a89170ed47a844878bfe32641458297078207dc0418295015e101c1b6835f2a26188430780c70a62004c54e8f510a3a31da242cf2100250f06059808284bf163c28a918081070f042ff951b0bc60a5c145808303c207cc136826b04de30e4606835f04c61e0c7e9896d1e1e08cc7888c208107178ca8d85fd0bfe0f04618826d04d2121401b81bb03821454243826d04d609bc7e9896d043a08cc0418c87047a5434788408381063194788921504bd121e136826b18b63f4c10e823301063102242cc170bfa17fc1e0860f0c4214c48c0828b052a0db430786210a6230e461687db03ca0d7c54e43c18bfa546c2f18c3105160a5c0fb848517ce3034616804904da09ac0f59507013e09741e0921b0f0912162428c2c8747145462885190a2e30f41d18c44890b145428c9521182d0e8e022943286b72b3455f8acf0dee177a06bd51b2a21031e8318297052a0a2c14c94a503ca2fca041c69106b6200c2ca407d8a4e464203dceff00f609fc03d83a306c2020c32382bd04d2036c06b8485018e01f48578613050912161bb837d0a69031e04180c701ae00ac28580db0c8e021c14243a380f609fc041864700f60c6418282bd056a0e8a20ec5972a950e8eaa6820e872b1a1c6f2433186da0a6c0f942d187760dba15ac34306d90a161c8853484970d1c37241b9868e1c9c1b6418f942a287c2428a32811719fc795408381b601ec18c831b01ae025c0c78bd900f609fc045831906360c7415e864d0496020c1428819056a06e46d642b5810619340dc8db100261a3c10c8b12850b020c39c81b91b5a004c10c8b051612122c4e1424b81ae01ec13f8bd9072a022c1258d61254a3622125c08b00f609fc3b5418f849601ec13f80c7031e022c18c831b060a0a140589557272202cc69f8d53029206dc52a4285849601ec13f818f01160c6415e8285015e19346b28cab036e078c53f4285aad602d2125cbd901ae0e5403d827f031e022c18c831b012e367c6c1851d1ac906e620492828107121c04141a5834a06340ec820a836f367c10c8d64835f539416d9126834b063499c8210831f01ec18c80db063a0c6ca60830524e2069403d831b063a063c27c8ef3082e53da0c7c1a5057a063c14f84ff06d9063e0d280db00f60c6c18e818f068e1cac27c908f0961063e03d828300f60c7418d80db22ea530418c8305057a09a40d780d7031e0d0c107418f86fa09a4a3d90af031e00aa0d7d0a32aa506b6983836c834b01ec18d831d01b612ca045c07b063a0c642d982bd0c02022a0d0cd5702563672045c36d068635fa041ca291426121450e407b857a01ec14d8364810312ec19f86d080f718f406980c70342020c15e81f31eb2020403d808b034a053e42d802a8107053c06981a1010606b42038562835b020c20382bd0c8e4f340dc81b7035e053c06981a101b60e4440b8f7b222a4a8c1b54083829e034c0d0956501b60af40418647035a4f32041c1a12ad6034c0a789af2aca54e415e8083050e182c2a5854d13663faa041c1a101a6053c94189af035e031c60d829f2aca550ca9c80db057a555414280d7057a09a4ab794870052143c29c80830746391a0d7c0db2aca0684069814f0c860af49c481af035a092c06b81a51eb201ec04595410e75092e06d95650342034c0a78643057a4e240d781ad17b2) (ReplayFast.packedGroup 6 0x3194a30919896a30a447ce4ad3a1fe363a42ed1cb08c1200e23783770856109458446bb8c1a5372247c02904210d76013811f06260492197c57307d2200a196d183204d04566178c2d0a4614a419790a3091e364c08a832d1aae0d7425781411af21aec6d2885789de4faa35dc35d185e14a4616832f0a46428c08a84ab084e4544257814107ce1aec3008e1a8d7735e41ac8db106d613dc45983d486bb30b4617832f022a0cb46ab848f1b2614a42ce86af0d761a8c6d88d791bca4c4c27b93eb13423692196c5230a52428c83f8135084e4de42574115891e364c61785230a5230b419790a309fe13e46d88da5086e04546ab91a31faa04d47ba91b322f2109c42b931305b635e41ae832d192e36bc365836b16c50cb6201836b16a104562478d93065e13e46d283d909ca14ac291942b08da052c7fd87e71cf635e43b4800d028209fc11592c9022a0cb2247cc2f0a4614a4616832f21464e5a1dfc4ab01be12ba197c52b1b0e36742118c2f185a148c294851507021eac3d88f0f1e7213cc67f810f065e350c56983bf025e35e4a1e81af05aa061c8378cae877f02ec6ce84f31b0e108c0208c2f185a3ac42478da5077e119c7e78e8f028e415c6578187285242bc42e80e927aa4662569c4f308460e043d88f390f56049c0998eb125ea123c6bc8da508ce1a4c1f38db125ee13f4837930b195e0ee46c9432f9b3a13cc6c3842307021ec479c8c2f185a0fac197812702664bd46bc86931b621804a5e432f8176043c6ce84f31b0e108c7e88da51d6211a4097848d1af22b4ca1e868904fe08ac1968433065e0b5420981872072047a67fccff1b39387e072947901c1386e29185290a564a9c9d54cff9aae0684915426f84de030c9894c9b888640242224c998a92325e1f48c8183b6209c2eb4b8b897212ec5c54c7d88f24c4a63ccf4315d531de4eb839298eb197427b8b9098e3368c0958d5c98cb0df48594a1b94362e62631c3f7047e2c8262dc08509c131261ed90ba987b19d431b871b0d7d1b36146828f0152278412284b50b6a1b3213cc189043a09e2585c6390a5d24de49b845908ba2c2a60dc71d1edd015602a943697e71e8c1804bdb88f60fd493d4bd9882610ca5ebc08503e92f4e07f94d0970316a48534a1197522e545088457170128465d48b5d172a11744b0817701aa28425e8c4a915412f0e193919a976f10245ca4bb185720c641b24baf8c723a5259ac46f095d1e56076879496573d4c4ab4b2798da4952590d19301590ab6156827496332c841a38729162e2c64183831f1e361734a028f4c96430d1c3948f1b16320c7c58b86e3164219f433f872913661b9a590c027003a038258cc72906d52c5e15c831906cd2c4e41b93f483b7175c0ed85dc9613470482a4b058a1e15341be802a95a7355c9fe8d78959b03ccab14aab884e10bc83b4a918c0216b2546ceb91d6e398a545c5171d5929ce01c8390947715cc1fb92871bca428c0d14a3988464c0251bd03b135a430a51ac47324c212c24e8c6a50d6e446429584292ae22742516c4310d7928ae5e48bcb0e0a2d92514d3291709289e0f28cfe943b146c4204a178af208949b64a15a1464fe2509c6590cae0eaa507c6bb0d66180a506d1c50b55282685c9096940f3bcc49249f397a22f4c3828b6a93db150ca2349e9a1461094814913893c30a44146816493bf079413149dda992038a4ecc6b1044a4a8a4ebd1ef2449274e1cc853f26522f6a4e8c22b2a61273634e86a91bc9272e35286b71bc9271e234868f22d908de0c682372741271698390a0937f078c01787fe8b7b49847ec454185360a340fb44d389a64bf20e5c1cb0b7a15024ddc5730bfa52ba4dcc13508ea3f5474781648f9f08640f187ce936f4eec2d749b58262459a4d9c3e707a920560e7881503ed0446088875c83db04f404b40b9a84202e40f645838b060b6476249ad817a01040a0827f084e03a24d0c3e708ee0f524cdc6b1255d263e1b682c301c925a64b489fd14021bdc4fc496992d228e437f8a2092d31be43888a2490af0f4c8be91aa907b04f47f841d583aa091241dc5ed03d64062417c0491c6120967a1865d15a920561468244901f018c2a383ae900717f42ee47ff809245923edc46921c21a3c2749229100d1f3e2f490188f9b012c638806c8f3b521c312433584ca0cd478a827286d30d0439a830b06d11cee1a88675249e3dbc360951d0d7d1b3e342811924b518ce1a790e884e718cc17c82728d8b18ec83546918e420c741b3410182024a82343d1690a56446491384a90f3919c620f8e768c9b038c073827f028918d61f2953a8947128c219462f8ae20f8c3e645bf8d2e4bd22ddc26b04de11ec97945638dae404a298ce231cda2dea243c60f2525020e02081ba80a7020c10a8297051609b413585630b7614c460b95110422121c1e8805303ed14c604182150a6116eea8b80828ac7020c10a9277010608542b185311861158e10c80828a6302bca8844878c42183c1368269037606f4022852e8783155c993425f86be3d92041c3c10106185c12f8c35185a0a5c14580b1080e2f9c0fb952703d6439461043c1815e097a1d1c44509b90bb61da952684bf0a5c14a8083048a183c14582990b7e0bb429883a30c6a097c1e0856319350f0612f80830b7e0bb4298932d07460a5c14a82451e4e)) (q (ReplayFast.packedGroup 6 0x7440c885f0382227c1e088e0866b0ddc1bd863b094a218c21940ef881221bc0c38709045e225c43687cd11b21944077833511d64efc1268882866b061c3848f4f1106206415881c71146066419a489b8b4a2c2a252c37706f61294756486f830e21a41ab8eb48d8b061c38286c510de05cc428486f824e061c362886911363b5c3828efb02d221ba362c127003a009c78886c5103203a2788c127003a009c9774efb86a64d52752c3531d493bc667788bb11721bc44594eef91ea22ec37d88b491ef3bbc47b871311cd3bbe384870b11c53b5e1e780270246391c08f489b91361c1437c88fe9dab19041bb837b08652c2e1be8377161523d676a87130dfa23a20d6c8f5035a238a47ac7130e2223d276ac8f90dfe238a2e4c5c904513ade20188ac8f9b0dec1bc87cc9d6b10241144ead8c7610ca432c6370cea1af2431c187079e0074013886509621c1443186c525dd3a9e22788d89d2b23d447c86ed11ed39f637b88f49cef0c7479d4e6d868652da735c4091a2d396607082c31f41391e2678f7490bf0df41bc885e8b9b061c1e88029041a084415a85cd06160b1468b4e3d861608426bdc3d1005208941084d179a2e35ec47486ed11cd35ee37b870311fd345e47d88fd0de22392182c3050421228614a836c8b9322dc38184091165065e1be83790b923bea0cad4df032a065c4504cef99de23fc37f88e699df1c2c37988e890d321a447d871111cd31c600e802701cd30e619394a69397113446b44a38c82128a44dc8fd0de623ea449c3531edd223e4e5836a910b0b140dc47ffa77e1ffa434c7050e16239242fc5c70a911f362648440890b12143e688f490b7154c2ab88828557195433a8de484e70aac13947ff86fa0ddc014801d24d61f4e31c85348f9b15744414551915a232438288ca845308a447b88f50e0a22d2140c28111ca239c38088e285030a0447b870d11f50a06383870311e908be11786fd0e1223fa117c8f90de623da114c22911721c0445b42298e1e1c2447d41ad8e1e23920c3c377035a363411781ad196a00c46d882811b6a30ec61c8229030e0f441bd83c906f24e646db85fd1e5232042d78ea70cea4c4a140c229045e06b41bb8d8d196a00c414085151f520e12140c1ad045208bc65a83771b1a3c846b78c3b1872061c014801d0386154410d823d05021f322a8c187005254c42a847cd8b063792117c1ad06f208bc6cc4551830e08f41b59514891f23241aec451117d0c6e423845d119108be24784e5035a0ddc6c6822f06ba30ec61c83d1079e0f246bd831a891f06b41bb8d8d045e0d740588d49035a123c27c90ff1b55123e0d68c3b18720f441e783c91af608f41b58359116508be0d680b11a9208bc87f8dab09f206b41178c3b18720df41bd831b0d4e524a18dc23d06d60d6418d909b116908be0d68da309e60ddc6c6842306ee06b46c6818707a200a400e837b045e10cc32486410c8a16c40e18db51ade147410c889286bb368c6ae8c710ffd061e0d687cd1b4613cc247842306f236641178187196a00c4a75422f91a2101445e4187835a1f346d184f3091e108c1bc8d99045e0f3c1bb801d06f6009c219886922ae041442d8c7106ba3a3c0a381871ade00cc1c187d30f5610dc7878dab23d615446a4485b90be101442d4869824e04cc6ae87ff9c5a02c46a447cd845e05040d6822f06fa0dec61d8c390d4e0f3c257837909f211041bc81ad1b3213e47238daa8aa305541aec3cf06b9123e1bb81ad1b1912162ac855b110908be1178229047a06b41b58359063602d465a88ad080a012c1bb81ad1b1a00c41e7837b07920de408390d5278a21146d5875525be48747f784db1aba051ca31431b835a0d640588d490636101404388b3108a36c4793845d0be636dc45b89bb1b690c6e1ac88ac845f39b41b5823d06b2426a114c379035a36620d9c1d30aa106b61e8801d01660c6c44d81b3015e0dac11794fd06463f142d785fd045206b41bc887920c6345a0d9c485047a0c6c1e888ad0f9a223c2478407114e16b445a8ea7111609540d988768f9b0c6c059822d03ea21dc8318cef1a59123e13580b3115a0c6c1e8837b111e3f14203867b0b5a22d4753931304aa0a4c15181f710ed121618d83d1003a08bca7e8485062e3f144564485863608bc247431b8166121411487cd11360c6c11e821b043e223a18dc83d090908a61b5934d04520c6c9e782c10a820db20d6c2c103591f363e6848590d202cc24247cd816634c41bc8ed7009621a444d883d06d622b405784071c3222d43e6824f21fa3c423e6c03106f23b5c1e883c90f9a1ffc778489b91360d6411e489b803a07b611181ec890b0ddc1b7837903ea1214677889b10fd33be0f581e519dd12166968ed5090a3bba44dca8b1cb121a6059837710d202bc6f9486986ee342c04c83791d6a012c1e883cf0792226c71e90c502921d7c3b08fa70f763fbc86b92cf1cd610d441e823d06d60d64a0b886909ca057c9a584d891370ddc1bc8eb507ba012c1e78131245a051c82b875f1f4e435c7f88e6a9117222c44782eb1135222e17282e31115123e1e8848e9cdb08f41b583591169396628d8e7c9a2f345c6658d2d1e4e34ca728c45908b62b0a723c437080a22fa46ac8d111aa38c61bd837908ba114442492df119d33fe31f852e992f0fd480f4b6384d2) (ReplayFast.packedGroup 6 0x232c077819903660f24394840a8367232c077819911821b1424783c90e6e102a0ccc40906d2066446482ad03660acc15b82af115a211c44e80db00f622f407b844d117d06ce46488c7119a1bd40c385b7036622b439a82c11196189c337865f1042208c41a880d067a22541a1836505c21a642c4889117620c1c2e641b39192231c46686f5030e16dc1ab873f094620843f9879b057606cc172889c83670b3c454867b05c223341e88029003a008c1e4802705ee0bd40a78891094e07f45c085dd112a230c0d981cb11890b964638bc30c510b3e17182e5113a2f0c44842bb866e094412b8895112207f416788a8855b10244638369033223242db833b0dd61c7c39588cb115a189c159865f10461e3c2c382bb058e227442382f9055916de1be83790ab23e4446245878812231c1b4819911920cec39588ad0b0e02147ac81cf0b6d18a612b88908b0f06644648409118e0da419d872b115a0acc38f86eb0c5222f44658627118e0f441be837706f23e4446285590cbe208441487f30fe2161c46186451eb614d40d885ae8b0f0de41be8f91118a161c9c78ef5112a064c9324629908e116c46445b784a2225219dc1870e1e22b41608f7c83330664466872501de2204465419986d20b240cc88cb0e5e3e2a0ccc40906d2066446388c50b6e1a2407786ef0c621ce446188ad0b0e154c19b833b24b10da620488c710f218a44648369119603bc39c879086d318a44648409118e0f44014872f030e220446686fd115a0b1415a8369042518a643c8409118e00a400e85650c56230c36888cb0c52061c38786f5115a23341a38e77113a07049934629918e1bac38f8629119a211441087d311891b464618409118e15941e8868901de161c2d586d10e561e4612c88ac8da3231c46688450f2223142db8eec8c5718ac20488c7030e03bc38786f5119622b4466863f0d9b0d1c155828b06d918ae20488c710f20f3c1bd802706f21bac31588ad0e6a1cac46588cd1cb6208441a833d112a0d0c27e8441117e095444886d110d602a4366815f06ca50e4a6246d1867e12f4368462b90f2102412c88c68947197c31584a31179220631b887f855621ee145936890e309a4321862490df0bd4446486d8cea18dc88948699162112c45741ad835a22cc45b870d1169147e28f88f51165219e28188d526d6115c4e548638c8218dc281485f916212dc45d485b901e2222428c293053e0d92427c84f0df61bd4472484f9cfa238a426c6370555128e1bb837b0945212e39092e090931bd438688e8908b0df41bc87910a91203e40784bb10cd207615182971399203e25a84b70d1621ea3ffcd2919f21a5c68d47d38fe616dc40e464986ee0dec3248432890b121444088ef0aca23c23c8c3d1003a008c1e4802706f21d360ed8b050bad06ce1be837903651b3e14882a103ed140e46a850308b611644724503909a140c428466d8d9e212c33688488d9f1b3c336845311a11b3e46b8459119d1a06367868111ae117446d46cf909a2144228884a8d8b0f3c1bd83c906f21104348c44501fe137a345c37b06f203fc224468780ce0ef2340c45508a62392336c44f08962132328c3492611193e0e78e6681db03b407788b88c630f441be83770b9218e40d885af0a5d173607786eb119222a444e82ef06b517261be83770fa515461e99242832f0d1c0cb451f89ca3bba281c4571c61134e1bd89a0894b0d1c348440daa161a1a045c65501150f0617d8b3883931bf40e4439587b2523a19ac46f283d0206378808086670fa4a1d42b1877629ca140c3090d9d09ce20b84d284cf0fbc40740ef8d1203ba117c28f257508a602e90228393178c72e41c5825638b20dcc4fb1f3106661be83791f2103be0dc818701de06641408d17038a0f44014836b0b9a474410841b9838a061c07781991a2e0d1c140801d004e4d6c58b8e588333101407788c9030e102438088c681df066420280ee832b065443f8873033621c2077c0ef119a22140e24199838a0b140c380ef039206e40cc41c99f56071607681c9038a03b420288ac8393061c07685c8838b22cc7a38845069a1164457419991f21c1c474419787a20f3c14f8341072903be07781870d92065c7358e94832f1bd437788fa81df3d4c36480ed030e22e477886ef1d6e22d2076c18706ae03b43648ef1081208ba076c18706ae03b42a880ed030e21a41ab8403045103b6076818701de1ffc0cb40ef81da061c077819791ee101446540ef81da23fc42f88f310323d3c45288ed0052007444381c1078103b60c3870b10de03bc0768cef11ee4a643048665094903b607786c510de0cd432781990806065c46687cd25321824336868120d6199443c88bd1186211c45f88a9118a0ac40e4863101da19442068267066607120ccc64f030e1c241be8379045e234c47587cd1dfa18c446c88ef1e9e1944206885b0a06220c40c88a304ca0664139878d0f221d343f8868b0a3d193e0c387090c7241ac3ff822f11a6213c3e68ea681df1b14437818701de218c19a8f4f0c9e08bc20188cc8c9f061c38483d107920de43e68e4725823a9433684050c9e3de43ff85da8c9f16d44638879117a230c45f88a90b8e18c420682670c9e2312431c1870e16218a077c86f030e1c2c077886399de23dc7a784a5894a237c3ffc89b0ffd129628a887d0052))) (q (q (ReplayFast.packedGroup 6 0x45ea391c01d29dd133600e84cc80ff007403f46d1803a45022eac01d0ba91b3600e92b88d8b00748d646a1803a3f8a34dc01d22e51a6600e8fb48d1700749304681803a4932336c01d2381197e00e8f228c9300748ac463b803a3cca2e2c01d0b89172e00e85ca8c63007478043d5803a0f52315c01d1e0d00ae00e802a8c530b4c11d820e8b9b08ac4e885b08b930074a8e43c383ae15320dcc1b90959067e0448fba802b00541e18bc7033d16de1a78f95048916269f882108b0f438c86441d584220d3c0ea451f83ca437a281c033144d129e2bc89b6891f1d648bb4485868e1c849274433a3522c821e8c46f24690f3e7d9842d027e40ec67d8c6087931834240407b821201ea1bec01d017654121bdc57904250de60e9882686ef0ddc5208a59049e298a1bbc377147e09445244377849a096452e4369aa1e05c40b6816912190d9e23f902a86bb1914832433da0224cb48c082b11dee3da41db4337827e48cc23a81ff803a02ec01d811f1d1e05940ff90e6860b041c829879685ef10d480842e793c253540b242e5803a47448b98f74859f00748e8951d1ee907763758f8a83af00740eb81dd00550aee00e908f18da1b92157c3f51005072e941882715d506ce00e83e708f62c220d6c01d07ce13e41ea902f1f9231ca0cbc4d5211d06561f283b5075a553c1d540ef87ce200a076c213061a0832063c20d1ed64522013c32106c9008e8508746803b031c01382bb004600740768747157a065a040c4fd0e85009e04083d1004e008c15d85ab003a03b41e7837d06ee0dec98880ef080a02cc31e8743032e18ec7b88433095e05040ca4197857603bc31e83d1079e0ddc0409311010e31c2077c023003a03b40cb8080804f008c00e80ed004e172404080ef032f10143a340ef804e0ddc1b78023003a18040764029827a377a013c081004600740768405080e1d1c31c8e1b06d1007615d8023018e02040d98377003a009c1bc81cb005206b4070402987a2008c0d982cf0c8a16ac06381cb055e03bc0cb873d068e00a417283d125a20de47ff82ab1f2e1a02172c01d063e025485092e6859f008c0d980c7055e03bc0cb873d068e19541e7837706f60de421984af0282035419d8de50daa11043404197818e06cc01183cf06ee0dec31d82c5032e10cc257814106c90abe0d98023055e23ec31d938a855f008c06388e706f60de416788dd25be0aba167c0c70046114447342af88ba214a0e5c3cf01be12bc32441b3804606cc1a381cb055e1cac78d87cd01de237447d845510a50abe0e5850303660d1c1e88029003a009c7ff82af059e0c1407442cf87a206cc1a38fff055e00a496842af803a009c5d8831f01d1072e0d980230e4e0b141a381ca855b0ab477085ed1dcd0ab62f485f31dc506ce06381b301010aae1489042836706cc362866c83670ddc1bc81ad810e0ef20c3c0872089008e0d98081080a008c320837b06f2219c46a850311ca112c96f88da804706cc0408405080e008c15682ab06f60de414c844507a20f3c1bb81868047008c0d98081080a0f441e783770e421b140c3d311010e1a02011c1b3010210142038187035a0abc3668023036602042038405030e06b415786410d72212c2814023836602042028407030e06b401183d100521b0c9878e3c83674e1c31b887f03660aee2038080836706cc0c380c70a3d06ce0d986370ca60df41bd92930d4109de2f985e91d5106ce0d9872f07921cb40118c3d0c6e0f3c36284d904ee25ac15d82cf00c20b9c42f885b05ca096447c42e791c622cc12c887c85cb203c42f84b704b22362167c35d0c6e25ac76a86c5059e0b9417b82e704b221d217bc86911650b9645a82e711550aee31b81b30e5e25ac13b8ed5004630f4362836906ba0aec069866c8577008c1e8802905ca084213bc63703661a7c2534195805200740e092e7032a0bdc6af41b3804630f40c380c70679008e01180c7880a0202011c2bb0cea008c43d83368047008c0c382bb0caa020420381ad068e223c135828b1af60d9a011c2bb0cea19540d9837d06f60f2438e87210e361abc35486b1103a27342058f71003a008c0438ed504ed008e00e802700460de4582828b03ee121463582f70b5250cc063887510ee0b8c43942bb891e1a7435482bb094f4a4c19b42bb891e180415686b10576129c19d89cc894f214415644a3811207da247c187091e020420382ae891f061c19ec081080e0cf21b4c37d06ee14ba1aec26b0cf60cda19ed3870a3d0cee1458364866f194c31b8de486370c841b542f79116229c437889885cb0074194809525cd0b3e42a885904b2218215dc29f052a27320cbc295032d0ace14588a0855f213c47e884911f10ab60d68745030d072e1b680ec83670df41bd8870833302149a4414fa3da3d549fd40818396014c0d981990102053c391884d01d9053e0cc814f1181020645688c1119a02040a7c8c9063623041bc8457117a4f041ae40818dfe061c39688cb01020b8417d82f905d2224444e88a9223621e412681fd1129020637f81870e5a232c0408839101a19bc014801d0046009c34d88bd02ee05e40a780d5108d02069bf8081096a12dc435868b117d06ce0cc83c903660ab41a387211e36102c029886305550ab60d98199118223340e58733030e1bdc9c388c8839706641e4840a8367) (ReplayFast.packedGroup 6 0x2d341758b4285fb54cc17e8b4b0e221bfc5ef4b4b85fa54cc5ba86f716e10c4633d83110d812d165ab8ba10df22e925a0c3d308e611c459fd3130b5516be2bc82210b5d2cf65d08ba50dda2e8a59dcf6d167319447984b27879638a22c3c12b0b0d228611088a0835b11bc0d6441b84d6106a0decf43037929761f68a5c8df71c1c37d4a3b8e1228ea1e0c65507811736a8485cc86bb19641ae458987a61622251c2c109452c26a8d8b08894b0ae425240c188ee0302323c30b2a5d0076323801c93a716d44e9464d8082193258bc0531cc12c46a40932e9617141c64c4b09a67e318a317c08f0c5d17461e685d0960f183422240c181824672582c60b0c321b02574c293054607da572cb7f1cde2e8251fca11147e22565c88b530df22842124c249112a2a6a00cc0cf00312b7600c8bba88371a1420d862495b72e545c986ed17212aae583893894e729cc6f581491c6d29ce0a6814b1b79297621f92f093df2f244f78bca84a72d9458682531581296623b8c7c837b20647a781bc94430c2c98448f795b61bc43818adc8e2720649df90028e1f1c3c3898a310e2227ea389c71311ed1c3e5108a1f0e1e27e2332c8190cca06f2524cbcd17961bcc5b24a3f8dee4cd24f7c6ed17990b8e5788ae905c62bf24f2c9fb13de0b8c4f249db92123fb44fe49cf87de14c4a0a49a3934627ec4d8824d13b5268e4d18251049e269a4d1c9a304b2273a515ca2b147e2f3c3878b68947f1c24383870116cd1bee38986fb16f528ee377870716d528de56d8b97158527ce1a982ba85eb0bd417cc9f31ad22f3c3798b6685eb0bd411e412381764f4c09142ef85d24f6c5a742e985d20be41778b4885d32cec1748b3e946b2dc42aa8b6e8bbb3bcc812453186a60d3c2ee43c18c823dca17ed5331ec22f2437c8b6485f728d457283c116820bac5a541c99c4614c46e881c90e022de217aca3705f62d1417a8b6885f70bf417d8b3e946f2ba458882f915f928d61ab8b3d15c9289e05d80411d4203a21e7d47f079d286e1ac937a942b00ec9a149e986a6493a456c8ad27a502767878f0d0139274601991f2939b1dc43b787691e1e3e7a4e5c42b13d126de01a88be936702544c949a186d62932489c6390cd1228e11988a2876f099c7b483b703e707cc148844291d723ac65748ffa796232c3728c80839b07340f948fd88ea068a2c3c3dd009a161a47dc03d2a3e549403b869891f300cc8fa48f78e1a27f219dc295067517ee0d1847310e217ec2918529147520b60808446845320b4114417f86be13d40bf45878292161a47ad1e302f523ce1af84f516c90c0e138830291db4f2c47648f1888223be20b83d491db4f1c240860d0a6923ae83181e5194523a60f981ca91cf02f405d848091cb021c40d48e38cea1c7c36048e18eea1e5a182c1eb025e0d6418248df845a23221e4c68b07921b02198c2c10661237632e88db979210145d045618ac2286a46cd1c707a905ae0b581691535235e27981071299032e0c580410452521c0e0872b0196033c44e47fb8082039c3fd889c91ab418c55b48cf919e32e2469c6d709fa137a468c28b052e07dca5a48cf842e32ea466c03123ce0e12465c29b104e3e12464c52b1e51231e3e68af4918b02f401548c3831218aa455c18b1155230616d923127a9173688c84310852454429585cc917f02ec015487b9bc2206a319d21f085e46aa169c147029221ea13cc42d0f9a28da11cc4712625040e11593ac817309fc02081890afe08747628279263a4c6416982390c6642bc05c80f50202040a438c5fb10e122f62bf83f7256104b6235812c8033006496948998aee226245dc1d7160922e620b8440916f458c91848b58af20894986424386a6090a088c11123d522ce23983d48e731ce40b248b1a9221ea2457c0bb01cd22b635485aa824b015c12240c381860492455c57b0a250fce23783f31f9240f2454c233043e3eec7f0941b1ed5229e170835906d62a52452d1430ead158e407856291470b340ce48a18312129a44fcff11ba5222628b8888913b51c4902489b8d2e527c846489988f20f5244bcfe5197522561238b1e9123059c230488f84564d1a446c57f2609222e33894e29113108c1c0488788f653c2441c12f269d22068d88cda90ff0fdc350487da1fe369a43dcfd51ab121e623a863a90ef15e411293ac90eb11d4350487387e611bc7e486810afa04fc555923690e315cc88f486f88de1a82435c57f0d0121a6213842f2059219e10b8a808e5f0a3c397486388de0fd41ea4861a1fe369242fce1d026e395a42dcfe508c92166234920b2971215687f8ce890a732dc09b8cba909f04dc670484d8d2e3f5a425c41f280d21261f992891f91211e26f93c909b120fe7df82352a190e7e976839f107d21161ac9440907315e4796482190423b7a41ac35912251e9609787a51d1120a6097955a904704bc0958cce9043051c0a4922f1c9120760489218901f0fcc336480d81b607023f9d0a30d41007600e8b6280ab007402a47f1803a325a3e9c01d22511f3600e8a348f3700745844791803a28523c7c01d164d16f600e85bc8e7f0074755473b803a26ca39cc01d21cd18ce00e86328e5f00749314101803a0402396c01d0e75073600e81cc81eb007407a472b803a3aba394c01d2331068e00e81a2875300741d44725803a)) (q (ReplayFast.packedGroup 6 0x53d4286828f0536074c639862b250901de03b8ff7027600dc23783e709f2473c50880891e4e36546c08b25042a40bc0df407780ee3fdc09dc0cd1b2a364c6c08d910c5e2c942368eb702763542066cf271ef2369203bc5b50c0613fc029803708de0f9c36a8a111e4e36546c08189205e1cec59282151d6e06fc5078077233e2cd40669338964b15c48558f4100023c944004a119b5a28446c941bf8312400c9d381be943b1a24a5946d589fe0f9c2378fc90776424c158842521861b547bd84d893a719744e9415182a202d23c2c0131e4e358a327c1491aa901be017806e8bf336547bc8da682a3054469b8d430bda07942fc8d450f0a3fdc9968d3b0a76193a3c2cd4303ca17b42da8d3d0a7e1e1469d851b193228a46a04785982230341dd82b12302149c2908e89084a100436845f99fee50d469d40ef81de0ac2169c1e50bda08643c280010bf105462da8f9d05a600d40a886c51b2505462da82d3006a0544362c3e520224cb41dc93331ee505467ce82d30bda08d46b181e5164a31c431d86c508ea36446a8815f029a054450e8a6a98e30f9c1ff840118e23642592c089080a101c1fd8ac10d8a13bc6c84a1d8c023662327c03314390b4e7fb8f9d0b6a3e7c1f2932d00b20ee4999853b136e0b4c0098d871b5a355c0a48a2685a726dc1b785b50bda08d47d281e51f421daca1a8aa9164a0b4c3278a689f4336247d08d4e9f4b35ac6a58fa18ae246fa7cfcd631b0250d46ca478583ca08d42f682190f093e767fb8f991f3e3c9c7bc8f9c9f3f3c9c00994351b593e765148da49f333c9c6c34f9588ea399a7c7c4f916693dfe6d290891b4d0d2e8688107069501ce039875e9efb13e484885bd1669388e2f48e229ef73e5c07f8ec68ffb1ff426d4f79a93a3efa508c5e90ae208d42e0c04d0b823efa44ac9bf1ac11a7e9598a110dfe225220ec6af255d0fb61f2848b007e06541da92f90c8a196499984250202110c27c83ed239e165c20e850900a6180c9ab90c318e61b5434f81391d8e20dc58986690e813dce9d983a89ee334a44df8e1096cf1b2c5b3415189da05427afd02d17a91e162fc825d001e3d7c3c24f6ba122109c0d643ed87da11bc1ea47fd91261362037c65d00dd0e1e28d81e50ffa0e1a754cd3f1b3a367c7548d8e9ecb36247548d3a945311bc1f3863a8ad34cf48b08d4083cf0ac41dd9181272628a2037c1e70a3201bc2b4856c9e2b4fa4611424984923c527b0c14729853d7e3bd8c6688c3108c230480b8266202a7aac21b1a7109e60a08278833f067c7a84f4daa623bdc98f4ec59d8a0d7279dc15b0476402a799c04322093bd626f84dd08ee3bd2798ccf90a323382796ccbb046a33f277ac4791de93cae0fa8e5a9e2b3c545714f23802e4142338cfe91f4619c21bec43106fa06449e94f2188f60f5278ad1a515f93c4636b90150bb20f4c1d290ec978f0fc45e34f079aea085c6b243efa6ae0fbc2bf86a10312087c9dc85889e0341c467a4063844e018a43bc22510ee08dc88a40638af20084031821122de4e8277ed3091eda18ec1a4912c9047208c67a812919a93bee233846b07aa0fb46694eef885e1e6a68bc80f1dde27b25d0cba11a2e257242ed39f086e21720f7c2a103dd3bd67cb8af493db2bd4861843113da48c2723c60b1efd047e7d6844308fa047a5b7c14d1c8d1a160219037292e2dbc07446838d061a12778c19104193bbe2148e849ddb446429592ca8d0b1a141ea4a27a19a3e9407c480b84fe289a3c5c5e92a9208d4405878b20e10f1628e91ed24ea1ecc1e29400865b04bc275832c907f17a441f4ee786820d149ca4ed788f6407276ac1e50a32502a196c14d065a5152762c3ed0cd93af620884aa9d6f3fd46b94eb5a2ae2f640714eafa89e3eb4865415182a2456a756ca590fa53aae7df8423241d3aa611a90889d4f3e5c1c489569d4b493c17e4ea18d860b6c35e4e959eda3a4e328935e9d13508c7e14e7d951646326dec3731b7939de2bf92b51fd539be21b9393170d2cee59d912e9cd73744a8c47658f821d949484e67826a386a732c71b0f5139860188e929cbb00048a24e5ba0c62ab272cc23f28d61ea239cc7391fa9391e0a58cb69c6313bc714413b88ea04ec7ea8e8f276a4ff239cc475008204d474787389c5b17cc1314e2987c211b409489cd282d388e2b8814e9c373d74747942f02c9019614c829700ca1a623b6c12b28a61db49f04bbb875631745dd462f86e218bca2a4de5859a4fca6e8c747068e1cf26dec62f1f7d33ee2f98cfa872f10b41cb4d7b9b9a1464700489b998a146465c4671a8de19c444d4c6783ca14646334d69a5c651cc8054d1788aa2e1a642c1e51a2123ae83188ea918f3eb464280e8881f18342074397872e4bb429290a3007e04fc7a49133118d33ee28c92a899df05349f74c99a496458264bc10709de1182642cf6901c131f69ae93a898e313bc5c749eda05227b2636cebd0a323992631c69700c131860a49416978f080c0fe942d07a92f0e21784270f212eee7d69474972f109481648e1809604bc1ac88e121ad2e0699983a88c5f1d943174b6f8a564f325b3c6eb179a1b9c7bb8b668623190c1884b67a4d228aa51dca3b221a2da25b1ca1319092d3ea2686e10cfe0f525a5c36b106a2d920a8d35d02a12aae54f8f5f15b124de49b8aaa85d7) (q (ReplayFast.packedGroup 6 0x551c73f4073820e026403985cd0696012400980eb045a23ec64c8397080e322c77645cd80e6041c04c80370696434402487611fde220c0098c2f0b9a35e2443c3e7110d01ce2da809919a601cc1cb8235069643443b1878919320ab47709071107a3a5a64cd0d1020e1d847f7834b07c654ac441883d1931338e1fe86248f370f9c3cd4cd380ce326e04c80b4993346c47154c918132320e241876498ff0ed421c895c90f30f941da819525f2284c9998393020210443228878836731fc7688c83036531fe1f28a1327a63d7a59dd3b51d69215642a8ce4967311f423f9313247925768619092821b0a94149810c90f340b464d48598e56257420289708e57178c20394948b7f377411e40a39e1a4c8c051456987ce21e2294ca8b0b7d0ff61f3866c811f0dcc047885886930f9ca9e42a38256052485f9406837720743ae9222819f01042bc822126123db40c48b3b06922ce429185290ad20914a1081bb05420a8c14781d90e561ca445f80bd019e106c45083fd25152b9e5738d2498e32b9c6564c5d9b023d946c34493aa921a5c2494bbd8af219b47908b24973f0f9c7be438780660e1a5c0c2191da907fe09881fe964f0f648da43678c360d9a3e7cf470f9d2c961108f02950f0f4c593499b8c1e266a3a0c3e92419184650990b685eb1d0417a40cb8c26032a1b3c61106cd10ce1fa84328a0717b428148b7916e2bb24dfc68b0d79266e303860d0c1210c457a495b869a3d0c576490f9036242e6f080e68dc33ddc370867f0955228e1f283b900b24e923f2c033084636943f285ed265a14ec1c3487b8f9e21ec07143fd87fa0f52260c3e5076a4ccc0ca804307221044260401584321f6a004c0090029226e2058b930d163e2435e8641071d20ee2938431206d20be29f915d173e11544ad47e59b22441c6c241139b32457c6d540a39e1e3c3405188a302251f3e40c834d01c91e0e48784071215096e1ac821704b51d9604f8036898304042214049805e01240f19134813f408404f440d8bda15c410d8f5687db3bf420088a0817f0d640a48129017e03e21cbc03d0b6a02cc26083ed00ca08d43b290d10ec61e241cb935718fe3a3420695471da50e5e868875f0f763f9c09f8fb3085a0fec8488c91072d1d969ab8c0119f23444206883f1a51130605985b507da17b411a83e326ae3c9c1a58bf9081a50246898cd319e6086c0a48e78813f027c26080b30eca004c6f6943526063dc23b2c4c1016607d43c185ed03ca48cc113836f257e1d923c1c4c1016632e46e4810720c617b403887510eae1eb43c48f3f1ba61e0c8b58dc68f070d64a218262898316d47fb84c10026331401783ed1bf24354704846f09f2512a260c5b51fee0fb401f84c10bda07943c181071e3e01c43ab92bd0f123acc6ec47838bda00fc65f853f257a32ec467835904c61e0c3c387b70fca45842b38cc3113611bc1f394f1198d13067fb85b519720fb408390631b9601c487993d8813f027c05984c100264c0c4df8d051a52289c711814d0292107c6918cd909f248ea260c09f260607d41b784c105a617b40f280731a0e146c3b2caa9080e2b2a260c07319c633b4a218b2480e7041c831807321a1027e98180b3007e16d41f684c10026027c68887cf1da5027e00989bf0026013411a83e31a5208642f4883f257a3b2404f44c189820b4c79389bf1a25130691982151e4e20ec672403780ee34fc260882f220616d46ce899b1b3605343b28d8f07ca204c6c18e61195600dc508c3b9141f40445c0932c8ecb1d9499e499b80ee367469f84c1105e440c2da8f270bda363c4cd834b1955266e1dc932d25ee3a4c6d18b2909ee4d8a327c0490c9d20be03b8d9f098234fc2da8d9d1d5220bc4cd8812905f16d46c1882f19562c949968215043606247a68d74933730942da8045032a0ed497c86c52125130603b8d3f07c63594507899b1b360534a2a84ef0ebe1d843dd87eb0af226fc7f38cab1b1e40445ea843508ce13024cdcd3f1b3a08d46b283e303ca3c9c2f68d8f0af240246a9814901f2485c3b182151e0e1e24130835f1336368a507cd651b3e0b4c6ce487988f618ea0a8cad31b3501de0a8807701691c5e27785ed0e2d21862028ba4841311d439c82092345204e1f283b5212601140ca92f90a4a104422186d58542152c62e46c58a4a3b12327d0fd21a117966cc90d51b5515a631e8f67200514364308d92883320b440d43f981ea0432077cb29150e096458d40cd89fe4d4a03bc0370b6a01dc06686c51a8617b42da8d3d0a7e28a46a08569086e1ef43f583951a6a0624110857908ea20b4a7983d5177a0fe48ae40cd982216d40668d450ae2350c2f685b51a7a14fc0778d410ad210dc3dc87bf03ce3e8c4098f651e82179428b8247193103be6a28c11181a11bc1f384f901de40bc7b290ef1eaa05045e18334819b404499680590772106203bc0370b6a01dc808932d0a7203341d4413b829a193a066c3b907ca284c02c932d202216d421c813a80ef01dc28686d5019a364c6c885ed029a515427787630fda21e427f8d990e2f0d7c32e86cb0e2d21e65388b8f02be0fec43c46d58bc618040668d931b223664a2a84ef06be197436587630fda1c5a286ca2900ef00dc2da807707ca404499680590772284c20cc53900560ea420c813b89f211bc29c86170e76) (ReplayFast.packedGroup 6 0x22d40ea8ea280ef015c07c84f3011e108c0d7848321060f8c11a80771aaa0f9c2da80990af2033c1ea8d4b08ce23e207cc05709e616d404c8579019e0d2c07c82a31ef20cb40f682f71ae50a8e02b8579069603e4047837f0fca359a07cc08f009232941968c7081470524235940701461f6203bc14d1d62470c05040578132320c03b80570092193c07c80b300ed03e603b8057009213cc0478423035e336c09b80770076015c02484f3011e108c0d78cdb0262025c232832d15ce01e623d83e705a6204203bc09900ee026401b8057011e13cc21181af1ab20a8c07c8057011e0dfc04c80bb00f2119413f880b02664f5416d93fd04f611ec23e8b01242618549b886250212190415382d5272217e6895832a80f313cc01a8057046a16d404c82e106b20cb46d38c31186618840c489b700f22c8c58d84fd06d50a8e279808f084606bc02b8d5901f2015c1518465026602ec04780f9006a015c1bf926d08f611f475a8ef3202217e2151c4f3006a015c11a85b501320b841ac832d04624a6c9bd82a32a2230cc6d38d590c4302ec6bb824505421cba151cae3080a2b8207cc057009232c202bc09919060a8c02b808f009202cc2f482350b82289c07c8ce70ec620f43c48f008b83051c0a4814d19aa48bc68c42a380ae023c2b8804907c613cc21182a31c461e2c05985c1107a46c466745c1909e333202bc09900ee015a092c125080a10245bf41259766101c5be4057813200dc092808f0ae20f8c27984230f160a8c71180571a9a352c1cbc5b525d2508477b8d57265a3c9c6a84057811e0e5c2118e23024a00d41bf805702661704405827f08ce11ec4638dbd202236422e0d4bb1acd015e04783970846388c3c585e90ae208d40308d5f08f60f9c05d85b5013235dc4b681891ae626dc2e0805700f210241228b28872f11a43174125813200dc047857100920f8c2798423054632840248125011e108c71193670092328a169c20307a9044e31090dc811f012404c808f02260b4c1cb809f0d890e5e0478113136a0b4c8b582350092120c279956d016633c4668835901350b4e2da876503660b4c1cb80b300921ce23b2c0b3107645ac01d80490b6a02641ae80650eca1e161f388990af22c44269834928a11d960248c011e4e2fe21aec3e7113200ec24583b525f20654295852125ee0d740fa86c700a62ffc30b8aea85a745ac2da81b3016613cc02482d3065a07b421b8cf283670f941da8195142633ac0394113822606ca39ccd0d1e4e346a169c0491a463c9c6874113811e044c27982350b6a326c01a8f991b024cb41dc90110af214e41d4900925ee36346a7835f26f507b61f1814d18fa5152089c5b50132033c41d823507c616d464d918105620eec290842903da4ca416985ed1e4e1e146108c2303ca454491883fd1b224e4c0a69455065a485c3b18d73042a1fb435292af0e2e044a169c5b5193607b415891810a420b4c6bc8c2f185a364c9188fbf05b61d846ab87eb072a0ff46d242d399360cb46178c2d240e36920f6c2b108520eec8c083e5265a0cf4509861700f9023e024808f05a64d940f682d3011e012464886c5816634020f6c2d3011e01243c580b3007607b467842d3811e08d402482d3107a408405986c51a3a11942798359025e026c44046c58166408441e823500920f8c2da85e90d8a33d41ac883f04364d6468681470292204c9178cd48d8b1e2c41e803b009216d45fa8cf91e4e33cc326c48b25f20654362881285a7023c0248c910c9a0b4c327c0b31a390b4e04780b3011e1934648804919ce0b4c68d464d81660124279864d007608d42da8c031a523c9c68988791fca336c50d84648c9b02cc3c58fe519c20b4c67c41b3813200da047c08f009216d404c8ca71b1217a462e83e5265a0ee402c93330a7626dc7d0408f813200dc021808f133619341dd91810a4a0ac420f8429036613cc2da80990312047410e94210b0654448b890c30ade0f8c1518c14836713cc11a864f08ca0d64196937b0e723c9c61881b31ab11ce664a8ee91926338a327c4f307c616d42b8878b054635e46a68c191e4e21e46b9464d811e120c024864f017b010c9b3821d28424ba42c188d10d9e2ba429290c309c248c405e864c8c9f32c4092c78b1949023e0218c9b23023d8c1dd87c51df20ac486e850b024a107c0478dad1e4e3652047c4f3046a0f8c2b882a30f0a0b4c6c98d57011e52ec7bf41258b6a0264118820d27a239cc09288be835f0524a0391c301f1047605d813305ae484c0d782a5053e04721cbc0990ec9033e2bc8221019e06248b883e7263e2ef21a5c3e71e410b9e9eb8fd5234602ec09a82dd1ed60b9a024c64f009103ae0c491a3026a210c39c40bf87ce2262039c03f09160f941da92f9032a4ccc214810100fa110a024c3e3020e01cc44a90d10ec23fbc075804922d208b405f81072a56220c1cb404981d643443b08fef020e012444a80731922398c441916b1cad03ae86887630f122254039885f01d6217c86887630f1208d444a8073020e0f8ca95883d23620d2a42fc1070092225403983e31cd23244731878b2a56217a44ac073020e026401b889521a21d7c3b08fa71fde01c444181e10b9b50846b840bfa2d6285409f8e7f017e38d21cbd16b142a3892075c235107a4084075434b9c4a551c71c40eb9d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c43bc8d5e8c9f35946c191d51b39015605c83e910fa0154658873b0c9e367c6d387199f5e3652327c73b017211940f6871910aa369a318c14d273a1dbc990405581720fa443e80550172026405a8ff723020ac420f84291d3206240ea87630bbe11fc3278faf0c611d8e6cd84ef029a1fac3b18e291ae91fae0a6846708fe26dc023917f0ec21fac7c9863080ab02e41f4805510fb087c0c48ff10d4204c42c44855829238c202ac0551935143610d8ca480ab010405c809910fa1cec42a88f5024e062402a929709e6170c286896d0a2e053463192f491eb21f439d885509060fa405d886e90fb1cec0a881ed10ab143404c815f017217cc42a83e9027625b427784f700c236446d583590bfe2eb41198e768c4302e4310486f80821a8475a80752169215610d8eb70f8b43fc030473ba7ee40420d4c3590d2e04bc4de89c903522702310d499106a0dac57b40b98b8202e217bc12105ed17e6673812110a9170609e93248a8f151c71c443d9a3a3ae47308edc84f709ec70e8e3723f638ca13dce6123fe38820dbc1e5148d05fe2e08d1b19ce146452340b9813202d413d82b1083e0eec0db87c5087a02e46ac8d95029204ac23583dd1f5e27346d3817f2a8a36d205cc4f30bbe551405c8149070e501c6cc8e8b0fb102e66098c151aae35742f980b906be1a3c5c08d4a8bbf13cc09d85df0256501c3ec8f0f1f6247ac6c845df9aa23ebc6aa443d84f60eec1f488f51df109ee13d81b7087a13cc17080490bf218846a78d891b0e36040a483870be6161c6c685df0bfe1b5c27e8bcc8c430fa40e28c131ab2355c60a8d510a2e22242bf80b90f661eac6a5880926e6086487085ff1ab917e6445813b23d2170a298c13305ae14c49c8443da97609ec0db85c3087a21f46ca45c39b0a3ebc6c0443d8a1a04cc05d803509e6120c04c84230c424dc493682d7023a3ad49c882830c8204242fc427b813206dc241815707720fa45099011265a09ec437438782564cc47c0817e84f714ec2798387029247a413d843d1b1217cc13984cb171e170c39d4387982635646a78d57084617cc1c380b91a9523d650994f9017121be04c81b70906055c1dc815f027610f62798a67081229ac13d85f31ab247a46c4427b9aae47a46c341578772099c1f48a13202202ec099921304f6202c21e82a702ae3f3a0dbc099036e02d20dccd1921fe34320dbc1b91fee367c43781b90f8a06da3b1c8fb1c8906de1dd8ff71aa6309c6128d8f218a1d8c3b087890fd60e546cd95451b460d7c2fa80b9036e35944ef8d9c90df06e40eac04321b207523e2c0990d3604cc90981d50562460432280bb04f619a421483bb00860fa422093670f8a43743098c650a0e42bc03a895708123e123f9c2b123021914613865f2186366c77c8ad2837302640dc80b48a8f39347308cda8373151c6cf814103da1fcc0dc47199c9a43fc72041b99ab2365487f90c51b4e1d8c7c781b90fda36b43448db506be13dc2fb93850e31151e437854711ea360c6a98c27184a363c862875d0f5a3cdc05c8d6491f743fc71f48f58a8e21bc99690110772195c47a8c251b06354c6ce81490a2e15fc05c836f14d209cc39d48f58a8e21bc04c815f0772366c09d8d9d09de299c2f988fa8a8f21bca5d8133017609ec04c9213087a0542298c133017615fc9368531167510f601a932d2022195c2a3843d08860a9c23e8e8e90df0fa40a081ed0fe623d443784ef0132057c6aa814909ee13bc6d5850d0bfe52642f98087133a05d448e48f590d61fcc04c81ed02be23d40a4896d8a1a17cc47c8a6711f7102453548f9880a101c53848f583da1fcc44548958882536ca67488b9aaa43fc6a84881933210144ca47f3828200d41f4932d20220ee432b85430fe63e3c21c91cf00a61a9a3f9c141118e33ac14187f290f3041c3b348759fd21a5c445859290bf17cc5c0484fa18a1d7c3b087bb1fde23d4a0b484b90962772421c77502f520fe0968f8118c1202e01a8109285e1f968ab93e68f172814533816916a5177602c80bb006a11f475a80870bb91d960749497271106e623784fb037105ce48d8a6102e6266239cc69b066d1cbe27c846f206a3b1a362c14d086e2942327cc291856430a318cc211846430a317c359281918862f981248c2b13e4439461180620524a6343e3a1fe365a1cbc4f714550d9e4d686a6865b131435042f787d200fc24583b514264be4207864521ba40ac9e38507026218447798bba80df17c403741d583aa3be2173c57d0af648c482842dba30a47aa16ac9bf17b90b4e34b868f0b7d0a8e27980491b5232cc0a6846923c20e7421a81951b2d08d6216833483db0fa443a41d5856210a41dd918100720fa480880591426345c7798fad0c620232040c5ff0dae0202051c99b07d20ed49cd8367142610a44f6408f80860b9a03bc3fd2461015e63f81948093023c02b807722d601241f185b50132089c9198235019e02cc67a8ce70b820d6410b93590bda346a047c08f084613cc0ea805700ee45ac02483e30b6a02642bc822722ce049c05180b3019e333c666832d0066335c7558efb23e9075602b89b500ef026403b8036835f4e84739935e80ef13cc0478423035e07540248ca100ee0e5c6a580331d563544996853b1aae17b41c341d580ae01dc2da809901f304cc2bc822505ae) (ReplayFast.packedGroup 6 0x4f5c0bf8151009202e40af81410d660d8c27f92ab095e10bc23986691cd6101c6d484ef14cd05fe0a083351f1e109c359827b02fe02d213dc46f09f20f9c3fe872f227e3e5a0bfc4f91f1e1acc301863482a34f5c02a80490132057c05c815106be05fa0dcc10502f205ca0bfc1411b5236dc27784ff02e602d4043878a82a3057c6d98da909de298427f84091b6e17d453140b9829205347274055813202e402a815102fe13241b584fd0dae17fc4288ee71ffe0d9414782b9058a1cf40dc880f154106e682f87fb03534a6c118893682ff07b40dc41518352041c0338055017202640bf883502a21a6c226880f0d8609ec17484f716d2253416984650d1e389c0a48a61106e20ca174c835020e019c11e82d309e6392c0a4812902f63b94637877285a72da44a692dd20fa2d2417482f301a627e213dc0b90352026402a806702fe054434d844d101e10143618835020e0b4c826827b0bea1192169c0b90352026402a806702fe054434d844d101e10143618835020e12d42df827b96b6252c96e907d168e0bc4179908725ad05fe0bf80b48353015405c83e90132054434d84c9087a42a41e288350d8602cc41181a905a627e45b4809504f63d449e191bd1e663d0c06f89570b960bd213dc4070ffe09ec5a542d387d242a41e286c3007612d42028409278610c421482d30d8e072432a84cd0756019481442d38d8634c42df82d304363f32264c3e906d60aac58985ff0dae13f4aa284dd09be105ca6990ce887b0544059805501721a6c0bf8835089a1b0c0d4843d16d21ffc41a827b20962d2a21ec6c3106a1014264904d087a2d6a264cd0b1a42071466f43ab899a13242e783aa889b04fc5cf443d8bea11943498d1c85a734c41698d2084f717cc2fb8d3082ff00ec2ff84fd0ac604fca7f887282a3015405c809902fe02d47fb83bb02a106de0a2908313e905fe02a80b9013205fc04c80b500aa02e41f48099006a09ec0db836b0dae13f4aa280870d36051458984df09ba378475a41b784f6015405c83c5106a10f494d8231036d10f61e283e90d36051484187cf13fa21bc0c4801f1bc227dc4ed844d010e1b3450143c58bfe13f42b1427b90d601520dcc36b16261e9a0dbc69b028a420c4de41a989ee13cc690417f90d602d41dc8151aa8a20d434d814521064b5a089c40913f5015605c8055020e05440bf81a9036e044c1e281b91da23b7421e8e4c837306e405c805502a206a40db817f00c2086c13d41b9817206e40a8443d87ba54aa1e2c03b036e01840838131012e08540dc906304f601c476e87551fde220a13dc359020e418c03887570eaa1e247f78263110617cc76d41b987d221f2089c0b902a206a41f4887d022506de01d806707d23ecc216903b024204fc9198407080a43c42598f490f9a4254a25923708e24a2464090c3187a23520d4c05502fe06e413d80b900c20d640a8810707d221f403381f506de418c0d481b684f7019c75f906f087906e605c817f00c20d640a88055020e019c04c813f24660cdc0af81b9078a087c13d81490a3b04a44c9904512010f1608380671d7e3b4430885468373054405c817f00c20d6402a810700ce0fbc0fa836f20c606dc0d48e751d7d06de54e9045125906a65458c6c82ff054401d8055020e019c05c84ef029a398474e91870ebe1d840938fa70f763fbca7f939f03020d6484b8e8302fe3a3417b80a3145d05fe0908e8c82a3334c02ac0b900aa05440bf80b3022606a40308d2519d2343c1ac821b1d32119c0db8d1909e604bc34b884d10ea1f843ae87a323d6431418081471bca335a0dbcfb3085a04fc20284b31a461a2442f41a980aa05440bf8113016602e40d481b91f5e33cc6778d1282274e6c245811305ed06a60a684ef016602642418fb3207604840f692330bf2101484a815f21fe3214522417f813202d405c805504624a6c0a88ff723020ac40ea8645083e10a40bf8da700c20fa46cd84f30bbe06a46148c2b205243ec1ea417f817205440ea82b127263fdc02a8231253605fc232871906b20f14765417f829a13bc05c815103aa0ac49c98ff700aa08c494d817f06b233bc71483c5036e38fa1e2c0990d8a10dc83c8afa836f02e402a81511fee0754158817f19de10a48c0823101323d8ca8887f282ff35d47d78d7282a3015405c8151016605fc0308d251a0633a410d82d1036e3462168c697025e108c1e241b79a4a340c674851d01320cdc0af8cd703ea0dbc6918149036d05fe02a8151016602e404c84ef029a05fc67684651a0e00cc7148cdb066e347409791d882ff0534277805502a202cc01d80b907d20264168852919de38a466a86a1017604c475a92dd20e63d641b7900f276a05fa294ccf119ea3384211821923da1eac787917f001e475467c42d1829a026419b815f03ea0dbc1688e2919a233646668517036d0b460fa8f311d92291a0a8c055193602e4118929b02a20b446d380b901321c646cf81ed02be1d8a168c0b902a21194118929b07d20ee43108d9f09e618c46d341518172193c168852902a233bc39d42d1817208c494d809903da057c3b18d671b0a04ec28e8a4f05a229523b1c4ef029a294c27f883513411cee87f8d728c9f00d405c823125360fa4996901107721884327852980c2366c279812f0a523612327c3a9030a193c677939d1af2)) (q (ReplayFast.packedGroup 6 0x7623a8055009a012404c8075079a02ec09a91a31faa00d474783e507ce399c4dc89e1276a109c15280fd01c2007403c87c51d2101e618693ac80eb11d431d804c80ab01544da804c80ab013402a8c9b0bfa54d48c083bb007201d405d852105160a5c24390d90a9a07345758c2c80ab01e4026857307d20f54233872500aa027404d804d0e4a15cc1f483d508ce01e402a847d009a027409784f305c20fa42fe85731b0a108c82787d90fba1ebc3ea83590142361480883b91b4a10d4221838108be0aac2af8b5681434dcc6c8409d825e13cc0a691870142027465340a1825e13cc1f480a10b8604261dc863081430534279809da09e02743ec4055809a15cc1f483d508ea1c9402a8d9b195639846c14055809a1c942b983e907aa119c23e847500f2366c0a68054813b0f842fe8f0f0f92028426182330d921d0202ac2e1009a17f402a9011077218d42218bd306b20aac52f4079809a26d4026809900f202d402180bb0bfa54d41dd807505160a5c243921321b2073409981cb18d5026e656906f1b0901e603c8c9a810b27642804079809a15cc1f483d508ea17f43928099006a026c042804d0ae60fa41ea87251f5e01e46b9847508ce0fa41dc939d0bba1f64093904f1ae102160268099010a010c05a857307d20f5423a85fd2a6a0eec03a828b052e121c86c88e9191102160428c9a813714c40304085809a15cc1f483d508ea35d403cc035009a15cc1f483d508ea1c942fe80990a6101d62b983e90bfa4a1c46c918080ab366c8f28d8e809b012402a804d00ea042403c810b013a021404d84f3023a395443c8d2e823b04bc2798049043620fc66e906f1106054471d409b896a0d640248d1f1c922084083812902f61dcc7d390971dc502161ac8049010a05fc08e8139107e026c72741a586b201247248821109e3b32085c0491d3638bc27980b310f233f203cc075007604c404b807900ea00ec0988097013a042c1ac810900aa012404c817f027207fc23381a51a5e026c77541a5809233bc4268d270fc61ddc441415190ea1dc209cc0491a3e026c76f410b821201d4026805500923a6c04e8cfd20de3a1c085806108f60d2c0988811040646da085c04920de3a1c7d791e11d2210d40ca410980ea0274084803b027e53fc7b541098212027403a804d00aa012404c815f0172042c1ac813f023a041c04d851d1c9d04760248cdd10aa349a085c04900aa042405c809d009a33f4717806109de11b4730839d1d0e0484748410980ea042409c94fb1ed5042603a8099066d02760598075813201d405a409b820e13bc0a68e9d2306060203ac04d00aa01d404d80491b6636846ad8d7d09e620fa04dc075009a015404d8ff708de0f9c0248db31ab635f46c581490252086c6d783d50ade3d0485588010002001404e409b80ea013402a80491ab635f442a8da8810b01242328e5510aa3baa03ac04d00aa012404280751b6636846be84f30d2e086c097809b0212125204dc12f06b21f843f187a30eee0c047b0932080eb021404c813500e902160268055009202146d9809b1b410216042804d013200d405d81351faa26e47ca80e113c203f48a5864904120fec0464085809a015402480851b6604142798d7d025e18bc084c41f08460ac46c5409b9afa33bc6d4408580aa012404c81091b4201ee09a89b900eb484c7b5404d8b82012402a8151023a026405a8da109e601ec6d98d5b02920e1c6db8085009a01d46cb91eb0eba3fa404d9407083e0ac203ac4fd0772299a026c04900aa054408e8075013202d46d08d5b08d60524279803500f616dc0858d9706e60f74026858723d604440dd82cd0eba02dc2b78fe91096083a085c04900aa054408e8075013202d46d08d5b006a0ee49968059011a3bdc8c081c51b1502160248d5b1b523ebc7d88d970fb20cf404d407580aa054408e8049013202d403a81a5020a012403d8da1010a0354158827b0ee2042c0be427b80923fa404dcd5b2372362a042c0850092026c085c1491ab5026e4cc898d0812267412782590136356a03ac099016a042403a805502a2047402485b702ba0d1408581a589e63682085c085020a012403d82d301aa0ac413d8da10846362a03dcda10256356a03ac099016a012402a815102fe047405c809902be041401a8109021601d409380c505b605f403d8233010e02141788309063e06941079511079a2d8c15383610a02294c1238a4485e308cc1bb8409066901ee3b78f0f01420f846d44075809201540a8817f023a02e404c815f00ea0214a10807b05ea0bc46d98d6d043228f45298a4d0812096452b42f1806a07ec0158fad05e101ee01a804902fe04141ab81810ede3c3c8f5807b118e40446cb42f586ee0b4c20482f5066b29841268a44823b04dc08e42f594b605a458f42d3934610244fc89d5049a26aa08ec1330176015404c82d324da0b5c1e9939105ea406c109811d0036455a17ac34f29960a8412242d3a976026416992dd02664ed49d142d380aa0b4ca5d8f6905e10b4ea5d813300aa026470d847d1de60bc213dc14704f60b6c1af82d3165a093455a42d389fa132c8088ed884f72a5c58e8b5f049e10245b0417f89de13cc76f4151a6a2015404c814102fe054413d8b51016a0b4c178d01105d301241f18da885a700d422188c700f6533a13dc09900aa) (ReplayFast.packedGroup 6 0x1347d9903b085a01ec09f9233080a16a4259407b809a28a4035807900fe01ea03cc0b3010a01ac026807f00f2012461b8c35240d02167fb806b80fe0074026809900d602148b581cd009202746848ebb0173041c2798766813b07140a480491a3e3a6c08392e502520d6442140998166021600e807f009201ac0428d8a80d70134514806a810b01246ad81c51b4101ae026801d00fe02148b5806b07a60f2c04c9167027e033c11388ed0b622a441e44085813202d403583cb00fe00d450882e880d7013403580850c76100441c4085809a027403ac4010c7501ae026806b0b2e10041ea406b810a013400e807f009202e404c815f013a02cc9cb83bd00ea102c08383d714ce01ac27780311d81027604c80b5010a01fc31a82e8810b01341ff863a80ff013404c85730bfa0fa4943807f013a03ac199808500860ed407c847708f22ed48e288390169021602685fd01fa20e404240fd809a03ac04e807f003a0264042916b0992203c1f4857307aa17248b583330bfa0ef407e8f8318bd03f6199857307d217f494386d70bae1d0c0dc83a700821a6452c40eb813a01342fe84f909fa03ac41d808522d6203c3608c5e81f30fa435040eb813a013427e84f909ca01fc1f485fd0ae6007404c808522d60f5440784cd0992131441c89bb0bfa1d0411988351f0649440e4822d212a5334299900f20c64dec66f409d80fe01342b983e90bfa4a1c00e8099010a00ec8b583d5013a237c1e781f5278e02dc19983b500ca477433f8f050902239c91884170d0a0254928886d090a2adc40d900f1d92034c27982e304aa0baa05bc3e90ae60f542fe9287079e4f1c41d916b016e47744718c5e816f15cc1f485fd250e0f3c28083d5273610a4240869d18bd027602683e90ae602141ea916b007617f400e9303013a3ca463485ab012a19e424088e708261d9204ec04d010a4c0c1f4857307aa45ac00e887d11d9021604c80b500ff02cc026808500fe46041dd80b701f20cca03fc099009a0074042814d013a00d44dd807f2106051405b80eb0666021c264883510f6276c7cb8de1101503ae04c804d003a0274042814d00fe02dc1f485fd0ae6054407585aa80ff013404c801d010a05344dd809d07d217f42b980b701fa0444640810b0666021c36e857307d217f494384d307aa01fc98994cd02f5042e02685730bfa0fa404280b701fa03ac08840fd809a007404e80850132053405b80350bfa15cc07e83330112021c43d810b299a3ca42d586b7064e387a085c22b28bd03f602680fd044a3ca207ec04d010a02dc07cc3e90bfa15cc075c4cd190102de1f485fd20220cb431a4085813a01341f485fd0ae6007404c815f010a420c0a280eb016e4604a9a82b1085203f464086d309021a8205bc04d013a026400e815f010a420c0a280b701d71404199808706d6059205bc5730bfa0fa405b80352a464a1c1ea93c723ba1b4c36c848111ce104ca4b80e901d642bc39485aa816f40447d6880b11de110a042c09d009a02dc1dd8085066502de02680b70222027408580f9021104462fe85731e520ca42d5410987d217f42b9810911fe08ac928410b8bfa15cc808932d0c6a150c28086b1255e16ac192822b299a4c5c9108534816f013404e8099003a057c01a83e90bfa15cc05b80f90a0226ec199808710f63d2c9b8939323ba092c0b2836902e605d40ff40f9803a01341f485fd0ae61ac495785ab0456042a05bc0350bfa15cc808932d077218d47d688c71016443c2a18501050609fc35882850b55027602685730d02013404e813b07d215cc07c804d003a02740a0813b111600d41f485fd0ae61abc27f92af223e526409c88cb010e3c1405b87271762243c24f86a0816f17f41f49499010e15cc88f86af09fe05240938035250e1d1c31e863907aa01fc2338471093e039c58780b720da0444119881f1b2104ee2fe8635093644c204ec035003a013404c815f013a04ec44a8209029209ec440899709ca114c1998087120109ee094873b00c1082600e804d013a04ec44540f981f20f5209dc09902be0ee4a4c836b106a04ec52f41ff9232246c228891e839b01247248e3b20de33720ddc8710d5e13fca4c8389096506e631f85070a6905ee26384d1103505961b489010372264a0a8cb05099a47720a6c4fd0dae04e435886a90ae617f405a86d709fa0fa431a91dd0992187c3a28669052220dc1d141398ae617f42d587430e7a0b1448940eb8d3a0fa42fe8573278e120420b901123ba1c7c43680ea823b40441d4932c821723b41ea41099902232c92740fd85620eec1db901081f311c4220847307d217f42b989bb014216ac24c849d01d7239419940a199021b94543829b104d02762fe8a16803b01344da801c8137012468a8faf1a4d023e0248e9b06b204e203ac0491a4e43fc68a401d80ea0134443801c80ab123c3e0401d80aa007403a808f00920a8c6d0408f80ea013404c809b2242023a04dc299052a05949ef407b809232cc6d48e9d0ebe1eec9cf81211b2d01e619e80491b4236a47d78d9680eb0154026801d0ad201246598d8b1cc236a200ec055003a0f941f382e8803b01342b4801d00aa01d4024817f1b420ba40848da880eb01540268049013203e46be401d813211d400e82e100ea02ec09a8fd5006a3a3c1f3807b13c24ed415280eb2299))) (q (q (ReplayFast.packedGroup 6 0x1d7428186e700162744327869b0ef900d62fe86dd0d8e26ec085401d806e1b9a006c0b50a620034028804f0efa120c23d88a322623a640ab86510cf200741688760801b14c432780351df219e48088435001a013a01ac0e30dce44c41dc80e30dce099c01a80592022105c77981f30119038e01a83b907ca16d45074051a02210e4298804f07720f9420586c513a219e47e1807d1df1013e1dc83e5265614ec1d580371f661b9c33c949900661b7436381e50a3617dc420402d8176002c3ae84e708d212d4241837f08161b14020802d0ec2013c7ae83d308fe11f475a8ef320221b640188a390d121a4c34b86c70ca2180459f404f805a1d8405d804100161d748658469096a102c4f0812f23ee1b6480882731d1e4f22016c04100161d742738469096a4ff413f88c720221b640188a390d124e8c81c93b706550036211846909ce00143be80bb00161d74241837f001a1ec43eb8f39192e118486d86d9020a049c80880350fca038a006c42300161d7425a921107061b640168033023a0624298400b8846139c234843d0ffe10dc41b800b070600047ee8e7b0f7a059c3eb8460801710dc1ec842309ce11a43d587b10f6e1f243eb8f391fba0e6c59384bf08be1184246800b001a013c028833f0cde189c15b90f506ea1e642828604906f11a472e9272800b04ac869800524e520ce34784f50bea23cc50f83231795132e26592da803b00747aa4829803a35ea411c01d119d208600e889e903f00744294815803a225a408c01d105100a600e8028901f007495f480d803a3152405c01d188d201e00e8c428fff007460747fd803a313a3fdc01d198d1fce00e8cc88fd7007470147d5803a36fa3e2c01d1bf51f0600e8dee8f77007462247a3803a37f23d0c01d1bc51e2e00e8dba8efb007469a4779803a37123b7c01d196d1d9e00e8db88ecb00746e04763803a314a3b0c01d1a711d7e00e8dda8ebb007469e4741803a32fa39dc01d1be91ca600e8cc08e4f007465d4725803a2fba38fc01d1b911c6600e8dc68e2b007465c4705803a30fa373c01d1a8d1b7600e8d428db3007464f46c7803a3522362c01d18211b0e00e8dc28d8300747004691803a381a33cc01d1a75194600e8d448c9f00746a04649803a383231ac01d1c0918c600e8dd88c5f00746ef4621803a375a30dc01d1be5184600e8df08bf3007465e45df803a37da2eec01d1985173e00e8dea8b8700746ff45bf803a382a2dbc01d1c1d165e00e8de68b0f007470b4581803a384a2b1c01d1989151e00e8e148a6700746f64531803a34da294c01d1ba9147600e8dd289a300746e544c9803a3732262c01d1c31130e00e8cca895f00746f4449b803a373a24ac01d1881123e00e8bec890b00746264479803a3162226c01d189510f600e8c0a8817007460643ef803a31421f1c01d18ad0f8601c925d0c722a64046417b843604bc0bd87a30f421f8440390c687bb007c00b80e0874308fc2bf83d9086e139c1fb84690f6e1f2459384bf028e1b2405685e1008e0e821ebc01d1c110f3600e8df88793145c3e543c5886e53b47ee43b78b6a12d42788b668757007469f43a9803a0ea405880b31a7d0ea600e8cc1015e32aa1c3c38707a90e9e3858b94837f06241d381bf102a1504105947d20f90e9e30c858127a10e8e0f28a74870f15441ae84d886c715e41a584d31e5e129a12dc1e304b50d8630d847906ba1a4426c435d88f219f41ea433da7b2365219ac1f511d62b1c9348f770dce2b0c562870515350cb66518ca90a0632ba192c60104dd0c7e2f793fe84df15e4112936e83b318042bc8f6d261208842d7865115221ac434e907d008209bc0ec430d8a2e528a182d02d1de21892181c3b5050b010c14291d6848b1b4c8ee41d99eda0624328802b03b20912180ca43154e05c454a42f58b062572178c01d1c210bae2f6840715810ba6aa48fb710990b8ea718fb72a910b6e10d82a685b3220c818921085af09fc021858325d2508410e852d0a4a2344574862524621c52169c1e3005e3e9c3be9200854f552434b83590546201c0f087a106063f82151c5e92a920d647dc41919d32092c0c88254850b10a41c8427b876a551212ac57f04a90646789819121b909561068fd304620b6416b90a484973a642bf8391071e006c7b1840f041a3f4ca4184808413086c71641ff8ae64a1c46c41b98afe17f493c8227250e47c40dc40698bfa01a20a8c36b106a05420e6c3590d2e217a0e2c63f1d4106e62fe8f291f0649420d9c6c306d620d411e868f0bea42145b441a5942e32920bfc36b0d8627fa0bdc3590d2e0c020a8c9b3149905261f485fd0ae603f209dc1fd1eea0cba09ccf59101904463208bd8821719742fb8ad481fb320446582ba81d71834a5440b990ba366204ed3850bee15b204dd231273502662b983e9007e17f494383b50916102c63b88d9016d023e2028ac0810b17fc2ed407f87d201ee41e887c80f304fc01d8615016653fa035c3ef0025013623a83d480931974536401d8092013400e807f00d601e403d808522d6023c25a8099013613cc43c916b107601246028c0706ba1e1204dd16b009232346478e9b00e604a40d240999c92337472983051c5d023e024916b036605fc047809b020e1d9c7278faf1c85021603d807900fe00740248d5b196602e46d0407b80d6) (ReplayFast.packedGroup 6 0x8640fa8a77155a079404a840913522a9c111817702ea2a548228924801f019c79581f505a6102453b80950f0e2a9c4d4817704c500360068001001e0ed41dd874109a2086428c82d3202d003e006800f0e3e02cc38a801d9e7e07aca24400f801a16141b780b303ea101c67d400d801e17a4009807720c6086401783b5079a00344528288801f158c1dd8076801b01b4006800b001e1c7c00e85c10e3100762f4800b043600b400e400f80161704a1a8621043217a400780b30bf101de2999435002501b6006800b0002004c044806d043200042f48077083e0ac400785628113002c04f86c080ef13cc171400f805e012c007400d8016000400680b30bd2158c81081070d8201c427987510ce201b62e0862e805b012c018800f86b24104036400d801600f411980010bd216d410f81891fe202cc8038127059a14cc0078515038609c4187800d009600c403687510f3e18bc093821b06b20bfa006cf2d04360d64006400f843e3fc409380b30b6a003c2e092331e5a0b6c1d4400f80962332006c2ff2002098a000c5e90ae216142da853f000242f462487bf04661d24006803d001e00b428a8077101622a410f81891fe202cc3678541200e070c8a3830f03a222fc0df4077807a0e642da821f0312544c7dd819f29e651f457488b6805b14fc2b885e90002312485e87bf0e921ee47d18567048e3c5a007c53f0bd243bc28b82470acd00362f4853f000242f43df87490a3e15c46248585001a203c38f8567048e43ba006c5e90a7e000485e87bf0e92147c3dc8fa3001a159c28a92ed0b8210b438c9549099100360f5801c800314fc1cc85e9008e000402590c1001a003c00ec0b30e29003e000800f03ca14643c08c66801b00f434c85e90b6a087c0c494f3005600342038405178a408427983a8801b087c581821b016617e439387252786105417a400b801601dc373802d0eba022433c80450dba06240068047009600ac36c8de123020ac41dd83e126520324417400d805a1d7400586dd003a194403b86e70a7e17a41ed83730ae200341d590bd18921ee41198fa3103a55243be94030ec10226016875d00ee1b9c00e8651001a0eac36e88892182509c3d5408780961f1c0019398805b01dc005802d0cf20ed48498525032a011497c840b1d8a204a016c01d0ca201dc373800d0756002c36e842311121ecc3d888091e720c3479e86890d2e08543b0802d0c9e09fc27994070efa11ec451813327fa52fc7ae402d803a194400683ab0dba01dc37388890f623ce43d5842306e215c400593e321b600b43be4077810e19e400e80b503aa021c33c86dd003a194405a85f305620eec046807709fa193c2ff8e6f0eb9020ea038f811ff900b6093802c80ef022403b8679003a194400683ab0d8e1a3c04684e50dba145c32e92f5024e04ac3e7877d173607145d34077803a194400683ab0d8e1a3c04684e507d2002c02286dd0be2256c32e80830a5a01dc1c8840305a901de363808d001a1404005801d07d2194436e85f107561a3c272895b0cba020c292840b0d8a01da046c01d010e19e4044928107d2194400683ab0d8e1a3c27a889a8113021c33c83bb0169021e00683ab003a194400586dd09e6222421187b11e72538ca038761111a1df2041caed2126020c201804f179d020e5e48bdd00b31a2c962404f8c8226fa01cc7df1111007600e86e707d2002c20586c5007217f40c4822126121a842d78b3924ae020a01cc01d0dce17f41f4800b08161b1401c822126121a84a5e868b1e522ce492b83170d6e06d429193130836104c07440398ae617f492881b10b5500762da80cf00150036241801d016a1b74005886b0c9e00342ff86c709da197401c8049880e10245c840398c7a3d3c7a38f43080e462a006c00d0eba21ac32784370dba0fa4005840b0d8a13bc027804900a200e402acb87080a2ee2028c441088e18341488668809f21ac32784ef001a1d7421b86dd0cba1b1ca4c84ff010e02240278bb912e24e4c22d8124809f1b7432e86c709fe00343ae886b0c9e10dc1f485f30aca194455c857311e10126435864f09de1b741f4800b08161b1446d80398be617dc32886c70ae61abc5a083d4806f17f49204035a7060d348cf400d90d61b74005864f21d61b641dc805903da52647e0877d02be1b1c0a5866b0091002e01b86e7001a1d7436e80350c9e10dc00586790a62079402782b107763f0c01c9393154a49741bc8b89170a19742ac86c70bfe2e1a027c6dd0a6200d4327800d0eba1b6402a939e806f00343ae86dd006a193c21b800b0cf214c42da853f03ce3c7c36c4035806a00343ae85310dba079402786e7006e14fc2f680510db249249ec86510f7e0c943a4856b0d8d0146006875d0dba1b9c2f6853f001619e420586c505620eec7e18645265255342798b8d173a0d248d0404f8a621b740f2800b0cf243ac36c83bb1f8655147a186c706be1974557833116b100d61f38035075600dc23786a10dcd00d63b0800b0cf202d41ac83bb1f8600d432892f70dba3d0c363836b0cba2d6201ac531039a1b72005c6dd06fe003429881e500160eac01b86e707d2013c2b985fd009a1df4028864f239e05341de808900690146006875d10ae285c3b0404f8a6200343ae865104323cdc8ea87ab0afe003c3db86811fba193a005c531001a)) (q (ReplayFast.packedGroup 6 0x18dc35e41d580ae119409787ea83a315e477e863b0b06040e11c8102839708fc2bf87a91eea1ab20e2c5b7015e36aa0e1c54d0bb106e60dc80010fe506fea0e8ca283770fac1e985d106ba138a0dcc0570ff506d665080af0edd06c61f585ff047e507473b41af8bda21620cfc3eb29e202241da82ed07d60f4c89b819da7d214847a286d50a96185c805829b11b20582044c3eb0bfa15cc0d19287011206741da92e30666105c0cf84810cfe1ea20cfc3b525c6105c1f584730e7e33ac506419d81120fac2fe8573250e068c0ce847308e204ec88f81bb238a049c5f88bf70fd22fea09dc1a30bfa05245438f290a1e04ec89e419d811201b46508cab195232b409587e88113068c233806d033a011c02f80a7065e1b246548cad09de02220cec5fd07d6067c0ff852b033a0a5c2438ceb17fe07d497181ca833f0fac2fe8573250e067c828869906fa068a0cfc1a3003608fc93e9080833b17f40ff838d0d3106562bc83490c024bdc9ee83b50d521e120c2c3eb162e12aa0b7c5ff2825055e3d4847b09aa22c209bc1370bf105463658aa2829b29649744137815e329a08ec36b063d042e83a8057016904261f5847b02aa234a080c43700a9038e1f58b4e816f28cc5b9935b1629026680681091e51025e94681a2812b0d7c1b6831e81130f641e2407586a20aea039c3f5113101b6057805780ae0fa42b983d500da1a04039406d80ea01b498185c280eb01b403a916b00c202cc2ee808905b2173a044c07500da015c05985dd22d601843fe88df0936026447085de80e7226403940758906015c1f488990ae60f54039d16b0371015e036805708f219241f183e722d626d43d08779025201cc3088c9d0c6a11ac02b91f7012d01ce02b916b0f420f9c44c83e308f20f3c90392d9060618d43f9852911c21e8a036c05700da022423c861107c601d48b592d900e61e8429487a311c2025a044c06d011212d44da916b0f7615cc1f483d50bfa4a1c98194bd11da20e2044c9b522d615cc1f483d50bfa4a1c25a83cf016602dc9e38333076a477433f88e7214a1a1409380890ede1fa43a040898ae60fa41ea84b5136a17f494383cf278e02cc05b8333076a477401d80650cfe0e7c0a488e722d64294342809524a21c8446f81f5011213ac067d06304a629f412b8a9a80db01b403a80cf01664c0c39440cf844e022625a89b522d617f41f4925124661a2c3af8359164a019c264808903c6033a03ac4b500ae18d4919916b066e04fc11680b30f42057c3bc85290fe60d64094814b03c6264c4e2898c80db015c03a916b0f4204bc036809781661fca03ac4eb00ea01b48b5857307d217f494384b5136a057c059848f16de1c9c1ac8227297a49444118a4d14a61cd40a84075a2d626d4408406d88d247da031c94b16a605bc52f4057936a018c11380b300ea015c300916b00da0dac0fa9063106a29d202bd16b044e20e428a805700ea018c25381850efe089c02b806d012e0404031409780ea15e493c8063044e02cc8b5806d260612143af84c906b2078c04b8601019e4abc354869d06c5033e3ea85c302be052c51e89c51499025e3af835906d607d453a4075844e01d48b5806d013e02263af8217099101b60c4806c80eb45ac03a408786be13d48318a9a80eb018c02b82d9044e01b400d8097024e018c071805680c7089c059916b142a01b40c48823044e02cc8b58a1524660ea401d806d03121c9c1ac809700ea0674043863b0502018a043c3e708024ef41ff85dd0c8e13ac57e4075844e02cc8b58a1500da06240c6872706b216d49d7806280db162403a84a680c7158c0fa871510460e8a02bc2270166015c2fc85630bda01b40598563091e1c948b592d910461c9c0fa871506b207942798a751502516453e4057844e00ec04b9233142a45ac05985b524f215e402b90f721f2418c0fa8063010e1c1438c876700e613443c288570935021e2f6822722d616d478f80870c62201c0394087842e2a042038a7680c745ac2da862f0d82004c3b1807311c20f3202bc533001a0d644058227142a45ac2da85ed03d6015c2cb8f1f0a7e1c7c4508e9503b2101c1b58b5480af00341138a1522d602cc2da83e5272e018c2c480570312101c38f81f510cd015e2bc9333035e0eba006c5c10c4100060068001005a022402b80872362040438f4087811200b4059808680af022401680b3010e022401680cf00ae040616c871880af00b4408805701c7516c3c5405780ae00b2067c089000200b438f80570c41022641e8088811b1a3c27a835f213d022609b8001005a02cc38f871528ba1d9a000c5c1005a02cc00080878e4e1c5402bc21b025e0a9a000c02d0b6a022438c862f000201842348087102618c2000c62f092a201c2da83fd00ae00043184089805a04bc10d82a720c60a8a03bca091e7d00b604f802c807b3e8c3d6943f143a0e0a016c0890752041c00684c9007a11342da8001212e1cec3a887ad1e7e1934257400d832600b400685e9002601dc10c8f510a2a0234831800e811b02cc2b1402d801a17a42c285b5000200b426880b303ea1c540f58f2b08122a9c046880f06de2aa2046c0b303ea0f949998585007e4f0c7a8819521ba04042848bd5011a26a424f84f3099102360bb8175152a3bfc492402d816600b2036c09f075100b62f4800d03ca) (ReplayFast.packedGroup 6 0x120c01d810f000a32d41af85f50d1e06540bf815702890656087803b196a1a3c1af84f3032a067c203840916a60c8c5c9419f832a043c01d8cb50d1e17d41af8131106610145ab832317450656087803b196a1a3c2fa835f09e604c41f38005032a20cc51989fb080a1a2c5a88eff270e4b145724195880e1024502417b8a2a08649748ca282af00ec005810f2636539c65282cd02f505460c4941d05be44f20a6c4351bc24bac023933a821f001401d8cb082070a4414e82a10f1e211a04ac65d009100ce2168136804f145c657400583720fac0028027007615e4110930902ba08dc93b8683029a48f488a8033064a107459294bd0232194c6008ae9143226ba019c14d0372009c7b6823b000a043c019810305263024603809517f905360138f6d000a043c019860102060a4c6048c0717fa0ad41af84f10d960bfa081c1b907d6009c9848683044249dc2bc815d029a0ea40818efc829b00cc01d8cad196a13c41af800519661b2c1ef802726120b340dc857902ba043c3b68ca1262a0464652836b025e2802087c0270066445c98440b789e21b2c0398861076d01ce2038bb68093012446d4027804e00ec65140338076009c65183e7007600cc5f58be70af22ef40a6815c80670f9c392848f0af22ef40a683d4804f00cc3008027007609bc6524033821e009c0c9803b0016329465a8cab02a201cc09884f503ea23ac1af80b7006610244d58a9b06120c8c2bc820f0b624a645d78a36806700ec65a835f016e32bc0028cb30bd626c454f8323006616ca0a8c03b196a043c6558cad09d2002c0028cb30d960fac5a78caf0bd6064c0fa88eb066a2b642018ab0821f00ec0028cb3004e00ec08786010349043e013803b194a089401d8027194a06e400283eb0af200ec65a835f032623ac0fa8863009a0f545a78cad036a1b2c278814b066a2a8c5258629092e0db456682b9258d00ce01d8cb5104a32ba013c03b0016001401d8be717d600cc09b82e1032607d4475821706b2009c656819506d629d417a80b6804f00ec6578cb30bda23ac0fa83eb096a067c654853f004e180465a8b4f06d60542013ca81153e2b44994854f27ba0a3c14d802680670b841f58193007600cc657851b021e32b400281f511d6085c65985ed02ae32a40e6860115962a042cf85a9178e13bc1ea8ad715262b0423382f309fe47d41d441cd807632cc6568cb5169e1b2c5428ad90b4a2b3a0abc5ed0a3614fc2b387f90fee1dec3db94e11e39043e01d8157024e04a40874157807632bc0028cb303260cb488587b10e464e5c79c948d075102de00280b702ae07341818d2709e2102420382da860702dc0028157039a00ec65686cb09e2002c1f58b4f05fe4d6c2048a2485ff10245b542db940a4d6c5a9416786d605144fc4157816e166c01d80b510c60d2c2038157044a05144fa40b7800a0b6c01d8167016a0bfc17a80b685b70b6c69685ed1a650bfe112883485eb049c17a813107510bd643185a11f1d02de01d816707ce0bd405a810b042a0014181846f10c600d41c3859f0b420bfc9f280b7166a46249ad8b6516da1c0c51a8d2c860700ec0b38157044a27ec2b4814485eb059c01d84f9075232bc65a85f70cba0d7c09882f505fd04c601d813100150bfe5b8935b14610bd67a9904c85b717bc2fb8d2a85ab1014142416782ce073601d8cb482cf00141af82d50fe6349c69583eb09de17dc5a7816703990b561af80050bde06e41f58b4f02ce13dc0e6d04d16c9059e7a9836b16a20c8477f84f713de1014572910f1741055e112836a81131a2c79a4005807602d40b3803b000a0fa42b985fd07aa055c05a4005839a06e4044813703460fa42fe8573250e00ec5f38cad09de001427f94992a5a21c447e85fb077a4fb484a81b511d6052c522827323a64a7455c892b2146115431c8ac2800b13bc01d8be708ce0fa42fe8573250e32ac2118005194211fc23e8325194a04bc8fa8837006632a46518cf7262622b20e6c5fd137600ec6578cad196a13bc2fb88dc837300ec05a4167856e068a0aec3eb07a9050e2bc84d2826300ec093812b021f3f4465040939f2e467a01dc0af01261ca401d876f025606e41f480570ff6043c09b842323721f743d791ed00f61c52087c0af03720fa403d80af01261ca402b87fb0e2a158c0e68814807702bc0878143015e024c39480570ff606e4393821b06b21a5c01d81310d3602ec2ee909d1fe61e920a1c2e1103d024e05781b9091e0b542028407028607b40b3868107a21e9c2bd823901fe05741a780931e22094a0b3c0af0bba13bc05781b905aa07b402b87fb02ce17cc2b141678bba057c5b788f8828702bc16a8407080a06e424780570ff6130c2fa835f09ee2d945a58b5102863bfc50f885902ce1ce430a815f11f10b5605781b900ae1feca4c84c30bea0d7c27b82d516a6158c7a98c7485ab102427c904d06d62d440a1912b1dfe282c535816710b10b4628b8136856f17f43d4823f13b208946bf819720f6008484042b1880a0baa153c6cf09c10a8e27e8405081231e42b0428183d609c6a24921084cf1014265426380ae002a129c6d70bfe20ac41885d90af637841e1423988de0f9c7e49091082231ca116c6bb1d79089e1e08746843f36546588d6b1d3e36ca0f9c0530e8d079e2088de11f2e0a6402d879c83b3)))) (q (q (q (ReplayFast.packedGroup 6 0x2aec2018ab88013002409382d70121002601d80051962009c6558035195a02440668cb3000632bc00480bd026d002601c8eb0800700ec0028cb11946086401a8cad07be17a42348caf11d614640048f170f96201400880032405033601d8027195600d465684eb000a32c4048941d1946086411f8015195e07d447585f30a32503c65a85ff19f62b041b78405049502460138091075200d4002803b196232b465285710a1a17a47854091800a00ec658803b0122033410a8fdb251d033601d8005047e3fac1668027006a32b46558ca50d2e3c641ac812f17e61f82048c03b1965009e07f80cd000a00ec01384e509fe20d40808cb1196632d4652850d0bd21b2c2f3402781fe033401380350076043c656801509561a24048907f0369024609b809108da0dc4002803b196232cc2869244821f009c06680ff08ce11d40da8101012204dc1b88005007632c46598caf0a1a0f7c1e44101806a00ec65640ff819a0fac01a8005007615fc11f86a103da39dc7f5847108e6101c20485ff1e0a44b408d925b106a178414e829b051a50542a684490c163e3495940eda0f60c5489e40cd802a02540a093d7004e04dc1f58035007606d4048810f17d632b465a846d029613c42fa80cd01fe040425894c108e204c4a0c92c719460a0c94f80ed047e51dc6594131806a3bcc8e988f925c5040601d8035195a2f9c5f584990d4240bc659836707be47e465140ffa7ae06d400a8095006a00ec6568cb509e22fac1af814b028212cc91b84ad0d724a7c61c92c723a64b7478d8a60819b00d401d8cad19520f6409b8371086e0e5489d87e70ae21eb46598f37037d025627f92aa804f001401d8cb107d6005401a803b17d62f9c656939b00863ecc6548caf086e17cc0138279028223ac0fa8895080e2aea013c03b002a4e6c6548027194200d465688571949009e00a907f080a3eca00ac01501fe04da00ac03b012a00146588035195a00546598571004e0dc49f18ca1083e32bc28b83810f6620243f68f410e2e14340668cb4804f00ec20f8005196203fc09b87ab004e0e0207fc42d012b005420f803500760ea404a8137195a32cc23484eb01fe1f443ec90db195e130465484371122454a07fc03b012a04dc00a8cb3006a32b43db8caf098245846544095802a00ec6598005007632c407f8571083e388c1d48035007632b465184690926329401a803b195a0f7c1b884eb0262025207fc3a9083e388c01d812f0256328c6528095a6ce3282011caa1004501569e38245214900ce11f8190802b00ec00a8cb50bfe00d465680331956139c0028cb1195e17cc02a8ca92726040202ac03b00aa04dc01a800b00be0ed4971910f01fe420200ac03b000a32c40198cab00aa04dc01a8cad0016107c4e380150fb2145411f83a119520ed48498190806700cc02ac03b000a32c402a85f3195d01561bf803b006a32b40028cb1083e0154655937109ce02542ff8caf1eb6145c5df84051731025601d8005196232d40138015807600d4656800519621f6c286803b006a32b40028cb1001600540df405580760dfc01a8cad000a32c4005805509fe52642ff84ef195e0ef49f68517177e0dbc7ad8041253a3eb4a434055807600d46568cb509da32bc1a68094806b00ec1f38055195611bc350803b00aa32ac2378be717d60f9c01a8eef007601546558427006b00ec02a8cab233e11bc1f3902f0cda053c0878cb30bd22f9c5f58005195e055c65a860306be00d4353808915ea0dac1688b6c806b00ec02a8cab09f2001430191cf006a11bc1f38387196a32bc0a7810f196617a421c933713a632a20abc03b195e0154655919f0d12053c0878cb30bd2002c431846f17ce2fac35986ab0a1a40b40208e85226632a40a690ef0f7204dc7d190ad206d030e0aa80c2829f043c01d8cb30bd20154655846f07ce00146518219195e23ac0fa8519205e055c0a7919f0d6646bc1188a7e829f00ec00580551956218c2b78be717d6043c20f82af029e04da0abc03b00aa32ac23783e71966328c81781f511d6043c10c85e90016218c27c8be7000a32d41c3860306be08e4540935b153d04c6048846b078e501a02ac10f00762f9c00584f302fe055c34b8ca526363284048846b00aa501c3f087d90fba1e243d78131033e32bc4448137008605ec2ff840719660e4c3e18ca900be4b8c1d88ec482f71a2427e803b17ce2fac005810f07ce41d41da838919520d845df87c32462162c659857b0ea504c62798055033e049202ac131020a13cc01d810f083e108c22d844f026e010c9cd8caf072217cc203804900aa18f44854131821e055c34b868d0d2a1a240bf84fd09e604c401d8be517d205ec20f8423084204dc021939b206e32bc1c88ca90be6101c42c818f20e63d64069882715822d0c5e281e904ea14f43a5417b82fe13cc098819f10b2049427e80d5143e101c50241578076055c1ac8ca502fe13cc098800b2636328423584910fc220240bd816f196505ee01d810f0ae217a40bd415782fe13f427981310076002c08781a502ae27e4511873302de065450f41a582fe13cc098810f0076002c98d8ca108d612443f08809033e05bc659857102f716440bd858c833f05fc01d800b021e178c2f494131965055e0bf84f3090600ec005810f028a04240ab81958bd232ca0bfc4f30262) (ReplayFast.packedGroup 6 0x405983eb00660d34335838f051a101c0bd4033800202cc01980b9027600041f580330d1640ec5169036817300041f5868b000a02cc02f83b524fe03fc19992c28067000400280b3006602e41da952724fe4b8c83a85c7221e2d440b940b9800200cc00280b307d644dc2038397045e05ec1a18347029e39b205ac1d3094500ce81d8001006e02cc1f580b5006627cc03a841f1e4602b205ac0010066107c1c784070f5100ce00080b3038a003c8c080b5076a424c01940b58006041c00180b51d9e13bc42e40b589d602e2049c09312fe260c2aa897a8127024c05a417b85761ea209cc28b03ee50ca059c0b3000b010c00240b3a06e000489b83b507d60e2c06b80b307e611bc14c86230d32029426d40d780020fac2ff86d704a6029c05484df09ba0f4c6f0874c816700040578001230202cc5a88eff06d644dc1c580d726b60c1c18c80e1004a44f206bc001226e10c421487f10002101c42480d7047e0c12059c17b23021a6c89b83b50716000c0bf9181000613dc08380b3034236741af88d701aa27e2059c34d230219745618bc112e623ac2ab90730272143c059417f9b62368c6ae810703d604ac27989ab01aa24aa0bdd1810d3644dc1c58431085207d40bd80bd028905ee00091810d9e1384574854103ea44dc1da87f107d653fc173862502ba511c0e9914707ba101c0bd80a90ba63bd20bdc0012a7e02b20bad07b000105ce17c81730e061bdc3888b7a82e705cc37f870b17c505ce5bb86f116f105be00080a92681059600083eb09f211bc1c341539b2235440a5815282bf000478a8c2b183e519461341579ae201846ba94651ae5054e6a88d8f23d236020a7c57b038504fe1489196827b1ba433e88b2826f2cf409b8bab0dea2e9a09bc6ef0e022ea2098ca3b149104962158b968247445c9c881230c12491a07ec00105220a740a98b2081671fbc4b740b1813e260c498855d12fd027e04f892f0ab224ca04fc55b0aca2602049c5530abe260203fd125000101ee5468a8b29b239c203cc16f000101ae225892880cb24cc22b892a80af000420484c70f5100b6000847b02ba05541fa921d09c606ec27e91d120b900a60838002804f36646d88d6f1d3e36da00ec00109f20fd4237805f00b64fb483a80a50c063b1c26d86db1836024a008ccff1eb6467a007c0af0001003672c8000801702c40004005880a0e4a000c263001600a400080050fd6002c006802d00221b042f9802709920794414821900860b4c0078787076a1d6c12e86910466094a008c00b00020014016844d001a02cc2e18003020e004436090970e9e1edc9cf873b01460bda008c00100160014006802d0166000c08385c309de1fac22680430faa057c0a5846d073a1cec17b83b50d823abc08081eb1eb2290a002c00b001a010c0908ff720763ecc216813f24660194001801d013e101420383fb112a48dc2599095000a512c3e6928701fa3204238871b15ea2352006c00d002214ca01cc62b0d9a12b2008c00d0072002c0598057013e004202bc00b00f202cc001805705e247fc0354057800600c403f805723fe16fc86a87c480af134486a849a8073003400086c0804f0f9c03d800a803b027c03c80b3000900360068039000500360008067020e07ac82487570f120034005880d00021fac919809f042a161c3ad81ed0c2a131436185bf02be13fc277814b12360a9c522400da0921d5c3c487510f5a07ac03385f31e7e002c25787bb00ae48cc002821503da18543ad85cf14e6057c30d84ef11f213fc53340018016000401380390006049400e85f309e641243a88fe91f46431c006401d824a000401c801d0005049600080270072000c14087c0804f002c0598003020e13cc0008027024a002c2f981eb10b2411c8398f590ea219c40988483036617fc047c08f155904c67f2800a824b00040058039000607ac82387551fde220c42d400180020bc2046c1e304e100060008125001614cc8ff80298166000a000c125001600042c0800b02621d94095846b09e60fbc0c980b3000607d48318107011a04dc1e688e123f600a41eb84fd135504de13d82f682631d8c1f78193001602cc001813109160bdc9cd8645081e197a098c3cd0d3647ec1eb4125801600042c0807f0025043e0b2836902e605d40bb8914811b0bc40468546820317cca4a405780ae00043e0402d80ae18d401687ea81ff284c1d683af19d6150c4e540cd89de06ba05ac9790ab225f2048c2bb039100fe27b865d0bee012201dc6370cd100e6059800a806b09345564027816a120c00880570002009c01a88210022015c00082f10bda000c0f5803f236e064c78f81f50f8a088c24583b525f2075423290dd13620d642838603134e1cdc40b4035804e0044000805700061f0490882d90f6a11943ac934d208e078c28e402780ae00440008003027a119408388830ee63e9c84b82f0802b0b6423240118016015c00185c1020e161c3d083590b0200260f59097207e0822002c00b000a17043d040058006002c0028611027e015c2c391ff1fe214a2002c13f231e048421687790f46424442b8648800706e401d80051962009c6558035195a005465785f3000604dc27384230249000e01d8005196232bc2f98027195600d4656801509ce002400181f511d632cc11f824b1d320ed445c8ca9086e)) (q (ReplayFast.packedGroup 6 0x5544341857d234605ec05a8d8e81870f5496f94db0186046c0698203200504060058051013a0424574804511a2000c044800f020e0014295852500d60484272840510b20e4408085ed1b3e272c6d94121800a02740848f6700161b3c00181070112425c3ab874903d6011428a81210ace15b442c853b08ae06447538391080e259a090c005013a04240d38f670112003c29580450bc617b42f9818f1b660ed41c4869b08310426044800b0006041c0f580050a5a24844928407080a0e24498892704ae01949c58922813b002c001808903d6003c08390970eae1e24002852b008a085484a81ab0eb624942038405076a0e2449880230bda17cc4168db3021236d2028c00f0016000c0838089212e1d3c3db87570e9207ac002852b0a2a01446cf85f30ace14ec0c881b51b1e4f646d040518016000c0838089212e1d3c3db87570e9207ac002852b0a4a011428a8121186230cc04e8db509fe01440d892f9067a36ca090c00b0006041c04490970e9e1edc3ab87490ea23e8c0f580050a2a17cc2b3856d0a7619740c8812103d206d40058003020e425c3a787b7009642f4002851503d61d5c3a485f30ada19743a88fa300d602d46db8c37186a200c8cf86890d6651b42ca41e9800a14ac292852d0a2a07a46cc8c2100a2428c25586890d663adc2ca41218016000c27f84f9038a4e7c6cc4089801e0224002852b0016000c28a8dad1b3a048405e8d78824313cc10d812f0d2e220c2c987708113001429585250a5a0114005800300d6003c090842d185a36b46178d9304f2428c6bc83d506b2086c1148da523b6467c11180d7011220046d79133029b1edc0a64229820e4e7c27788570f7a355c7f794451fa9088e2168121001e001428a8222844f003c0908d93085a002c00180050a2a0a2486a87511b4a3e8c111d1db233e035c3448daf0bd2165206bc4fd01ad083e002852b00d6083c21685210a4e428c89986d0841f0014035812104460f54284820f085a103c8d7919f0881088e23788b8841f10b47d9800500d61f4c20284aa81c7083c07c400181c600020aec15d000105460a880008187030c000410982120002110c8630001072e0e58000841f0adc00040ed81da00020d8c1b1000106760ce8000830b06140004209a9d200020fccf3b000107a678a800083cf2f1c00041e590ee00020ebd411000107566b48000839b44f400041c3848600020e0c9cf000106fe2fd8000837723f400041b9916200020dac8bd000106cea0e8000835f10cc00041a597b600020d1cb090001067e8408000832b2c8400041938b7600020c8c2ed0001063e83a80008317549c000417fa3be00020bdd4e7000105ae8d4800082b74b8c0004159a7d200020aad3ed0001053e805800082773f1c0004139a68a0002092d23f0001046e7e8800082331ea4000411792c60002056c0ad0001029e053800080bb0174000405b80b6000207fc3f70001037e11f800081b708ec00040cd82aa000205cc15b000102be0ac8000814b029400040a981520002055c0ab0001025e1fa800081270fc4000406b87d6000202fc05f000100ce0f58db080472adc31c8a9900d600cc0668ab4803343749cd4005800202bc002918100060fac81d8043206e10c41c9841f076a1014203809303c2041c4758019017207ac6ce80971b5e30bc27983610046079c0c59487243a070402e80a70342036c06f854f0b72287a049c0430726101c1da9037000a460400180ff03f21b3c55e8c5b022e041c049411781fe00048c08003008607d405c8ae907260ed400281f9080a40dc20f903b015e0fac04b8361116d03fe00080430726101c20283b5206e107c81d80af000a460400180ff20e64d849e080d50a9e2b246ce809709e600b40d089aa81ff00040218393080e101481d80af2302000c07f8107125624b4498893309e6157c6ce40ff8002010c1c98405076a40dc81d80af000a46040018653252a0a2c147854f01fe458c01140ff820e02cc49540cd889e2ae2032ce5100c9032e824874f0f6e02d46c880cd1b2d02d69cf93d91b5102ce27784f31b350186845800080a30004215842507d61e440008125093e0572011c00107d6008a019c45908a62aca011c3612461001600780050166460401985ff25020ed40288061004602d481b80032076032a070c9291266114449540cb8002107c04b8ac90a1e08fc12a887e816b00040118051000a00cc94083b50bfe003c059918100060114576903b083e006404b8ac90cae22ec0eb854d0af608a2011c06100a200140199281076a02cc8c081f50d9e150457484e1008a2bb401188ab016a02e42be923081730a5c09c40b5800207d445592810bfe0fac0ae85db0bae104c12084a30272089a011c001250217fc1f58f91016a18642bd874702ba127402a93fd0045025e6ce8da51b2613cc083885c80ff00040eb911111750186000800500664a041da85ff2302000c1f581a30ae6025c358807f03ea08fc3d485db0e42143c89e8f050236046483189a302d60dda028c001006617fc0288e65012d014600080b3000a00cc94083b500a218f432985ff001e460400183eb2076010c81b8431157a4d8494a828b051e0a3416282e702ba015405d93d308fe03840658117026604641188bd105f601847649069019e29ec25c8a3c80d7249c035892a8067) (ReplayFast.packedGroup 6 0x1a2401e802b008b011c05280a7024a082c21a821504624b9c28a80451b1636246c085e90b2a3e6c93740458ade00c49e294670e9e36cc0a68d94807b08842bf8a2909f2001410281890402092494d804502263fe40f1804b1ac235ac9e280310bd200f43a841139506115c53c40cb8d0e418c53b40a380ae006427c846f14ba19cc165805f007209b4044822100f228a40c48f6b04024a6c06a919f1d0a40b4355883515fa2bfc22b8af880f3006402b833b0196028c03c82c106ca4fd41a38ec681470dac27d846f077e0ae425280a281970dac162879301474fd4051407980ae08841b588510c66015c1558109044201e402090330a12004203cc36b09f6214494d823110d224da013c221000a0dac27d846f2762424459a8427085e1ccc3908731239e028c065809b068a0e941b2802705820ae456e8ac9253608c4a6b95591385015e84181450226015c155836b0032042427e8107121a13cc03c8da080fb041c4888903120a18b40f181eb02c64e3202bc019028a420c03e80571aea0d64083890880fb01f402bc113000a051484181490242362c02b80f8824313cc0a489f906b235c203ec113028a420c1668d751b420d644fa80df00fa101c5eb89a28227051484182cd002a0ea46ba810706b2044c48489f5080e27ec2f48d9f261235945eb81e3134d044e1d48107055604243c185ed1b3904261618672802b420c0a28121000a13cc00c8107002a05246b8835902ce3634084836b0bde044a0b3c4fd121a4bdc0c389f882930b648fb846b1a99005600a8d888243420c00281211ae235342358123a3ee0062090c4f305d20b8c23584231a9d04560668ed6822308740c48f4c80cf019c0fb410d80ce07c2085c06703e902861e580a081231bac048408389ce020a084d08302cd01fe32b807e820719540914101812e211a07ec0970205035e27c82388023001400840cb80d61cba005c00b0215030e04b836081830a6407e40bf8e36219205ec49d022102d60078114816303fc0ed409381264cca051c0971fbd027602e81de8137025c26c408d812e0d72044c0971f91021606f906680fb037c8304071812e3f2a037c05f01260eca032c22f16a204e202ac175060e0732001c00b0006023490887b50eb2412400940519a9e04ac6c140459b66362c8ff8d6c808702a4aae816a807f3a8c05488b4805f252c4b086f912bd009e284852e804715e40ae40198016000a003c145008222ba002c00b000600bc02580270046003c0229063005201c43a787b70eae1d243c48019000e001428a806b273e369c6b385f3043201bc2b3825d007e0712017c0270046002c007802f00060114831802900e21d5c3a48789000e001428a806b1ac6365410c85f30eb609742b38d99007f08cc2bf853b0109009e011800b001e00bc001804520c600a4038874f0f6e1d447d18019000e001428a821f016a358c8e68d968047008c00285270016003c0178003008a418c01480710e9e1edc00c800703ea032c05a8a991b22365c01f84ef0bda009c15886011559008e005800f005e000c0228019004630a460b91fb1841008e0358005003200bc0058003008a418c2b985fd0a4247740a486d301f222e4944852703ea07fc851805505aa008a014c00b005100be00c83b502b6017c9cd84c125fe067a00cc00b0006011483181f5000a01ac00c802f02b20ed40ad843900fa540497d402f803202fc0058003008a418c0fa8107005e24940869501050900be2038405000a0e241c68019000e003c0058003008a418c0fa806b004619646f0802f23de01f44eb87d301824ca40218eff24be0e5c3a380268087039c31e80b0805f0a643114019803200bc0058003008a07d48318405020e00141c4838d081e008c6f092df01ce249c31e8064805f002c00c80070006011483181f5000a00bc15180430722437428592fb01ea3bfc36680a5060100be0058003008a418c0fa8005104e41cc97d4019808a00141da818b0a0e0062003c00f0016000c02281f5000a01ac6168c2f000e364c1da818b02b6141c017843900fa3d8c04d402f82b6041c831802f081e281a017c15b0316017c2bc94f1033a09cc0cf4007801e30bc61680450026002c001800523f6369400382191b5a15e41a440078016000c0228013005e0a243a8877b20c6001428a8007001e01446bc800b00060114009802f05121d547f791fb1b4a041c83181f5000a52ec11a8d9d034213cc0c18db106b613f4561937d125501460058003008a004c017800f185e30b410b88e11b3a083c02182271b59011600780050a2a0224005800303d6041c84b87570e9201142b3853b0322014404e87551fde220c241874f0f6e06d405e8d7d27b235ca022c09d0016000c0838089212e1d547f780511106001429580450bda17cc2fb8465107a35646d98c31186636d47fe8da71a2e035a04ec00b0006041c04490970eaa3fbc028888309e600142958525008a028c04e885911a204242f98ae911821192051c00b0006022408390970eaa3fbc02888830ea23e8c002852b0a4a14b4022851500d641cc7ac810d2a0223049e9846507aa17cc2b7858f042a0624801827d07f101460058003020e022484b874f0f6e0014292852d00d60144007810120e63d64a8080c3076a062c051854a8187540408693d307aa02ec02280030186))) (q (q (ReplayFast.packedGroup 6 0x4f42034c1cf00cd018e24c802280b7267c05489a280af015c53284b714cd015e25e8b8b1705012e2fe8118808f15e49d08213044a079a022d4bb002100be1458053053200bc00c8673031e003c002860f051619a40aa86870d3201140209062808b0a5c1458067020e014c0708931074a027c616402f8032001402284ff052a13e430e86e5008e00c414582990ce60db43078f8d19d6041c01781c521aa321c202815a805f1014017404785160a64339829506da183c7c6805318f6041c1af8953129e1bd44a84045800a54dc00c8047008a0a2c14c8673020e2552022c0470516006414c8673001e0014a9b8405008a041c4b24047800a003c6128423183901162798c24808711ac0958122807f03dc01ec2cb0ce500ee01d8063122e05c44ac403b820a018c0bc816d14cd00d6077803b006a2d5a01dc24f04a22a52013c1d30592019a00ec407080a0bf200ac019000a041c01d803f06b2005401e801c802b0014013801500a200fc013801502d20d640028d7106be363401d80b30032041c0af8d87008607ac054804505220a840338a43080a2912022c0b3000a00640af8107007600fc013835f1b1a0d646b880430152011401f80b30032001400a812702d2047c0ad8d87080a07ac5224043803200146c390970eaa1f5c3a787c903d601ac0608043080a101c02292091511011662d93fd0215010e0028d871b0a056c0ea8435221e110c1ef846327aa183430f8d8b0cb6042c29a85ff250500fe01f803b016600640838005004e00546c38127025e014484b8d7101761d547f78181028e05bc0a7403f807600640838005003a0b6401ec0032422055c3da875922124d9c0a9401d8166006408380051b0a00546c0805110ba107c00e403b800a360c013c019006202cc083800502be009c6cd8d9d21aa01dc84b8d8f1b3e1d5402f8fef007a354c01d814b290a0c946d1403d8032367484b87551fde1d5c3c480771b3e07ac612806b007a35d41ac8181028e02b4119826104b6178ca5e8d64807b04cc01f40278032041c16c800324221ed43ac9097208e515c6bc40158166006408380051b06361400a841f1b0e07ac84b91c90eaa052c7f78d4f110635c409993d5021626ac20289a8803b36146c18d81273e47ec3de8d611fde4f544418156802b00146c28d8301660064083806b10ba360402f90db01061f8c6a787770176220c0be8d71028e04cc0b780ac80230064008817b00220054103834a802b00440c9847b019a01c404b82dd032a008c00e82c70236034c0568017029e00140ae82032006005200ec01105ba0074101834a803b00440668097015a005c0c9847b00e2065414780c1029e02ec002869b005a3e5c073914704fa005694d80ca802300640028011210600747828107004e00ec00a81491b1635c46a788450ee23fa40968069023100ee0838d531aea21143b98fa720923672013c011003a0514841809709ca13cc27b8d751b460d64013834106ca0b0415c802b058a01f2013cf0513ea101c34190130e861d1488086a912d6268a00ec011028a420c00e8027020e241a013c011028a420c00e802b13ce00ec33980af1322009c0b884fd13d500ee0a2908305960b1c15e89f1134a278c0f580270dd60d641ad402b85560422013c36b106a279a008c01d08de006427c82210112009c083801101aa10bc213804b10d2306419d8359128100461108579003a00640838097233e1a2c01e8027044213e40158011044215fc34484f9000a11bc02380d318b6034401c805f008900ae0c48201253600aa008c097233e1a2c27c89471286112c22b8945129218dc01d80110d7d00f616f8f051d8d00ae49a8af115de011c339845705962bca013c019020e4244110803d004e4f0406480d900be00ac0bf851101ad009e110846f09f20224848842f084e012c00e80270085012e135902c808713e44a3890702ee250201ed091084e10bc27c8b3508de02241108097024a026c05191550b7a43b438e8721009640b200ec05708de13e41108089007a007402d829105320a74150843f087603ec0d78101018617548dd82050f3606b401586ab01ba467a01ec05708de13e40448221024a00f4021919f1f1e037443480a50d31010e23784f90136028c61e403d80ae11bc27c809b007a01e416680971036010c25480a30b7a43b438e804b1ed5028e110846f09f2026c33e80f90d5e1542025c2691832304c6188c35025217a44f2404389f2206c110846f013619f4044857f10d207cc2a8401d8146015c00e803b80764a548cf401d80ae11bc04b82210afe28a405184f90112001400c8079059a012c00e80a700c202b40218231040211bc27c8089044221a48cf86ab205a010446240a7983a30646188c35081a30b2025c3fd044215fc514846f09f20014116844503f21b8c02540a3807a015c23784f901120884002801900f20a2c1468a290afe0ff4434919f00221b8c35f86370097180c17e8d8d047a36dc6da840d1b610046110846f09f202241458869233e28a400886ab0f3610e40d4804104fa243a008c46f012e40bc514828b09f2022400282bf059219843cd8011084e10e496a929b0462032a01ec05709f20064023867318b600f2023c0af01ee049201ec057044215fc51484f9014600640028079059a0a2c15e82cb1ed6031406a80d1233e) (ReplayFast.packedGroup 6 0x1bac02b89870e1a1bdc4c2898b032e1e3a02bc7070de21c0c4c1893f13122c64123893a807b1bac1a2802b00c600a201cc15d0afe00da015c6eb00d6006440c803d00562d4416282b5021254a4a4480ac80571bac015803d00ae00e400540579eea045c934403d805600e403586eb007a27cc005403d858a3e1a015c0390dd600ac01e80710017015c005407181721bac031c19701f201ac3758036807b1bac01c801900d600f403180370dd600ac2bf80df0d36045c0cf81a31e0a0084165820d0626043a031c6eb007200ac005840700c500f6035828d01b654a4056801f002e00f2015cb51058a22140158f871f1a13740fc8b0680c700e40044057880e0022029c189043a04e2023c053169d002e023800a80730004375840900d619ac7a98038807710fc0ad40398a020a340318057007600e2031c0370afe133202dc1c3032e02b202bc00b080a00e45d186f31749013600785f70bde36ba01ec29d103200f407340478bc61bec0984009808e2d6c0048b5c808f011c5c986ff1755011e37983a680771c2412c86fd15bd00e6202904d16b61bbc5ae403785760234371402b858a0db2014c8f7146d0036149829f06d9002e00581310e161bfc5f0400b82622dd43788b7280131bc45a940018016050400c800b024e0024000802900ee003c0088d791b4a0d6409a90050056355a000c0190052003c004800b024e0004006846506b200446d6805b212e1dd4802402b8ee21dcc3b48fa71d024652004c00b028200640838005000200ac0078d7106b200246c3402b800a003c6c4400d8282002e0068405081213fc0238019001e041c01d8031000a016c02690d50082072c0eb800b0bca17bc6cb400d808e0064007810700760014006818f00561cac502803900ae01340c48041006e5082026c01900021dac831836f02162aa2015c019020e0132006c0470032003c083803b00560034026c4ef00b500ae00c80050d0d003600693d7001e00642038047020e00ec02d802b00ee47fc00981b30082044413f88c700dd00ae00c8107000235646d6814b212e1d547f787d7290a06046da83570d660254a4d8746801b003c00c8407008e041c01d8001009a00e4015800d00b6015c27789f9143e018c1ac846480c70d6413b404d808e00640078107007600bc002806b0d0e056402d84ef121a015c026886920fd016e00c80011b4e01dc6d2405780320004244807729ad014e4f98f75022d011e0178f6a807700bc7b5806b000a003c6c280471a9e11d4817804d0076362c60f802f27ae21a40818d7120fe0d6427f8409023a3632023c4ef0296000400780051b1200ec6c585e90032041c6c381eb008e472442c8189008204a401b85cc808f003c0028019000239f41b7810b1596102455f403b8032003c0838001000a362406f857f01f207b4110846708e6353c6c2814b09de0e746c0814f1b0e07bc09f815103d6016c0868e7d06de24b201cd07f1faa0294035804d08ea00bc00c803b007214445e1403b854a0a4c339403386aa0652000c0010bfa014c3008033081200ec237816501fa02247cb8184807700042048033007619649c988b9030900ee0008601007619ac2fe806b169e102400c8033000a1a1c023805712ae016e0798672808f19ac0e289570ce62d4434f403b800201ac3008409003200cc00286870522111c2bc804d027e011c595803a80af102402b8073171629ba023c06b00660a44223829300021804204800500321a1c0298f4718b607448318aa5155e11445534033800218042fe840703161fd40ad8093006615e45148023008e079402d94b108e21624933836b07da07f422185a70c1605cc1488287038a08f427782ee80b700042fe82cf27020dea019c4090001002e6cb8d9900d62d3c05b8d908003285c514800b00b601c40008033069a3e3431c93e48067000400c805b06d601b40058397006600040c7800500321a1c0aa805b00160dac1cb81c500e220d40358063015a27cc03c832f00de14e4023406380ea018a03cd2ff04e612aa031c0a900d2018a000c07100b60dac036800b0cd60004202866b106a0dac017806b0032020c339829d054203c407b82bb00ce056c03c807d008201fa041c019020e252a03ecaeb1b6101c602d806b00160a3415d8071080a16bc03cc01906d64f747a181c9047a042c83188a680e30064035805b051a0aec148883506d6002c2bc85af27ba01340b08f43021607240e2906300c72a6c55184bb1481016e035800b09fe016c39e8dd1247204f41b281bb027e06e202dc4ff031e0064005800500b64f7431c80230a6a11c428386690522110c037868680b713fca45802f037e2d040ae80630aee016a031d48b16824a54255403781ea316a000c06b012207241a9835100021b7c0a7857301f2028401b405b851a0b1488e400b80c61ad4357806b000a002c1b5805b00e200740aa872d015a224c2e489e880e31abc9c1405b8d5e01e41e994af00e216a4357807908de0714250849d08ea018c00c836b0016003c01780050d6a1a1c0ac90a322c615141d285430dc2016c0858067051a0b1c44e405b80b64adca6b407180f20f4c357836b000a1ad42d694af00e2031a03cc15d0b4201ac3e9912280e3448c2ce807109320572038c6b50d5e1cb4891859d05fa003c35a86af0d4630ec011929f08ea)) (q (ReplayFast.packedGroup 6 0x1bac32a8f771ede00240158ead20b50036000800b0456001c37588c90bfa03e42b98f29005e4a2452c8099037a14040e08ea48017004c005804b000e002c00680190216418c00b801b06520d7c4d3401b800e002c00b80010026003400580070dd6021408c867b062e10240ec89688027002c06f8012802f0c8418580848027001c00580ff0dd6004c2e2805b004203b2009c001000e1bac01480eb005e014c1e086750d7a190c00d80bf001a002c07f80170026001c38780e51e12066402e80ac8037001c3758323068e263a00bc9a300270ca418b8084801b0014005800701f202f4006800b0036004c00385a90d6e15cc18a83270dd60c6c0178017003e0cbc05880a90002049c00780070dd64e4407281990cce007494181a0803f03e409380ff000e1bac02d93770ba6022ca508574802f049c00f801701d1006e000800d000e004c1938127005e002c37580eb00a603b408c8025003600b2006c001000e004c19386eb024e002c07f85fd009e0032009c001001603fc00386eb006617f4013804f0c86004a019c001005e002c00386eb005203ac029808502320c441e080128053038c0054027800203fc00386eb0bfa26fa009c127001b5284076400b803200040078015000200343758005000e14dc0058603009a418c565807b09ea023a006c00b004e00340178097000e1bac35286b7002616a43e9859d08ee189428585070052062c3318e3d003900a600380130b52002c013800d0d4a00bc2ce80970fa611dc35b86250a161bac7a180288027001c35b86eb0cc6089400386b70016009c0068033051e00bc8318013006a10242cc840701260844185825e806b16b48a794f5087201ba009d063044a002c013800d00660a3c003854f009a00d45648aab15962a04009831d03362a3a01ac00b004e0034019828f0a9e001c35b86a5005e16642699450801b000400286eb0cae181c3098653001a007429a9063009a494c5558c8b0812021a019c0070dd63e2c0038035062a1bac18d802f012e009c005801d006e089401f8061006605ac04e8039081228fa01cc0a500a600f201bc035005e025c010818d02d607ec056403580020014013800b000e1bac01b8021007614dc01f80490c0600e400e8047040a00d201cc0970dd600e2029c001000e1bac723404983ba001a01dc037000e1a9435b802f02863cba01bc02f004e002c00386eb006e2d4401f86a50d6e008c2bc84770c4a3e2c014801d007500fe00386eb1f161bac5a8801d007e1bac5a8860305f900fe204804d1cb500de01786eb00ca000401f8037000e1bac02490b103b10126000803f0dd6001400380370a6e009c0058047800200740078005012e001c375860305fa4a0c02c834b02ba19cc57281a108ce0ab48fb8ec2807f000401b802f012e009c00580070dd60f4c33b81d902720194030902f00ba02740568603007b152413382fc806f15e400386b70d4a00bc04b86eb09a618947c5802900be00dc01ccf87056a02b201bc0070dd63e2c0178027003a062c2a281388053000400386a5004e002c375804d20c600a47c4851329024e82014c0010696003c00385ad15aa2c2c56c8aab0dee0c8c56089b105460682013c0070dd619d48e891bb2036000432a80070dd63ddc7b782950276005c00f8675004e0c9c194802901d600b61e080e880531adc2d084d30c49009e37580071ede0a6c7bb813b0caa0a7414a828d004204e2005c10b0031001e3758007001a08bc1b5802905822d44159801900a60432004cb4f027600da003c0290dd60d7c0038f4f0015001e0038019005e01ac01486eb0812101c0048b5316b619543818b59059201a4301802b032a065c2e24007803201ac01486eb000e102420385fd001200ac01b40078032001c01486eb00164efc2d9822b0215002e1cb8405209a2d6c3808b58800f002c0008007001e420c0a280290dd60d7c4fc89ff0e063d3c4fe400b86be00042028007001e06da003c001000e002c3758500800f000400580290dd6001400c800f080a045434d91d1005a00e416480271cbe00fc40c8f8d031618346f0844504120a84003810c8017000400581a50dd6003c17281148017002c01486eb00d6006415d802b85360a340334029800200ac01480390dd600f428084050812131c04680f9237600d201ec02b005200e4375839700d6011c1fe9299007a00dc8e8813b00420dec301403d8dd6101c2e5835f256500e60b98409039100a601c803d080a00ac01480190dd60daca109062807b00e4024802b026d00e6375834700d600e401e836a809300e420384090dd60dac015804900e22b6a024c06b0dd60d1c01ec037033e008402a40398072102401c803d0056101409b403d81561bac26789f280731bac7c382c3005600f402b804900c61bac1a280ab00e61c1c378870317be065c01c40738152117459b824f17b9018e1a280ab0dd6101c038819700c501c603886f10e062ea2038cba70dee2eaa024c0a900922e4c5998407049e2f2a024c0a900e22cc4127804880e31bb4380807100e627ba038c7010c961bac7c382b90586015c1548345015602a41b582e1032e018c5a18b2f04ca091c0e38b0d060e2d3415d833904ea135c3c687951771018e375878e80af02a402b8975127a25cc12386ed0e0224e44bb8b1912e1015e1a280ab0152) (q (ReplayFast.packedGroup 4 0x4006812b0006004c08380451aae01dc00e4001801e000c2c28001020e0012001c01100da005c00392110f6a1d64823904903c2002400180b5111d001e00a8006800b0014005400d801a1e5a00ec0051a9d006e0028d86800f00140038d8c800300046ce4017800e00040078da3002b0c940044011801e0044009c001002900460008005001e36246cf804500863562006c0190022004c006803125d2508428a81e128920e12006c0130006000400c80130022003c0068d6523fe0c946cf401380020014009800f1b05004e0008005001e00540228d4f08d6014427980110032041c00683571b0e07ac82491c90ea21d3c0a38fe90f6e004ca8180811b16005c9ec8d80802f09fc02f814f28d200140408d8b0bda230c42c40138032003c0028d8703d613f40858aa71356101c17580cf1b160ca40404011801e00260008008801b00040038005106a17040068d8d0006368a006c83526ce000400388350b8200146c68da300863572005c0011b0601dc6cf40078002001c007800980220052003c00725d2002a003c0010012002c00386eb0c7e160c35e40098016001c510800d001608ac375801300821c4c00385a30012007405a85f71689004e005822b001a002400386b70dd6199401183d30b5a10242038a3e80130064017806b000e) (ReplayFast.packedGroup 0 0x32000c3b887731f4e1eb400780012422412400d4003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30892 : (runProg 6 (evenMask 217) (s30892,get4 s30892 0) p30892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1075 85),Z5147,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z6016 u116 116),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u104 Z2899 104),(R Z7159 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z181,Z4296,Z181,Z181⟩,⟨Z1351,Z5323,Z1351,Z1351⟩,⟨Z2325,Z6590,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7692,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4904,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1524,Z5462,Z1524,Z1524⟩,⟨(R (R Z2484 u80 80) u108 108),Z6842,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3275⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5048,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5760 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6992 u6 6),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1128 85),Z5175,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2118 44),(R Z6066 u6 6),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2943 121),Z7315,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1390 91),Z5370,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,(R Z6715 u6 6),Z2365,Z2365⟩,⟨Z3188,Z7724,Z3188,Z3188⟩⟩,⟨⟨(R Z668 u69 69),Z4937,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1541,Z5540,Z1541,Z1541⟩,⟨Z2573,Z6873,Z2573,Z2573⟩,Z3294⟩,⟨⟨Z908,Z5073,Z908,Z908⟩,⟨Z1791,(R Z5783 u36 36),Z1791,Z1791⟩,⟨Z2788,(R Z7025 u6 6),Z2788,Z2788⟩,Z3602⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3890,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨(R Z2217 u108 108),Z6126,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2978 121),Z7367,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4564 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),Z5399,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨Z3207,Z7761,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z716 74),Z4991,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1580 91),Z5606,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,(R Z6896 u6 6),Z2616,Z2616⟩,Z3313⟩,⟨⟨Z933,Z5095,Z933,Z933⟩,⟨(R u37 Z1880 37),Z5840,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2830,(R Z7064 u116 116),Z2830,Z2830⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5261,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6388 u116 116),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3091,Z7521,Z3091,Z3091⟩⟩,⟨⟨(R u74 Z506 74),Z4656,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1500,(R Z5421 u36 36),Z1500,Z1500⟩,⟨Z2433,Z6795,Z2433,Z2433⟩,⟨Z3258,(R Z7837 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),(R Z5020 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1636,Z5721,Z1636,Z1636⟩,⟨Z2660,(R Z6949 u6 6),Z2660,Z2660⟩,Z3386⟩,⟨⟨Z989,Z5114,Z989,Z989⟩,⟨(R u37 Z1973 37),Z5871,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,Z7125,Z2858,Z2858⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1086 85),(R Z5152 u36 36),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6028,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u121 Z2931 121),(R Z7163 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z186 72),Z4312,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1377 27),Z5333,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R Z6658 u116 116),Z2345,Z2345⟩,⟨Z3158,Z7696,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z593 74),Z4910,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1529,Z5475,Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z6846,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3279⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5055,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1752,(R Z5765 u36 36),Z1752,Z1752⟩,⟨Z2768,(R Z6998 u6 6),Z2768,Z2768⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1138,Z5181,Z1138,Z1138⟩,⟨(R u74 Z2152 74),(R Z6082 u6 6),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2948 57),Z7348,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4476 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,(R Z5376 u36 36),Z1394,Z1394⟩,⟨Z2374,(R Z6722 u6 6),Z2374,Z2374⟩,⟨Z3195,(R Z7728 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z674 16),Z4944,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1546,(R Z5547 u36 36),Z1546,Z1546⟩,⟨Z2585,(R Z6878 u116 116),Z2585,Z2585⟩,Z3299⟩,⟨⟨Z914,(R Z5078 u36 36),Z914,Z914⟩,⟨Z1811,(R Z5787 u36 36),Z1811,Z1811⟩,⟨Z2797,(R Z7029 u6 6),Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1203 24),Z5204,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2222,Z6134,Z2222,Z2222⟩,⟨(R u121 Z2982 121),Z7386,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4580 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z6746,Z2414,Z2414⟩,⟨Z3211,Z7767,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z726 16),Z4999,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2641 u116 116),(R Z6900 u6 6),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3326⟩,⟨⟨(R u27 Z945 27),Z5100,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),Z5847,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2839,Z7085,Z2839,Z2839⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4212,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5271 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z6516,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7528,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z510 74),Z4672,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1504,Z5436,Z1504,Z1504⟩,⟨Z2438,Z6801,Z2438,Z2438⟩,⟨Z3263,(R Z7843 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z780 16),Z5026,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1655 u80 80),Z5736,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2671 u36 36),(R (R Z6955 u6 6) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3443⟩,⟨⟨(R u24 Z1007 24),Z5129,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5955 u6 6),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u24 Z2863 24),Z7131,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5156 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z6032 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z7167 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4332 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1381 91),Z5357,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),(R Z6676 u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3173,Z7703,Z3173,Z3173⟩⟩,⟨⟨Z640,Z4918,Z640,Z640⟩,⟨Z1533,Z5492,Z1533,Z1533⟩,⟨(R u121 Z2532 121),(R Z6852 u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3283⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5061,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1760 u102 102),(R Z5771 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2777 u38 38),(R Z7004 u6 6),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),Z5187,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u74 Z2163 74),(R Z6090 u6 6),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2952 57),Z7352,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4524,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1399 27),(R Z5381 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),(R Z6728 u6 6),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3199,Z7732,Z3199,Z3199⟩⟩,⟨⟨(R u74 Z702 74),Z4948,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1553,Z5569,Z1553,Z1553⟩,⟨(R Z2589 u116 116),Z6882,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3303⟩,⟨⟨Z922,Z5084,Z922,Z922⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨(R Z2804 u102 102),(R (R Z7033 u6 6) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1210 24),Z5214,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2229 44),(R Z6154 u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7392 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4596,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1473 u21 21),Z5408,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2420,Z6769,Z2420,Z2420⟩,⟨Z3234,Z7788,Z3234,Z3234⟩⟩,⟨⟨Z739,Z5009,Z739,Z739⟩,⟨(R u91 Z1597 91),(R Z5709 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,(R Z6923 u6 6),Z2646,Z2646⟩,Z3352⟩,⟨⟨(R u91 Z970 91),Z5106,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),Z5851,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,(R Z7091 u116 116),Z2847,Z2847⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4256,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1307,Z5294,Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z6530,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z7554,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4700,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1509,Z5447,Z1509,Z1509⟩,⟨(R u16 Z2445 16),Z6829,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3267,Z7852,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z787 16),Z5038,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5747,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),(R Z6982 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3470⟩,⟨⟨(R Z1036 u88 88),Z5135,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1997 101),Z5966,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2870,Z7135,Z2870,Z2870⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),Z5165,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2106 121),(R Z6058 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),Z7171,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u91 Z1385 91),Z5365,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,(R Z6698 u116 116),Z2358,Z2358⟩,⟨Z3180,Z7720,Z3180,Z3180⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨Z1537,Z5521,Z1537,Z1537⟩,⟨Z2554,Z6869,Z2554,Z2554⟩,Z3290⟩,⟨⟨Z898,Z5066,Z898,Z898⟩,⟨Z1765,(R Z5775 u36 36),Z1765,Z1765⟩,⟨Z2781,(R Z7008 u6 6),Z2781,Z2781⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1187 85),Z5191,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2207,(R Z6098 u6 6),Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z7359,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4548,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),Z5390,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z6734,Z2389,Z2389⟩,⟨Z3203,Z7756,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4959,Z706,Z706⟩,⟨(R u27 Z1564 27),Z5587,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2593 u116 116),(R Z6890 u6 6),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3309⟩,⟨⟨Z929,Z5088,Z929,Z929⟩,⟨(R u104 Z1851 104),Z5819,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2813,Z7054,Z2813,Z2813⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1219 24),Z5224,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2236 44),Z6164,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7516,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4636,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1482 85),Z5414,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,(R Z6775 u116 116),Z2429,Z2429⟩,⟨Z3246,Z7796,Z3246,Z3246⟩⟩,⟨⟨Z768,(R Z5014 u36 36),Z768,Z768⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5714 u36 36),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2652,(R Z6929 u6 6),Z2652,Z2652⟩,Z3359⟩,⟨⟨(R u91 Z979 91),Z5110,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),Z5857,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,Z7119,Z2854,Z2854⟩,Z3742⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4276 u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1344,Z5318,Z1344,Z1344⟩,⟨(R u101 Z2316 101),Z6562,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R Z7562 u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4720,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,Z5455,Z1513,Z1513⟩,⟨(R u104 Z2463 104),(R Z6835 u116 116),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3271⟩,⟨⟨(R u16 Z796 16),Z5042,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5751,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6988 u6 6) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3488⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5141,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 Z2043 104),Z5996,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R Z2880 u40 40),(R Z7141 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1077 85),(R Z5148 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 Z2054 104),Z6018,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7160,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z182,Z4300,Z182,Z182⟩,⟨(R u74 Z1352 74),Z5324,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨(R u121 Z3149 121),(R Z7693 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z560,Z4905,Z560,Z560⟩,⟨Z1526,(R Z5468 u36 36),Z1526,Z1526⟩,⟨(R u57 Z2490 57),Z6843,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5051,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5761 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6995 u6 6),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1129 85),Z5176,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2128 44),(R Z6068 u6 6),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2944 121),(R Z7316 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z326,Z4456,Z326,Z326⟩,⟨(R u91 Z1391 91),Z5372,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z6717 u6 6),Z2367,Z2367⟩,⟨Z3192,Z7725,Z3192,Z3192⟩⟩,⟨⟨(R Z669 u69 69),Z4941,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1542,(R Z5544 u36 36),Z1542,Z1542⟩,⟨Z2574,(R Z6874 u116 116),Z2574,Z2574⟩,Z3295⟩,⟨⟨Z909,Z5074,Z909,Z909⟩,⟨Z1797,(R Z5784 u36 36),Z1797,Z1797⟩,⟨Z2790,(R Z7026 u6 6),Z2790,Z2790⟩,Z3603⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3891,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1194,(R Z5198 u36 36),Z1194,Z1194⟩,⟨(R Z2219 u108 108),Z6128,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),Z7368,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4568 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),Z5400,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6743,Z2406,Z2406⟩,⟨Z3208,(R Z7763 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z717,Z4993,Z717,Z717⟩,⟨(R u91 Z1584 91),Z5634,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,(R (R Z6897 u6 6) u116 116),Z2632,Z2632⟩,Z3314⟩,⟨⟨Z934,Z5096,Z934,Z934⟩,⟨(R u37 Z1883 37),Z5841,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2833,Z7065,Z2833,Z2833⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5264,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6394,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7525,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z507 74),Z4660,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1501,Z5424,Z1501,Z1501⟩,⟨Z2434,Z6796,Z2434,Z2434⟩,⟨Z3259,(R Z7838 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z774 u80 80),Z5021,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1645,Z5731,Z1645,Z1645⟩,⟨Z2662,(R Z6950 u6 6),Z2662,Z2662⟩,Z3388⟩,⟨⟨(R u24 Z1001 24),Z5115,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1974 37),Z5872,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2859,Z7126,Z2859,Z2859⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5153 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6029 u6 6),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2932 121),Z7164,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z187,Z4320,Z187,Z187⟩,⟨(R u91 Z1378 91),Z5334,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R Z6660 u116 116),Z2348,Z2348⟩,⟨Z3160,Z7700,Z3160,Z3160⟩⟩,⟨⟨(R u74 Z605 74),(R Z4911 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1530,Z5478,Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z6847,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3280⟩,⟨⟨(R u65 Z866 65),Z5056,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1753,(R Z5767 u36 36),Z1753,Z1753⟩,⟨Z2771,(R Z6999 u6 6),Z2771,Z2771⟩,Z3551⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1139,Z5182,Z1139,Z1139⟩,⟨Z2160,(R Z6084 u6 6),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R Z7349 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z335 72),Z4500,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1395 27),(R Z5377 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),(R Z6725 u6 6),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3196,(R Z7729 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z675 16),Z4945,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1549,(R Z5548 u36 36),Z1549,Z1549⟩,⟨Z2586,(R Z6879 u116 116),Z2586,Z2586⟩,Z3300⟩,⟨⟨Z916,Z5081,Z916,Z916⟩,⟨Z1812,(R Z5788 u36 36),Z1812,Z1812⟩,⟨(R Z2800 u102 102),(R Z7030 u6 6),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1205 24),Z5207,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2224 44),Z6146,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7387,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4584 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1430 91),Z5404,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6747,Z2415,Z2415⟩,⟨Z3219,Z7784,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z728 16),(R Z5002 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1591 91),Z5661,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2642 u116 116),(R Z6918 u6 6),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3339⟩,⟨⟨(R u27 Z954 27),Z5101,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),Z5848,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2840,Z7086,Z2840,Z2840⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4216 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5273 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6518 u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7530,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z511 74),Z4680,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨(R u16 Z2439 16),(R Z6802 u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3264,Z7846,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z781 16),Z5029,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5737,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2672 u36 36),(R Z6956 u6 6),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3446⟩,⟨⟨(R u24 Z1008 24),Z5131,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5956 u6 6),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2864,Z7132,Z2864,Z2864⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5159,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R Z6038 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),(R Z7168 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u72 Z284 72),Z4348,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1382 91),Z5359,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),(R Z6690 u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3174,Z7704,Z3174,Z3174⟩⟩,⟨⟨Z642,Z4921,Z642,Z642⟩,⟨Z1534,Z5497,Z1534,Z1534⟩,⟨Z2537,Z6853,Z2537,Z2537⟩,Z3284⟩,⟨⟨Z883,Z5062,Z883,Z883⟩,⟨(R Z1761 u102 102),(R Z5772 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2778 u38 38),(R (R Z7005 u6 6) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5188,Z1148,Z1148⟩,⟨(R Z2164 u108 108),(R Z6092 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),Z7353,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4528,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1401 27),Z5382,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R Z6729 u6 6),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3200,Z7738,Z3200,Z3200⟩⟩,⟨⟨(R u74 Z703 74),Z4949,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1554 27),Z5570,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),Z6883,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3305⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨(R Z2805 u102 102),(R Z7034 u6 6),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1212 24),Z5215,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2230 44),(R Z6156 u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7393 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4608,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1475 85),Z5409,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2421,Z6770,Z2421,Z2421⟩,⟨Z3239,(R Z7791 u116 116),Z3239,Z3239⟩⟩,⟨⟨Z761,Z5011,Z761,Z761⟩,⟨(R u91 Z1598 91),(R Z5710 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R Z6926 u6 6),Z2648,Z2648⟩,Z3353⟩,⟨⟨(R u91 Z971 91),Z5107,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z5852,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z7092,Z2850,Z2850⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4264,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1329,Z5299,Z1329,Z1329⟩,⟨(R u101 Z2310 101),Z6532,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),(R Z7557 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4704,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6830,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3268⟩,⟨⟨(R u16 Z789 16),Z5039,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5748,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R Z6983 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3471⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5136,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1998 101),Z5974,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u24 Z2872 24),Z7136,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1110 24),Z5171,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2109 121),(R Z6060 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),Z7309,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4428,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,Z6702,Z2359,Z2359⟩,⟨Z3181,Z7721,Z3181,Z3181⟩⟩,⟨⟨Z660,Z4930,Z660,Z660⟩,⟨Z1538,(R Z5532 u36 36),Z1538,Z1538⟩,⟨Z2557,(R Z6870 u116 116),Z2557,Z2557⟩,Z3291⟩,⟨⟨Z901,Z5067,Z901,Z901⟩,⟨(R Z1786 u36 36),(R Z5776 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2783,(R Z7022 u6 6),Z2783,Z2783⟩,Z3589⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3883,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1188 85),Z5192,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2209,(R Z6100 u6 6),Z2209,Z2209⟩,⟨(R u121 Z2975 121),Z7360,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4552,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),Z5393,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,Z6737,Z2392,Z2392⟩,⟨Z3204,Z7757,Z3204,Z3204⟩⟩,⟨⟨Z707,Z4963,Z707,Z707⟩,⟨(R u27 Z1566 27),Z5591,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z6891 u6 6),Z2594,Z2594⟩,Z3310⟩,⟨⟨Z930,Z5090,Z930,Z930⟩,⟨(R u104 Z1857 104),Z5820,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2815,Z7057,Z2815,Z2815⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4152 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5228,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2239 44),Z6166,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3052,Z7517,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z501 74),Z4640,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1483,Z5415,Z1483,Z1483⟩,⟨Z2430,Z6776,Z2430,Z2430⟩,⟨Z3247,(R Z7833 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z770,(R Z5016 u36 36),Z770,Z770⟩,⟨(R u24 Z1621 24),(R Z5715 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2654,(R Z6930 u6 6),Z2654,Z2654⟩,Z3382⟩,⟨⟨(R u91 Z980 91),Z5111,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),Z5863,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,Z7122,Z2855,Z2855⟩,Z3743⟩⟩,⟨⟨⟨Z175,Z4284,Z175,Z175⟩,⟨(R u74 Z1345 74),Z5319,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2317 101),Z6566,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R Z7563 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4724,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1515,Z5456,Z1515,Z1515⟩,⟨Z2464,Z6836,Z2464,Z2464⟩,Z3272⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5043,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5752,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R Z6989 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3489⟩,⟨⟨(R u85 Z1069 85),Z5144,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6010,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2887,Z7142,Z2887,Z2887⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1081 85),(R Z5150 u36 36),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6022,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u57 Z2929 57),Z7161,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z184 72),Z4304,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u74 Z1353 74),Z5326,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2341,Z6596,Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z7694,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z565,Z4908,Z565,Z565⟩,⟨Z1527,(R Z5471 u36 36),Z1527,Z1527⟩,⟨(R u57 Z2499 57),(R Z6844 u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3277⟩,⟨⟨Z830,Z5052,Z830,Z830⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5763 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R Z6996 u6 6),Z2753,Z2753⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1130 85),Z5177,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2148,(R Z6078 u6 6),Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z7343,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4464,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1392 91),(R Z5374 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R Z6720 u6 6),Z2368,Z2368⟩,⟨Z3193,Z7726,Z3193,Z3193⟩⟩,⟨⟨(R Z670 u69 69),(R Z4942 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1543,(R Z5545 u36 36),Z1543,Z1543⟩,⟨Z2577,Z6875,Z2577,Z2577⟩,Z3296⟩,⟨⟨Z911,Z5076,Z911,Z911⟩,⟨Z1799,(R Z5785 u36 36),Z1799,Z1799⟩,⟨Z2792,(R (R Z7027 u6 6) u116 116),Z2792,Z2792⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),Z5201,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2220 u108 108),Z6130,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2980 121),Z7383,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4572 u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1427 91),Z5401,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R Z6744 u116 116),Z2409,Z2409⟩,⟨Z3209,(R Z7765 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),Z4994,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1585 91),Z5636,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2636,(R Z6898 u6 6),Z2636,Z2636⟩,Z3315⟩,⟨⟨Z935,Z5098,Z935,Z935⟩,⟨(R u37 Z1885 37),Z5843,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2834,Z7066,Z2834,Z2834⟩,Z3663⟩⟩,⟨⟨⟨Z139,Z4184,Z139,Z139⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5269 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6498,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3100 u116 116),Z7526,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z508 74),Z4664,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1502,Z5431,Z1502,Z1502⟩,⟨Z2435,Z6797,Z2435,Z2435⟩,⟨Z3260,(R Z7839 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z775 u80 80),Z5022,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5734,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2665,(R Z6953 u6 6),Z2665,Z2665⟩,Z3390⟩,⟨⟨(R u24 Z1002 24),Z5123,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5953 u6 6),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2860,Z7127,Z2860,Z2860⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5154 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R Z6030 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7165,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z191,Z4324,Z191,Z191⟩,⟨(R u91 Z1379 91),Z5346,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),Z6666,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3166,(R Z7701 u116 116),Z3166,Z3166⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4914,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1531,Z5490,Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z6850,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3281⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5057,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1754,(R Z5769 u36 36),Z1754,Z1754⟩,⟨(R Z2774 u38 38),(R Z7000 u6 6),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1140,Z5183,Z1140,Z1140⟩,⟨(R u74 Z2161 74),(R (R Z6086 u6 6) u116 116),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2950 57),Z7350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4516 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5378 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),(R Z6726 u6 6),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3197,Z7730,Z3197,Z3197⟩⟩,⟨⟨Z681,Z4946,Z681,Z681⟩,⟨Z1551,Z5552,Z1551,Z1551⟩,⟨Z2587,(R Z6880 u116 116),Z2587,Z2587⟩,Z3301⟩,⟨⟨Z918,Z5082,Z918,Z918⟩,⟨Z1813,Z5789,Z1813,Z1813⟩,⟨(R Z2802 u102 102),(R (R Z7031 u6 6) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),Z5211,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2226 44),Z6148,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7389,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4588 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2416,Z6765,Z2416,Z2416⟩,⟨Z3232,Z7785,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z733 16),Z5005,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1592 91),Z5689,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2644 u116 116),(R Z6921 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3341⟩,⟨⟨(R u91 Z964 91),Z5103,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),Z5849,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,Z7089,Z2841,Z2841⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4240,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5274 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6522,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,(R Z7535 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6803,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3265,(R Z7849 u116 116),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z783 16),Z5033,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5739,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2673 u36 36),(R Z6957 u6 6),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3449⟩,⟨⟨Z1018,Z5132,Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z5958,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u24 Z2866 24),(R Z7133 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z5161,Z1095,Z1095⟩,⟨(R u121 Z2100 121),(R Z6040 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),(R Z7169 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4384 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1383 91),(R Z5363 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),(R Z6692 u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3175,Z7718,Z3175,Z3175⟩⟩,⟨⟨Z644,Z4926,Z644,Z644⟩,⟨Z1535,Z5504,Z1535,Z1535⟩,⟨Z2541,Z6854,Z2541,Z2541⟩,Z3288⟩,⟨⟨Z894,(R Z5063 u36 36),Z894,Z894⟩,⟨Z1762,(R Z5773 u36 36),Z1762,Z1762⟩,⟨(R Z2779 u38 38),(R Z7006 u6 6),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3880,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u24 Z1158 24),Z5189,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,(R Z6094 u6 6),Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7356,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4540,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1403 27),Z5383,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,(R Z6730 u6 6),Z2382,Z2382⟩,⟨Z3201,Z7740,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z704 74),Z4954,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1559 27),Z5573,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2591 u116 116),(R Z6885 u6 6),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3306⟩,⟨⟨Z925,Z5086,Z925,Z925⟩,⟨(R u104 Z1845 104),Z5799,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,(R Z7035 u6 6),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1214 24),Z5216,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2233 44),Z6158,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7395,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4612,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1476,Z5412,Z1476,Z1476⟩,⟨Z2424,Z6773,Z2424,Z2424⟩,⟨Z3240,(R Z7793 u116 116),Z3240,Z3240⟩⟩,⟨⟨Z765,(R Z5012 u36 36),Z765,Z765⟩,⟨Z1603,(R Z5712 u36 36),Z1603,Z1603⟩,⟨Z2649,(R Z6927 u6 6),Z2649,Z2649⟩,Z3355⟩,⟨⟨(R u91 Z973 91),Z5108,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5853,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2852,Z7093,Z2852,Z2852⟩,Z3727⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4268,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1330 u10 10),Z5316,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2311 101),Z6534,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7558,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4712,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1511,Z5452,Z1511,Z1511⟩,⟨(R u16 Z2451 16),Z6833,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3269⟩,⟨⟨(R u16 Z790 16),Z5040,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5749,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),(R Z6986 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3472⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5138 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1999 101),Z5986,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u24 Z2874 24),Z7139,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1126 85),Z5172,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2112,(R Z6062 u6 6),Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7310,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4432 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1388 91),Z5367,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,Z6704,Z2361,Z2361⟩,⟨Z3186,Z7722,Z3186,Z3186⟩⟩,⟨⟨(R Z665 u69 69),Z4933,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1539,Z5533,Z1539,Z1539⟩,⟨Z2560,Z6871,Z2560,Z2560⟩,Z3292⟩,⟨⟨Z905,Z5069,Z905,Z905⟩,⟨(R Z1787 u36 36),(R Z5779 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2784,(R (R Z7023 u6 6) u116 116),Z2784,Z2784⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1189 85),Z5193,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2211,Z6114,Z2211,Z2211⟩,⟨(R u121 Z2976 121),Z7361,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4556 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),Z5394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨Z3205,(R Z7759 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z714 74),Z4972,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2597,(R Z6892 u6 6),Z2597,Z2597⟩,Z3311⟩,⟨⟨Z931,Z5091,Z931,Z931⟩,⟨(R (R Z1868 u108 108) u116 116),Z5828,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2824,Z7058,Z2824,Z2824⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5231,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 Z2242 44),Z6362,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u44 Z3069 44),(R Z7518 u116 116),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z503 74),Z4644,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1487 85),Z5416,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,Z6777,Z2431,Z2431⟩,⟨Z3251,Z7834,Z3251,Z3251⟩⟩,⟨⟨(R Z771 u80 80),(R Z5017 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1622 16),(R Z5716 u36 36),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2656,(R Z6931 u6 6),Z2656,Z2656⟩,Z3384⟩,⟨⟨(R u91 Z982 91),Z5112,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),Z5869,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,Z7123,Z2856,Z2856⟩,Z3745⟩⟩,⟨⟨⟨Z176,Z4288,Z176,Z176⟩,⟨(R u74 Z1347 74),Z5320,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2320 101),(R Z6586 u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7565,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4728,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1518,Z5457,Z1518,Z1518⟩,⟨(R u104 Z2469 104),Z6837,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3273⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5044,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5754 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6990 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3491⟩,⟨⟨(R u85 Z1070 85),Z5145,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 Z2045 104),Z6012,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u104 Z2888 104),Z7143,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1083 85),(R Z5151 u36 36),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6024,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u121 Z2930 121),Z7162,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z185 72),Z4308,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1355,(R Z5330 u36 36),Z1355,Z1355⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨Z3155,Z7695,Z3155,Z3155⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4909,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1528,Z5474,Z1528,Z1528⟩,⟨(R u121 Z2516 121),Z6845,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3278⟩,⟨⟨(R u65 Z859 65),Z5054,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),(R Z5764 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,(R (R Z6997 u6 6) u116 116),Z2764,Z2764⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1131 85),Z5180,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u74 Z2150 74),(R Z6080 u6 6),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2947 57),Z7347,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4472,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1393 91),(R Z5375 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,(R Z6721 u6 6),Z2371,Z2371⟩,⟨Z3194,(R Z7727 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4943,Z671,Z671⟩,⟨Z1544,(R Z5546 u36 36),Z1544,Z1544⟩,⟨Z2584,Z6876,Z2584,Z2584⟩,Z3297⟩,⟨⟨Z913,Z5077,Z913,Z913⟩,⟨Z1801,(R Z5786 u36 36),Z1801,Z1801⟩,⟨Z2794,(R Z7028 u6 6),Z2794,Z2794⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z4084 u36 36),Z88,Z88⟩,⟨(R u24 Z1202 24),Z5202,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2221 u108 108),Z6132,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7384 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4576 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1428 91),Z5402,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,Z6745,Z2411,Z2411⟩,⟨Z3210,Z7766,Z3210,Z3210⟩⟩,⟨⟨Z724,Z4995,Z724,Z724⟩,⟨(R u91 Z1586 91),(R Z5653 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,(R Z6899 u6 6),Z2639,Z2639⟩,Z3316⟩,⟨⟨(R u27 Z941 27),Z5099,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5844,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2837,Z7084,Z2837,Z2837⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5270 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,Z6514,Z2276,Z2276⟩,⟨(R Z3101 u108 108),(R Z7527 u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z509 74),Z4668,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u44 Z2436 44),Z6800,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3262,Z7840,Z3262,Z3262⟩⟩,⟨⟨(R u16 Z778 16),Z5025,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1654 u88 88),Z5735,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6954 u6 6),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3441⟩,⟨⟨Z1005,Z5127,Z1005,Z1005⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5954 u6 6),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2861,Z7128,Z2861,Z2861⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5155 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2086,(R Z6031 u6 6),Z2086,Z2086⟩,⟨(R u121 Z2934 121),Z7166,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4328,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1380 91),Z5348,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),Z6668,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,Z7702,Z3172,Z3172⟩⟩,⟨⟨Z618,Z4917,Z618,Z618⟩,⟨Z1532,Z5491,Z1532,Z1532⟩,⟨(R u121 Z2529 121),Z6851,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3282⟩,⟨⟨(R u65 Z872 65),Z5059,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1759 u102 102),(R Z5770 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2776 u38 38),(R Z7003 u6 6),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z5184,Z1141,Z1141⟩,⟨(R u74 Z2162 74),(R (R Z6088 u6 6) u116 116),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2951 57),Z7351,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4520,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1398 27),(R Z5379 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),(R (R Z6727 u6 6) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3198,Z7731,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z687 16),Z4947,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1552,Z5568,Z1552,Z1552⟩,⟨(R Z2588 u116 116),Z6881,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3302⟩,⟨⟨Z920,Z5083,Z920,Z920⟩,⟨Z1814,Z5793,Z1814,Z1814⟩,⟨(R Z2803 u102 102),(R (R Z7032 u6 6) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1208 24),(R Z5212 u36 36),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2227 44),Z6150,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7390,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4592,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1469 u21 21),Z5407,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2418,Z6768,Z2418,Z2418⟩,⟨Z3233,Z7786,Z3233,Z3233⟩⟩,⟨⟨Z737,Z5008,Z737,Z737⟩,⟨(R u91 Z1596 91),Z5691,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2645 u116 116),(R Z6922 u6 6),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3351⟩,⟨⟨(R u91 Z967 91),Z5104,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),Z5850,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2843,Z7090,Z2843,Z2843⟩,Z3697⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4244,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5276 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z6524,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),(R Z7553 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4696,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,Z5445,Z1507,Z1507⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6805,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3266,(R Z7850 u116 116),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z784 16),Z5037,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5743,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2700,(R Z6958 u6 6),Z2700,Z2700⟩,Z3469⟩,⟨⟨Z1029,Z5134,Z1029,Z1029⟩,⟨(R u101 Z1996 101),Z5960,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u24 Z2868 24),Z7134,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1106 24),Z5163,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2102 121),(R Z6046 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),Z7170,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4408,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1384 91),Z5364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,(R Z6694 u116 116),Z2356,Z2356⟩,⟨Z3178,(R Z7719 u116 116),Z3178,Z3178⟩⟩,⟨⟨Z648,(R Z4927 u36 36),Z648,Z648⟩,⟨Z1536,Z5510,Z1536,Z1536⟩,⟨Z2553,Z6855,Z2553,Z2553⟩,Z3289⟩,⟨⟨Z896,Z5065,Z896,Z896⟩,⟨(R Z1763 u102 102),(R Z5774 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2780,(R Z7007 u6 6),Z2780,Z2780⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1186 85),Z5190,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2175 44),(R Z6096 u6 6),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2973 121),Z7357,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨(R u27 Z1404 27),Z5387,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,Z6732,Z2388,Z2388⟩,⟨Z3202,(R Z7755 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z705,Z4957,Z705,Z705⟩,⟨(R u27 Z1560 27),Z5584,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,(R Z6887 u6 6),Z2592,Z2592⟩,Z3308⟩,⟨⟨Z927,Z5087,Z927,Z927⟩,⟨Z1848,Z5805,Z1848,Z1848⟩,⟨Z2811,(R Z7036 u6 6),Z2811,Z2811⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1216 24),Z5218,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2235 44),Z6162,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7512,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4624,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1481 85),Z5413,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2427,Z6774,Z2427,Z2427⟩,⟨Z3245,Z7795,Z3245,Z3245⟩⟩,⟨⟨Z766,(R Z5013 u36 36),Z766,Z766⟩,⟨Z1606,(R Z5713 u36 36),Z1606,Z1606⟩,⟨Z2651,(R (R Z6928 u6 6) u116 116),Z2651,Z2651⟩,Z3357⟩,⟨⟨(R u91 Z977 91),Z5109,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,Z5854,Z1958,Z1958⟩,⟨Z2853,Z7118,Z2853,Z2853⟩,Z3729⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4272,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1331 u10 10),(R Z5317 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2313 101),(R Z6554 u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R Z7561 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4716,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,(R Z5454 u36 36),Z1512,Z1512⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6834,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3270⟩,⟨⟨(R u16 Z793 16),Z5041,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5750,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6987 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3475⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5140,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z2000 101),Z5994,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u24 Z2877 24),Z7140,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1127 85),Z5174,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R Z6064 u6 6),Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z7314,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4444,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1389 91),Z5369,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,(R Z6713 u6 6),Z2362,Z2362⟩,⟨Z3187,(R Z7723 u116 116),Z3187,Z3187⟩⟩,⟨⟨(R Z666 u69 69),Z4934,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1540,Z5535,Z1540,Z1540⟩,⟨Z2563,Z6872,Z2563,Z2563⟩,Z3293⟩,⟨⟨Z906,Z5072,Z906,Z906⟩,⟨(R Z1788 u36 36),(R Z5780 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2786,(R Z7024 u6 6),Z2786,Z2786⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1190 85),Z5194,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2214,Z6116,Z2214,Z2214⟩,⟨(R u121 Z2977 121),Z7364,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4560 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),Z5397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z6739,Z2403,Z2403⟩,⟨Z3206,Z7760,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z715 74),Z4976,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1572 27),Z5601,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R Z6895 u6 6),Z2600,Z2600⟩,Z3312⟩,⟨⟨Z932,Z5093,Z932,Z932⟩,⟨(R u37 Z1879 37),Z5839,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2829,Z7062,Z2829,Z2829⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5258 u36 36),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6386 u116 116),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3074,Z7519,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z504 74),Z4652,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2432,Z6778,Z2432,Z2432⟩,⟨Z3252,Z7835,Z3252,Z3252⟩⟩,⟨⟨(R Z772 u80 80),(R Z5018 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5718,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2658,(R Z6948 u6 6),Z2658,Z2658⟩,Z3385⟩,⟨⟨Z985,Z5113,Z985,Z985⟩,⟨(R u37 Z1972 37),Z5870,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,(R Z7124 u116 116),Z2857,Z2857⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4292,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u74 Z1350 74),Z5321,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2322 101),(R Z6588 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z7691,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4732,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1521,Z5461,Z1521,Z1521⟩,⟨(R u104 Z2475 104),Z6838,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3274⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5047,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1712,(R Z5757 u36 36),Z1712,Z1712⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6991 u6 6),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3495⟩,⟨⟨(R u85 Z1073 85),Z5146,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z6014 u116 116),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u104 Z2893 104),Z7158,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30892 ok30892)
