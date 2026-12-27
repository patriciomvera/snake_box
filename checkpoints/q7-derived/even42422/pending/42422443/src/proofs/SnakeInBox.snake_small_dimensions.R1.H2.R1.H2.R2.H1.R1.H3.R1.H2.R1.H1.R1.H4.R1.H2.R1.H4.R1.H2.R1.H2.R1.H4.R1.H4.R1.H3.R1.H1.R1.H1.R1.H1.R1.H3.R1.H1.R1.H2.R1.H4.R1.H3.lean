import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s20139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017067461705752) (lf 57349) (lf 57349)) (node (lf 4094042125) (lf 8781713105571002810380) (lf 4094042125) (lf 4094042125)) (lf 122609976631495) (lf 17114833147)) (node (node (lf 85771370446980) (lf 936847138179645452) (lf 85771370446980) (lf 85771370446980)) (node (lf 2023615) (lf 122056797306916) (lf 2023615) (lf 2023615)) (lf 70925010329693) (lf 141304358772929)) (node (node (lf 51131384602653) (lf 1153019921904435236) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325151) (lf 8117360116132747804708) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 3211601)) (node (node (lf 1335331) (lf 5682236762817187397644) (lf 1335331) (lf 1335331)) (lf 1794187) (lf 70926084202577) (lf 1008911878976176192))) (node (node (node (lf 1335435) (lf 1008916280176803898) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 8707556835206096961550) (lf 105015240155279) (lf 105015240155279)) (lf 8255152219) (lf 141304224653501)) (node (node (lf 10403111059) (lf 806234502782550030) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 129754989428796) (lf 16711688377) (lf 16711688377)) (lf 70925010214945) (lf 3227913)) (node (node (lf 1302559) (lf 1112519965682810988) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 9445795905419894161444) (lf 141300197695649) (lf 141300197695649)) (lf 1117024664419893416) (lf 3342687)) (node (node (lf 3154452519) (lf 114358605185036) (lf 3154452519) (lf 3154452519)) (lf 7449747535) (lf 16175177905) (lf 136349911810076))) (node (node (node (lf 1543626759) (lf 9372026971011221946454) (lf 1543626759) (lf 1543626759)) (node (lf 7583834161) (lf 8191246159524894654478) (lf 7583834161) (lf 7583834161)) (lf 12839492374438441861148) (lf 141304358985951)) (node (node (lf 1677910025) (lf 13289021510) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 129757271130206) (lf 33539064504349) (lf 33539064504349)) (lf 1153045214430625952) (lf 3162395)) (node (node (lf 122606218076303) (lf 87970057289736) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358554316932) (lf 8781541995173441486908) (lf 125358554316932) (lf 125358554316932)) (lf 8389533805) (lf 3416479)) (node (node (lf 97318121824421) (lf 8781370831999322030092) (lf 97318121824421) (lf 97318121824421)) (lf 14966972559) (lf 2023651) (lf 136352327729216))) (node (node (node (lf 1188963496369373188) (lf 1112479277041090568) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363464596172608782372) (lf 129752707727386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 105784551419033653416149022) (lf 70927023808577)) (node (node (lf 10404369013426501156891) (lf 1071955127940530202) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1135011022429913244) (lf 8781388857392947822624) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 130307497681061) (lf 3391803)) (node (node (lf 35736342732825) (lf 9445453616455050592264) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712329) (lf 8781713149551467921500) (lf 1712329) (lf 1712329)) (lf 69826572574767) (lf 14362435670)) (node (node (lf 876591) (lf 7305757406889440149516) (lf 876591) (lf 876591)) (lf 1080987069898653896) (lf 16980549845) (lf 139653278580836)))) (node (node (node (node (lf 286727) (lf 900806797361922076) (lf 286727) (lf 286727)) (node (lf 7315365925) (lf 90169483231246) (lf 7315365925) (lf 7315365925)) (lf 1108003719927611542) (lf 17114816747)) (node (node (lf 1171471) (lf 1062947927746248716) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 103365904662576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6510338081) (lf 141303956119745)) (node (node (lf 103914386186381) (lf 936845487502917680) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567473) (lf 8707709969688055742500) (lf 70922862567473) (lf 70922862567473)) (lf 15504023753) (lf 3342673)) (node (node (lf 1017911383462019235) (lf 7305550241306580729868) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14832771277) (lf 62129722499121) (lf 86871619387416))) (node (node (node (lf 872488965) (lf 9150593972437638709312) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 8707583856803861233678) (lf 131404458745999) (lf 131404458745999)) (lf 14832853203) (lf 139104664395965)) (node (node (lf 5838675991) (lf 1062947927880466446) (lf 5838675991) (lf 5838675991)) (node (lf 4094124059) (lf 120959567364166) (lf 4094124059) (lf 4094124059)) (lf 141302345490641) (lf 3195149)) (node (node (lf 52229017165839) (lf 5903588682303826657288) (lf 52229017165839) (lf 52229017165839)) (node (lf 9445602264933327044768) (lf 7674737344151785357360) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8255283307) (lf 3424615)) (node (node (lf 15503532199) (lf 130851279847436) (lf 15503532199) (lf 15503532199)) (lf 5302181903) (lf 17248952529) (lf 13423149096))) (node (node (node (lf 9597689991) (lf 9372063005305799114848) (lf 9597689991) (lf 9597689991)) (node (lf 131953275027624) (lf 8707863079980758712334) (lf 131953275027624) (lf 131953275027624)) (lf 139103322218709) (lf 140204578824415)) (node (node (lf 101715631349897) (lf 16577593424) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575925) (lf 140753327095916) (lf 4362575925) (lf 4362575925)) (lf 15772459235) (lf 3178785)) (node (node (lf 8191075032088930599054) (lf 108860778528776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12027736546106338197510) (lf 8191345269503022563398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9298240007368016167116) (lf 3441023)) (node (node (lf 101716705222821) (lf 8117306059743079727116) (lf 101716705222821) (lf 101716705222821)) (lf 184724396580942) (lf 1859795) (lf 14362935382))) (node (node (node (lf 1188972293469052932) (lf 1112519958971924488) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1098979476296319140) (lf 103364830920736) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 140202833862815) (lf 70926889590849)) (node (node (lf 8043618172539944263818) (lf 1062937480976498720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228243487) (lf 8707655924293503942688) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 8707601867903835865096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 745551) (lf 110621361578709332567638062) (lf 16912572540)) (node (node (lf 499761) (lf 8191246158425383026700) (lf 499761) (lf 499761)) (lf 14698586323) (lf 16443416757) (lf 138555109113976)))) (node (node (node (node (lf 1106053) (lf 9372026939125384740892) (lf 1106053) (lf 1106053)) (node (lf 3288719375) (lf 114358739402766) (lf 3288719375) (lf 3288719375)) (lf 6510272537) (lf 70926889492573)) (node (node (lf 1216014783430770703) (lf 1112519959240359948) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 122057602613296) (lf 3825541145) (lf 3825541145)) (lf 8657838173) (lf 9482770506746634698944)) (node (node (lf 121506840682637) (lf 1062958370958917683) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421873) (lf 8781541981979301953572) (lf 106115691421873) (lf 106115691421873)) (lf 16175112361) (lf 3195229)) (node (node (lf 6778429477) (lf 8781289767206029213708) (lf 6778429477) (lf 6778429477)) (lf 1941709) (lf 132507192107185) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 9298276011418640646208) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731410574) (lf 8191093037137563779086) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16846151899) (lf 9445872513900345000124)) (node (node (lf 10268893319) (lf 12013797408) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 140750776959046) (lf 138001394393243) (lf 138001394393243)) (lf 123709890896033) (lf 3162383)) (node (node (lf 88521357615247) (lf 7305541231908302716936) (lf 88521357615247) (lf 88521357615247)) (node (lf 13758963845) (lf 8117504237917893689392) (lf 13758963845) (lf 13758963845)) (lf 15906726115) (lf 3309935)) (node (node (lf 15503581351) (lf 8117261023746805940236) (lf 15503581351) (lf 15503581351)) (lf 14027448519) (lf 9445818464107209818288) (lf 13423198254))) (node (node (node (lf 10134610055) (lf 9372081032898448162936) (lf 10134610055) (lf 10134610055)) (node (lf 434227) (lf 9445795893325266255886) (lf 434227) (lf 434227)) (lf 139103053717661) (lf 9445881518900173848766)) (node (node (lf 828750302635278472) (lf 16577822828) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021045) (lf 7305703371390492999706) (lf 139100906021045) (lf 139100906021045)) (lf 1876069) (lf 3375401)) (node (node (lf 8191210140077751713934) (lf 129751499767816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789254) (lf 8781713137456840015942) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1135037413930598604) (lf 10469531676)) (node (node (lf 12416524453) (lf 9445471633052583362572) (lf 12416524453) (lf 12416524453)) (lf 184725470445649) (lf 8389599349) (lf 123159664394326))) (node (node (node (lf 7379454317793297612932) (lf 12013633548) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 122056528871456) (lf 1564857) (lf 1564857)) (lf 8265145767599913156766) (lf 70926084087873)) (node (node (lf 18143888236557) (lf 936847139790258212) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 8191345248612301635616) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 3293511)) (node (node (lf 123705863954585) (lf 8707754990291166740488) (lf 123705863954585) (lf 123705863954585)) (lf 1695949) (lf 8855513644349823500462) (lf 1134992877333479452)) (node (node (lf 303117) (lf 8707800028486463782924) (lf 303117) (lf 303117)) (lf 981902380739747986) (lf 2040055) (lf 900806797093486616)))) (node (node (node (node (lf 1138823) (lf 9372026949020989390894) (lf 1138823) (lf 1138823)) (node (lf 4228243471) (lf 130851414065166) (lf 4228243471) (lf 4228243471)) (lf 1549304248956272664) (lf 141304224768221)) (node (node (lf 927837190347636870) (lf 1153057303689166860) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12416622745) (lf 108864268189756) (lf 12416622745) (lf 12416622745)) (lf 70925010313249) (lf 3195139)) (node (node (lf 990879889489084556) (lf 1071977669606621276) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557105825) (lf 8707854084876131860516) (lf 106115557105825) (lf 106115557105825)) (lf 1117024664420122824) (lf 3211615)) (node (node (lf 1026913085091496068) (lf 90169349013516) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15906480269) (lf 141303419363505) (lf 105563585773596))) (node (node (node (lf 1351813) (lf 1080987069293920352) (lf 1351813) (lf 1351813)) (node (lf 3288719401) (lf 8117360104038119899150) (lf 3288719401) (lf 3288719401)) (lf 1810525) (lf 2089087)) (node (node (lf 10671546503) (lf 12013928496) (lf 10671546503) (lf 10671546503)) (node (lf 1126003273486450842) (lf 130855843250256) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1013431976714698912) (lf 3293455)) (node (node (lf 122606352326807) (lf 8781280757807751200776) (lf 122606352326807) (lf 122606352326807)) (node (lf 125358554317000) (lf 8707854091473201627184) (lf 125358554317000) (lf 125358554317000)) (lf 1126030764565946594) (lf 3449251)) (node (node (lf 31338833158153) (lf 6493974566855176880140) (lf 31338833158153) (lf 31338833158153)) (lf 14966972615) (lf 2056437) (lf 138550948364346))) (node (node (node (lf 13356032135) (lf 1112466082901360648) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 103364428267546) (lf 1482931) (lf 1482931)) (lf 9298167940976811278492) (lf 70927023841393)) (node (node (lf 50029859676187) (lf 17181335680) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044787683484) (lf 8707863086577828479002) (lf 864795044787683484) (lf 864795044787683484)) (lf 1603345246266892324) (lf 3359031)) (node (node (lf 53328528793629) (lf 6493974564656153624584) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512009) (lf 9445732879214366670928) (lf 13490512009) (lf 13490512009)) (lf 69826572574827) (lf 12483387450)) (node (node (lf 12416524425) (lf 8191147079233580695564) (lf 12416524425) (lf 12416524425)) (lf 1008921229322191048) (lf 16980582645) (lf 131956428636256))) (node (node (node (lf 1171595) (lf 806241099718197260) (lf 1171595) (lf 1171595)) (node (lf 1466535) (lf 103365099356196) (lf 1466535) (lf 1466535)) (lf 9371950412022486253726) (lf 141304359002337)) (node (node (lf 51129237069837) (lf 1062939679999754276) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9445795903220870905888) (lf 12819325087) (lf 12819325087)) (lf 13208400242012121219110) (lf 3244363)) (node (node (lf 8265006124671624773784) (lf 8707863076682223829000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1794255) (lf 1974385) (lf 1008893187278503966)) (node (node (lf 892941) (lf 8781641047976964751372) (lf 892941) (lf 892941)) (lf 134155184283858) (lf 2039929) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 155653) (lf 1144024266716463128) (lf 155653) (lf 155653)) (node (lf 7315365937) (lf 9445795892225754628108) (lf 7315365937) (lf 7315365937)) (lf 122609976533143) (lf 16980599019)) (node (node (lf 918820095354028164) (lf 990890333708189708) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1368215) (lf 129753378816036) (lf 1368215) (lf 1368215)) (lf 53332690051105) (lf 141304224751841)) (node (node (lf 51131384569869) (lf 1112497971423395888) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 8707655926492527198244) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 3244369)) (node (node (lf 811043) (lf 5903597691702104670220) (lf 811043) (lf 811043)) (lf 1925259) (lf 70926084202545) (lf 1135012668542779456))) (node (node (node (lf 1335443) (lf 9372026955618059157562) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 6051252710184853962766) (lf 131404458762415) (lf 131404458762415)) (lf 6241869851) (lf 141304224522429)) (node (node (lf 14161240211) (lf 1112479277443743758) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 130854501072956) (lf 12416524441) (lf 12416524441)) (lf 123710025212113) (lf 3260681)) (node (node (lf 18144022454287) (lf 5239505895649074839560) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197630113) (lf 9445804912619148918820) (lf 141300197630113) (lf 141300197630113)) (lf 1117024664285675688) (lf 3391845)) (node (node (lf 6912548903) (lf 120955675049996) (lf 6912548903) (lf 6912548903)) (lf 5436465167) (lf 141303419347153) (lf 102265185058846))) (node (node (node (lf 2617368583) (lf 9150666047623862812768) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849705) (lf 8707754993589701623822) (lf 132503030849705) (lf 132503030849705)) (lf 12839492374438441811996) (lf 141304358887647)) (node (node (lf 2214797321) (lf 13959299123) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860085) (lf 130856782774366) (lf 68723570860085) (lf 68723570860085)) (lf 6913040483) (lf 3195163)) (node (node (lf 122606218043535) (lf 90169080578056) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 8191345264005464424508) (lf 1630279) (lf 1630279)) (lf 13429788193594314408036) (lf 3359103)) (node (node (lf 11342766245) (lf 9445453618654073847820) (lf 11342766245) (lf 11342766245)) (lf 16040714383) (lf 2023635) (lf 138551351017536))) (node (node (node (lf 1188972292462395396) (lf 846775145363636232) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103916265447589) (lf 130852219371546) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 70927023743073)) (node (node (lf 87421711769747) (lf 738678303241830432) (lf 87421711769747) (lf 87421711769747)) (node (lf 1135012671898681500) (lf 7674638256163890004000) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 15369789605) (lf 3350935)) (node (node (lf 53328528777241) (lf 6936714436824497684488) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399305) (lf 8781713150650979549278) (lf 14027399305) (lf 14027399305)) (lf 69826438324327) (lf 15033524320)) (node (node (lf 876579) (lf 8117414146134136815628) (lf 876579) (lf 876579)) (lf 6107619411) (lf 16980549813) (lf 136355548954736)))) (node (node (node (node (lf 548871) (lf 8265006121918684200988) (lf 548871) (lf 548871)) (node (lf 7315169293) (lf 96766553096206) (lf 7315169293) (lf 7315169293)) (lf 1108007568553853078) (lf 17114816731)) (node (node (lf 1215997190170861574) (lf 1112518859728715788) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362543145) (lf 108863462883376) (lf 4362543145) (lf 4362543145)) (lf 70925010329681) (lf 141303419248833)) (node (node (lf 121506572230797) (lf 1062947930162167856) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862567457) (lf 8117459195324550135844) (lf 70922862567457) (lf 70922862567457)) (lf 15504023721) (lf 3227993)) (node (node (lf 1351717) (lf 8117206980551277395980) (lf 1351717) (lf 1351717)) (lf 15906513101) (lf 70926083956785) (lf 95667712540696))) (node (node (node (lf 2483101701) (lf 9371954901322555981888) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969049742) (lf 8781370833098833657870) (lf 855780697969049742) (lf 855780697969049742)) (lf 16846135515) (lf 139104127525053)) (node (node (lf 5838725143) (lf 1071955127135223822) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 122059079008326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123710025113761) (lf 3244301)) (node (node (lf 52228882915343) (lf 6051162634893771505672) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602263833815416992) (lf 8117459201921619902512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 893035) (lf 3539303)) (node (node (lf 11745419427) (lf 140746884644876) (lf 11745419427) (lf 11745419427)) (lf 7449862223) (lf 17248952497) (lf 117659019165736))) (node (node (node (lf 10134560903) (lf 9298276037806919712880) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685166) (lf 8781650056275731136526) (lf 131954281685166) (lf 131954281685166)) (lf 123709890928797) (lf 9445881521099734106334)) (node (node (lf 87971199107208) (lf 14765416540) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362575901) (lf 140753461313646) (lf 4362575901) (lf 4362575901)) (lf 15369789603) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 114358336749576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865450695) (lf 8707854103567829532742) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1135039063399416036) (lf 3309953)) (node (node (lf 97318121808009) (lf 8191093036038052151308) (lf 97318121808009) (lf 97318121808009)) (lf 184725470322766) (lf 1859763) (lf 15034024032))) (node (node (node (lf 756688309476966532) (lf 1153019920025387016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675319574692) (lf 108862389141536) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 122610245099679) (lf 70926889525313)) (node (node (lf 8043618171440365453450) (lf 806241101328810020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 7305757417884556427296) (lf 8523341871) (lf 8523341871)) (lf 2007269) (lf 3211591)) (node (node (lf 10625756967207516209176) (lf 8781388844198808289288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 876623) (lf 140203907735727) (lf 17046790270)) (node (node (lf 401421) (lf 8707754992490189996044) (lf 401421) (lf 401421)) (lf 14295916691) (lf 1040503) (lf 139654620758136)))) (node (node (node (node (lf 1138821) (lf 9372062967922403770396) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 120955809267726) (lf 7449485359) (lf 7449485359)) (lf 8120885273) (lf 70926889361469)) (node (node (lf 9961593105864873598982) (lf 1152998479011143692) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120639529) (lf 129754184122416) (lf 8120639529) (lf 8120639529)) (lf 6510321697) (lf 9482770504547611443392)) (node (node (lf 121508719763613) (lf 1062958371697426502) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115691323553) (lf 8707800041680603316260) (lf 106115691323553) (lf 106115691323553)) (lf 16711983273) (lf 3277149)) (node (node (lf 125906229469349) (lf 9445372553860781031436) (lf 125906229469349) (lf 125906229469349)) (lf 1679501) (lf 17248952559) (lf 131951596797976))) (node (node (node (lf 1122437) (lf 9372062987713613070400) (lf 1122437) (lf 1122437)) (node (lf 8781505959783715618958) (lf 8707601871202370748430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14967070875) (lf 9445872513899808129212)) (node (node (lf 14429659287) (lf 16577200160) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 120960238452816) (lf 855787295844221082) (lf 855787295844221082)) (lf 141302345474209) (lf 3211535)) (node (node (lf 105014166282395) (lf 8117197971152999383048) (lf 105014166282395) (lf 105014166282395)) (node (lf 15369674953) (lf 8191291214212866113584) (lf 15369674953) (lf 15369674953)) (lf 16846266603) (lf 3359091)) (node (node (lf 8486285992611741450374) (lf 8191048000041778364428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966989007) (lf 958563) (lf 105565196386356))) (node (node (node (lf 11208351879) (lf 630578718045208584) (lf 11208351879) (lf 11208351879)) (node (lf 483379) (lf 87971265249306) (lf 483379) (lf 483379)) (lf 139103053652125) (lf 9408965512754617893054)) (node (node (lf 101165808427144) (lf 15972810803) (lf 101165808427144) (lf 101165808427144)) (node (lf 139101174472885) (lf 8117360110635189665818) (lf 139101174472885) (lf 139101174472885)) (lf 13134604257418382426148) (lf 3408169)) (node (node (lf 1318945) (lf 130851011411976) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 8191345275000580702288) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1135039063399366860) (lf 10604339230)) (node (node (lf 11342749833) (lf 7305703363693911605260) (lf 11342749833) (lf 11342749833)) (lf 123709085573321) (lf 8121131109) (lf 125358687682646))) (node (node (node (lf 900812294652502150) (lf 16577036300) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515687) (lf 129753110380576) (lf 1515687) (lf 1515687)) (lf 9371954918371161194654) (lf 116061638510497148659695712)) (node (node (lf 33537319477275) (lf 1112510065246175268) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575583) (lf 8707854082677108604960) (lf 12953575583) (lf 12953575583)) (lf 16443547813) (lf 3342663)) (node (node (lf 123708011454621) (lf 8781587002582412951560) (lf 123708011454621) (lf 123708011454621)) (lf 1794253) (lf 9372026984762365821102) (lf 783713205909569566)) (node (node (lf 892965) (lf 8781587004781436207116) (lf 892965) (lf 892965)) (lf 1744981) (lf 2089207) (lf 8264852997332330070040)))) (node (node (node (node (lf 1204359) (lf 9297996781644673400884) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 140747018862606) (lf 7449468943) (lf 7449468943)) (lf 1549304248956256280) (lf 139105067180253)) (node (node (lf 927837191354310794) (lf 12013649934) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 114361826410556) (lf 16711622837) (lf 16711622837)) (lf 8657838161) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 1062971569863491678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728433) (lf 9445723847825856102436) (lf 141300197728433) (lf 141300197728433)) (lf 1117024664420122792) (lf 3277151)) (node (node (lf 8412526037914533249156) (lf 96766418878476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695823) (lf 132507191877809) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 1144037464077221984) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 8191147080333092323342) (lf 7583703087) (lf 7583703087)) (lf 68725718605853) (lf 70927023726687)) (node (node (lf 14429708439) (lf 16577331248) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 140751448047696) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1153045214564941984) (lf 3326223)) (node (node (lf 105014166282383) (lf 9445363544462503018504) (lf 105014166282383) (lf 105014166282383)) (node (lf 116561924391044) (lf 8781641067768174051376) (lf 116561924391044) (lf 116561924391044)) (lf 1941613) (lf 3187075)) (node (node (lf 10920724719606218145828) (lf 6936696424625011425292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16040714439) (lf 2007267) (lf 13423345728))) (node (node (node (lf 7305658333200028598407) (lf 806222407751811080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532083) (lf 108861986488346) (lf 1532083) (lf 1532083)) (lf 9298154428528259072156) (lf 70927023841345)) (node (node (lf 50029725442067) (lf 990890334647713818) (lf 50029725442067) (lf 50029725442067)) (node (lf 1135012671898730676) (lf 8781650062872800903194) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 15906676963) (lf 3408183)) (node (node (lf 35736342749209) (lf 7305631303900850290696) (lf 35736342749209) (lf 35736342749209)) (node (lf 14027399367) (lf 8781713142954398154832) (lf 14027399367) (lf 14027399367)) (lf 62129856929839) (lf 12886040640)) (node (node (lf 6789194545579406164104) (lf 8707655913298387664908) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1080978823360118984) (lf 16712114405) (lf 136354475212896))) (node (node (node (lf 1269899) (lf 1112485874379390988) (lf 1269899) (lf 1269899)) (node (lf 1466519) (lf 108862657576996) (lf 1466519) (lf 1466519)) (lf 1843297) (lf 141304359002305)) (node (node (lf 51131384569883) (lf 1112518861339328548) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 6936768495413189017636) (lf 17114325179) (lf 17114325179)) (lf 16040911075) (lf 3260747)) (node (node (lf 1008911880453079196) (lf 8781713103371979554824) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1925327) (lf 70926084202605) (lf 1116979578335592478)) (node (node (lf 4094042149) (lf 9445723834631716569100) (lf 4094042149) (lf 4094042149)) (lf 1761367) (lf 17249018041) (lf 963880281621315608))))) (node (node (node (node (node (lf 548869) (lf 8412724187497681911832) (lf 548869) (lf 548869)) (node (lf 7315267597) (lf 84671925010446) (lf 7315267597) (lf 7315267597)) (lf 1108007568553951430) (lf 16980599003)) (node (node (lf 112159649513604) (lf 1112510063635562508) (lf 112159649513604) (lf 112159649513604)) (node (lf 2023591) (lf 130852890460196) (lf 2023591) (lf 2023591)) (lf 6510338129) (lf 141304224751809)) (node (node (lf 103914654638235) (lf 936845484885434416) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222010401) (lf 7305757420083579682852) (lf 35738222010401) (lf 35738222010401)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 11208532131) (lf 6051171644292049518604) (lf 11208532131) (lf 11208532131)) (lf 1053962173398220938) (lf 62129856716849) (lf 1135030260728823904))) (node (node (node (lf 729663413244969092) (lf 1144024269400817728) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 131403519221903) (lf 7674566188674247294990) (lf 131403519221903) (lf 131403519221903)) (lf 6376087579) (lf 139104664527069)) (node (node (lf 945853788618670227) (lf 891811142040076302) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622809) (lf 140750105870396) (lf 16711622809) (lf 16711622809)) (lf 141302345490653) (lf 3326217)) (node (node (lf 52229017165851) (lf 76974940848136) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933595545760) (lf 7305757426680649449520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1925227) (lf 3359079)) (node (node (lf 6912598055) (lf 122055186694156) (lf 6912598055) (lf 6912598055)) (lf 6375989319) (lf 141303419347121) (lf 123155906297886))) (node (node (node (lf 4764852231) (lf 9298240000213807661152) (lf 4764852231) (lf 4764852231)) (node (lf 105564995961000) (lf 8707854072781503954958) (lf 105564995961000) (lf 105564995961000)) (lf 139103322218715) (lf 141304358887615)) (node (node (lf 3825410057) (lf 13960110160) (lf 3825410057) (lf 3825410057)) (node (lf 4094124061) (lf 140752387571806) (lf 4094124061) (lf 4094124061)) (lf 7181492323) (lf 3277083)) (node (node (lf 122608365592719) (lf 96766150443016) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027736550504854511682) (lf 9445723861019995635772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507057873125) (lf 3383707)) (node (node (lf 11879653543) (lf 6493992581253686394892) (lf 11879653543) (lf 11879653543)) (lf 1712209) (lf 2056403) (lf 139650862661696))) (node (node (node (lf 9740061028098481635332) (lf 1062947927477813256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846777897163571364) (lf 90170691190816) (lf 846777897163571364) (lf 846777897163571364)) (lf 140202833862871) (lf 70927023743041)) (node (node (lf 6862900449933387776138) (lf 738678307805233184) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592303) (lf 8117360113933724549152) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3375425)) (node (node (lf 53330676293657) (lf 7674584199774221926408) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646729) (lf 9445795937305731367006) (lf 1646729) (lf 1646729)) (lf 69826438324271) (lf 16107266160)) (node (node (lf 1342130966965370914) (lf 7674737324360576057356) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 5839151123) (lf 16443547861) (lf 138554572243056)))) (node (node (node (node (lf 548883) (lf 9150593952646429409308) (lf 548883) (lf 548883)) (node (lf 7315365901) (lf 103363622961166) (lf 7315365901) (lf 7315365901)) (lf 8120885333) (lf 17114816699)) (node (node (lf 1216014782356905990) (lf 1071933684510515212) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543129) (lf 114361021104176) (lf 4362543129) (lf 4362543129)) (lf 53332689952801) (lf 9482770506747171700960)) (node (node (lf 121508719730843) (lf 1112519961656279088) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862469153) (lf 8191246171619522560036) (lf 70922862469153) (lf 70922862469153)) (lf 16175128745) (lf 3277145)) (node (node (lf 3557105701) (lf 8190993956846249820172) (lf 3557105701) (lf 3557105701)) (lf 14027432077) (lf 16175194349) (lf 105563317338136))) (node (node (node (lf 2483134469) (lf 9150666030031676768320) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410598) (lf 7305649321597894688782) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14832853147) (lf 9445872513900345131228)) (node (node (lf 10268893331) (lf 1153019920428040206) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 129755660517446) (lf 105016045559963) (lf 105016045559963)) (lf 141302345490593) (lf 3260685)) (node (node (lf 86441664369572614550798358) (lf 6493884492663606050824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 581699) (lf 8707755012281399296048) (lf 581699) (lf 581699)) (lf 909419) (lf 3195245)) (node (node (lf 15503515811) (lf 6051225687487578062860) (lf 15503515811) (lf 15503515811)) (lf 6375989263) (lf 16174948529) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 9372063014101892137072) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564880040) (lf 9445732842930482954254) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 139103322218701) (lf 9445881521099734106302)) (node (node (lf 101165808427158) (lf 14899634270) (lf 101165808427158) (lf 101165808427158)) (node (lf 8389140541) (lf 7305649328194964455450) (lf 8389140541) (lf 8389140541)) (lf 15504007331) (lf 3277089)) (node (node (lf 8191210140627843104910) (lf 120955406614536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963883583378350214) (lf 8781641079862801956934) (lf 963883583378350214) (lf 963883583378350214)) (lf 1080994218402152652) (lf 10201686040)) (node (node (lf 11879653541) (lf 8707601870102859120652) (lf 11879653541) (lf 11879653541)) (lf 1513271053890756686) (lf 1728691) (lf 16107765872))) (node (node (node (lf 900803497552822404) (lf 806222408020246540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123072213014) (lf 114359947362336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 70926621089889)) (node (node (lf 8043618172539877081226) (lf 846775147242684452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 8707800039481580060704) (lf 8523341855) (lf 8523341855)) (lf 1876133) (lf 3227975)) (node (node (lf 88521357631641) (lf 7674638242969750470664) (lf 88521357631641) (lf 88521357631641)) (lf 876635) (lf 9372026984762366017742) (lf 1134990678310223896)) (node (node (lf 892977) (lf 8781541968785162420236) (lf 892977) (lf 892977)) (lf 14698602707) (lf 974951) (lf 139654889193596)))) (node (node (node (node (lf 1204357) (lf 963880283097710638) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 122055320911886) (lf 61026184060943) (lf 61026184060943)) (lf 8120868889) (lf 68726792364093)) (node (node (lf 783713206178758790) (lf 1153019920293822476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526453) (lf 130853695766576) (lf 12953526453) (lf 12953526453)) (lf 70925010313297) (lf 9482761497348356702400)) (node (node (lf 121508719730829) (lf 1062963873282097232) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197744801) (lf 8781587017975575740452) (lf 141300197744801) (lf 141300197744801)) (lf 16712081609) (lf 3342685)) (node (node (lf 810740302977712260) (lf 84671790792716) (lf 810740302977712260) (lf 810740302977712260)) (lf 15906611405) (lf 16175194321) (lf 86871887822876))) (node (node (node (lf 11074117765) (lf 1008923977697722454) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 7305703364793423233038) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14698569883) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 12013830180) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 122059750096976) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 141302345375905) (lf 3244303)) (node (node (lf 122606352326811) (lf 8190984947447971807240) (lf 122606352326811) (lf 122606352326811)) (node (lf 14295834757) (lf 8707800048277673082928) (lf 14295834757) (lf 14295834757)) (lf 16040943843) (lf 3195253)) (node (node (lf 1384489) (lf 8707556834106585333772) (lf 1384489) (lf 1384489)) (lf 16040730831) (lf 111830139851395718072385586) (lf 13423247412))) (node (node (node (lf 13355835527) (lf 806221308240166920) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 90170288537626) (lf 417827) (lf 417827)) (lf 9298167940976811344076) (lf 2105473)) (node (node (lf 1269787) (lf 15973376110) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 8191147086930162090010) (lf 139101174472861) (lf 139101174472861)) (lf 1603340847750594596) (lf 3195179)) (node (node (lf 18144022470681) (lf 140746616209416) (lf 18144022470681) (lf 18144022470681)) (node (lf 14027399367) (lf 9445723872015111913552) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 10603749406)) (node (node (lf 12416589993) (lf 7674638245168773726220) (lf 12416589993) (lf 12416589993)) (lf 132506252353737) (lf 7852564565) (lf 131955757547606))) (node (node (node (lf 900812294652502148) (lf 1112473779751305228) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1515671) (lf 130852622024736) (lf 1515671) (lf 1515671)) (lf 9371954918371161129118) (lf 116061638510497148122693696)) (node (node (lf 51129505521691) (lf 1062939679261089828) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114341567) (lf 8707863089876363362336) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3162443)) (node (node (lf 123708011454617) (lf 8707854069482969071624) (lf 123708011454617) (lf 123708011454617)) (lf 1925325) (lf 9372026984762097385646) (lf 837756401438113822)) (node (node (lf 499725) (lf 8191345237617185357836) (lf 499725) (lf 499725)) (lf 14832804051) (lf 2023655) (lf 7084333434206809341976)))) (node (node (node (node (lf 1335431) (lf 1008916279774150708) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 6493947546356924235790) (lf 97318524477583) (lf 97318524477583)) (lf 1794139) (lf 139105067049149)) (node (node (lf 7600842271574514024582) (lf 16577052686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526441) (lf 120958896275516) (lf 12953526441) (lf 12953526441)) (lf 6510223393) (lf 3178761)) (node (node (lf 990895282651873420) (lf 1112518865231642718) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728417) (lf 8781650068370359042084) (lf 141300197728417) (lf 141300197728417)) (lf 1080990369708572840) (lf 3293535)) (node (node (lf 1026919682161262724) (lf 103363488743436) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5436465223) (lf 17248952557) (lf 117658213859356))) (node (node (node (lf 1006706695) (lf 8855446079352376918102) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688745) (lf 7305757407988951777294) (lf 62125695688745) (lf 62125695688745)) (lf 12839492374438441861204) (lf 115457138711704186634747966)) (node (node (lf 7895918115861830975622) (lf 12616958003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 129757136912476) (lf 1548349) (lf 1548349)) (lf 9445746397716005126304) (lf 3358995)) (node (node (lf 122606352326799) (lf 78074452492296) (lf 122606352326799) (lf 122606352326799)) (node (lf 125358017413252) (lf 8117459208518689669180) (lf 125358017413252) (lf 125358017413252)) (lf 68727060930667) (lf 3219847)) (node (node (lf 10920724715757726105608) (lf 8117288045344570212364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13893165199) (lf 2007251) (lf 123158187999296))) (node (node (node (lf 1122313) (lf 12013600776) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 114359544709146) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 70927023808625)) (node (node (lf 10404224882845128286226) (lf 999897533902471194) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9298023808194401697948) (lf 6493992592248802672672) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1876195) (lf 3424567)) (node (node (lf 53328528793625) (lf 8191075019440519381000) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912455614601) (lf 8707863122861712195676) (lf 114912455614601) (lf 114912455614601)) (lf 69826572574823) (lf 1638539)) (node (node (lf 385059) (lf 8781442889593360089100) (lf 385059) (lf 385059)) (lf 1080987069898670284) (lf 16712114389) (lf 139653010145376))) (node (node (node (lf 1155085) (lf 846775145632071692) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 114360215797796) (lf 1564839) (lf 1564839)) (lf 6510338141) (lf 141304358969537)) (node (node (lf 33537319477261) (lf 1071955128611618852) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819226783) (lf 7305703376888051138596) (lf 12819226783) (lf 12819226783)) (lf 15504007367) (lf 3342667)) (node (node (lf 1008911880453079192) (lf 9445795890026731372552) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1695883) (lf 62129856946257) (lf 1134993976845107230)) (node (node (lf 3288637453) (lf 8707863078881247084556) (lf 3288637453) (lf 3288637453)) (lf 5839151175) (lf 1153058410315284664) (lf 1008916277895102488))))) (node (node (node (node (node (lf 155655) (lf 9150666008041444212760) (lf 155655) (lf 155655)) (node (lf 4093943821) (lf 87970459942926) (lf 4093943821) (lf 4093943821)) (lf 1108007568553951382) (lf 16980598971)) (node (node (lf 112160656171146) (lf 1112511163147206668) (lf 112160656171146) (lf 112160656171146)) (node (lf 2023575) (lf 140748495257636) (lf 2023575) (lf 2023575)) (lf 8657838175) (lf 141304224555201)) (node (node (lf 121506840682651) (lf 936847140595564592) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221944865) (lf 8117414159328276348964) (lf 35738221944865) (lf 35738221944865)) (lf 16175128805) (lf 3293521)) (node (node (lf 15235063971) (lf 6493893502061884063756) (lf 15235063971) (lf 15235063971)) (lf 1712333) (lf 70926084186193) (lf 85772107743256))) (node (node (node (lf 1089541) (lf 8855446067257749012544) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 8117288046444081840142) (lf 131403384938639) (lf 131403384938639)) (lf 14967087323) (lf 139104664527037)) (node (node (lf 2080579607) (lf 990890333842407438) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 114362497499206) (lf 1531963) (lf 1531963)) (lf 123710025212065) (lf 3178765)) (node (node (lf 18144022421519) (lf 5682227753418909384712) (lf 18144022421519) (lf 18144022421519)) (node (lf 9445602264933595480224) (lf 8707709976285125509168) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7449976939) (lf 3408231)) (node (node (lf 11745435815) (lf 129751768203276) (lf 11745435815) (lf 11745435815)) (lf 7449731143) (lf 132507057660081) (lf 95668786282536))) (node (node (node (lf 4765048839) (lf 9372026976508780085344) (lf 4765048839) (lf 4765048839)) (node (lf 1080969475564880040) (lf 9445723835731228196878) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 88520954929289) (lf 13959618640) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860061) (lf 130857722298476) (lf 68723570860061) (lf 68723570860061)) (lf 15504023779) (lf 3440927)) (node (node (lf 7010483411371519295630) (lf 103363220307976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12027664488512300269574) (lf 8781587036667273412678) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 139104396091621) (lf 3408255)) (node (node (lf 11342766217) (lf 7305649320498383061004) (lf 11342766217) (lf 11342766217)) (lf 1513271053890756686) (lf 2056371) (lf 14228717652))) (node (node (node (lf 1188972293469052934) (lf 1112518859460280328) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1098981675520925874) (lf 96767761055776) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 123710025162911) (lf 70927023611969)) (node (node (lf 8043492070650799079562) (lf 1062937480237834272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523358271) (lf 8191147090228696973344) (lf 8523358271) (lf 8523358271)) (lf 1941733) (lf 3547567)) (node (node (lf 10625756950164884652056) (lf 8117306057544056471560) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027399305) (lf 9445804952201567518828) (lf 14027399305) (lf 14027399305)) (lf 110620845065368920025317422) (lf 16644137080)) (node (node (lf 401445) (lf 8117459182130410602508) (lf 401445) (lf 401445)) (lf 14430150867) (lf 16443547829) (lf 139654083887216)))) (node (node (node (node (lf 9518817198302440767492) (lf 9371954881531346681884) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 5839167513) (lf 2072701)) (node (node (lf 1216014783430647814) (lf 1071933685114978316) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120705081) (lf 120958090969136) (lf 8120705081) (lf 8120705081)) (lf 6510321745) (lf 9482770506747171700928)) (node (node (lf 103914654638221) (lf 990900781685899334) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 8707755005684329529380) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16712081637) (lf 3178845)) (node (node (lf 6778331173) (lf 8707502790911056789516) (lf 6778331173) (lf 6778331173)) (lf 1810637) (lf 141303419363565) (lf 13423018008))) (node (node (node (lf 9463472261) (lf 9298239982621621616704) (lf 9463472261) (lf 9463472261)) (node (lf 1071953480082833550) (lf 8117306060842591354894) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14967070931) (lf 9445872513900345131196)) (node (node (lf 10671562903) (lf 12013748250) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 130855172161606) (lf 138001528627387) (lf 138001528627387)) (lf 141302345474257) (lf 3326221)) (node (node (lf 88521357615255) (lf 6936606350433440595976) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369609417) (lf 8781541988576371720240) (lf 15369609417) (lf 15369609417)) (lf 16040960235) (lf 3285391)) (node (node (lf 11745419399) (lf 6493947545257412608012) (lf 11745419399) (lf 11745419399)) (lf 7449731087) (lf 141303419117745) (lf 138549740404776))) (node (node (node (lf 13355786375) (lf 9372081028500401651824) (lf 13355786375) (lf 13355786375)) (node (lf 131954281685160) (lf 8781713106670514438158) (lf 131954281685160) (lf 131954281685160)) (lf 139103322218653) (lf 9445881521099733975230)) (node (node (lf 101165338640520) (lf 15839158380) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472891) (lf 8781388854094412939290) (lf 139101174472891) (lf 139101174472891)) (lf 1053968771944571042) (lf 3326241)) (node (node (lf 8191210140627843072142) (lf 122054918258696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177416278150) (lf 8707863110767084290118) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135039063399416012) (lf 10470121500)) (node (node (lf 101716168319113) (lf 8781388846397831544844) (lf 101716168319113) (lf 101716168319113)) (lf 1513271053890756686) (lf 9224480056518695862450) (lf 16644636792))) (node (node (node (lf 900812293645844612) (lf 1112467182681440268) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515699) (lf 120957017227296) (lf 1515699) (lf 1515699)) (lf 9371954918371161194702) (lf 70926621089857)) (node (node (lf 1286173) (lf 891811143516471332) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 8781587015776552484896) (lf 12953575611) (lf 12953575611)) (lf 134706081079461) (lf 3260743)) (node (node (lf 123705863954589) (lf 8117360100739585015816) (lf 123705863954589) (lf 123705863954589)) (lf 1486246157188972610) (lf 9372026984762366017710) (lf 864776899690758172)) (node (node (lf 499749) (lf 9445624755439914237964) (lf 499749) (lf 499749)) (lf 14430134419) (lf 974935) (lf 7084261376612771282968)))) (node (node (node (node (lf 1335429) (lf 1008916279371497518) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 129751902421006) (lf 3154436111) (lf 3154436111)) (lf 1549291054145634328) (lf 114852675792889672658419772)) (node (node (lf 927828394254614662) (lf 1152998479011700748) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416622761) (lf 140749300564016) (lf 12416622761) (lf 12416622761)) (lf 53332555735073) (lf 3162371)) (node (node (lf 846764701413228684) (lf 999920075568562268) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171377) (lf 8191345250811324891172) (lf 106115557171377) (lf 106115557171377)) (lf 16174882985) (lf 3162463)) (node (node (lf 1026919682362613922) (lf 87970325725196) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14832738445) (lf 16175194289) (lf 102265050841116))) (node (node (node (lf 1155205) (lf 1080981571735781462) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 7674638246268285353998) (lf 1450033) (lf 1450033)) (lf 16846119067) (lf 9445872510601273245884)) (node (node (lf 14429642899) (lf 16577232932) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 129756331606096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564942032) (lf 3260687)) (node (node (lf 88521357582479) (lf 8707493781512778776584) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369674885) (lf 8191345257408394657840) (lf 15369674885) (lf 15369674885)) (lf 16846282987) (lf 3252619)) (node (node (lf 26940786647049) (lf 6051252709085342334988) (lf 26940786647049) (lf 26940786647049)) (lf 14027448463) (lf 2023669) (lf 105565599039546))) (node (node (node (lf 13355901063) (lf 630578722608611336) (lf 13355901063) (lf 13355901063)) (node (lf 417811) (lf 96767358402586) (lf 417811) (lf 417811)) (lf 8265136760400524181660) (lf 70927023841401)) (node (node (lf 32437673631771) (lf 16577839214) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 8707755000186771390490) (lf 139100905971869) (lf 139100905971869)) (lf 1603345245797105700) (lf 3391797)) (node (node (lf 35736342749213) (lf 6051225685288554807304) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646791) (lf 8781650092559614853200) (lf 1646791) (lf 1646791)) (lf 62129856929895) (lf 11678081070)) (node (node (lf 11879653513) (lf 8117360102938608271372) (lf 11879653513) (lf 11879653513)) (lf 8855446076609906966728) (lf 112434676557187076642734132) (lf 125359358771296))) (node (node (node (lf 1155211) (lf 806234502648332300) (lf 1155211) (lf 1155211)) (node (lf 1564851) (lf 96768029491236) (lf 1564851) (lf 1564851)) (lf 9371954918370892693662) (lf 141304359002353)) (node (node (lf 33537051025421) (lf 1062947929356861476) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 8781713116566119088160) (lf 12819325103) (lf 12819325103)) (lf 61029808365639) (lf 3195211)) (node (node (lf 864779649745649816) (lf 8781641045777941495816) (lf 864779649745649816) (lf 864779649745649816)) (lf 1679499) (lf 9372022478413690945710) (lf 864777999202385950)) (node (node (lf 892989) (lf 8707854071681992327180) (lf 892989) (lf 892989)) (lf 16443482325) (lf 2023639) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204363) (lf 9372026952319524274228) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 7674539167076483022862) (lf 131403519221927) (lf 131403519221927)) (lf 6376104027) (lf 141304224653533)) (node (node (lf 10109185075051814371347) (lf 806229005224329230) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12953526425) (lf 122058407919676) (lf 12953526425) (lf 12953526425)) (lf 8657838113) (lf 3211529)) (node (node (lf 990895282853224588) (lf 1112519964743286878) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115288670369) (lf 8781713118765142343716) (lf 106115288670369) (lf 106115288670369)) (lf 1117019166727536808) (lf 3318163)) (node (node (lf 1026919682362613892) (lf 108861046964236) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 6376005711) (lf 16175177937) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 9371954913417183887446) (lf 4764803079) (lf 4764803079)) (node (lf 7583703081) (lf 8117459183229922230286) (lf 7583703081) (lf 7583703081)) (lf 12839366271999406669852) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 12617932860) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 130856648556636) (lf 4362575931) (lf 4362575931)) (lf 1153045214564843680) (lf 3391763)) (node (node (lf 122608365609119) (lf 6051171642093026263048) (lf 122608365609119) (lf 122608365609119)) (node (lf 125358554284164) (lf 8191246184813662093372) (lf 125358554284164) (lf 125358554284164)) (lf 8389501035) (lf 3375485)) (node (node (lf 10920724719606218145800) (lf 8707583855704349605900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16040845519) (lf 2007219) (lf 131954281152576))) (node (node (node (lf 9740061028098481635332) (lf 806234502379896840) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466515) (lf 120956614574106) (lf 1466515) (lf 1466515)) (lf 105785658228184424664186958) (lf 70927023808609)) (node (node (lf 10404368998033204142098) (lf 1062947928685772826) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1135012671898730652) (lf 8707601881097975398432) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15369789605) (lf 3522871)) (node (node (lf 53330676293663) (lf 8781370829800298774536) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512009) (lf 9445732885811436437596) (lf 13490512009) (lf 13490512009)) (lf 62129856897071) (lf 1638467)) (node (node (lf 483375) (lf 9445525676248111906828) (lf 483375) (lf 483375)) (lf 1080987069898670280) (lf 16712114357) (lf 131956697071716))) (node (node (node (lf 147336437276676) (lf 1112492471449255948) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564823) (lf 120957285662756) (lf 1564823) (lf 1564823)) (lf 53332690051153) (lf 141304358904033)) (node (node (lf 51129505521677) (lf 1071946879254511652) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325167) (lf 7674638258362913259556) (lf 17114325167) (lf 17114325167)) (lf 16040911047) (lf 3178833)) (node (node (lf 1008911880453062808) (lf 78074720927756) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1925339) (lf 62129856946225) (lf 1144001176099864606)) (node (node (lf 7315267621) (lf 9445732841830971326476) (lf 7315267621) (lf 7315267621)) (lf 6376054855) (lf 8523849851) (lf 1080973871933161496))))))
set_option maxRecDepth 524288 in
private def p20139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11de23b8541090a123c5af454188ee2d5423e8b5888ef121c24d849116a511ce037806d05460332236c13702760a22234c033067911960d18b68870300e419f437788ee0de4239430f86f60dfc23842ef816e101a176c5f305f62ec2173c5f30c9d0b1e12c829904cd0ace03082ab8d621cec34e429f8b520f720a8c27504e20542146c4a708b1059637e836e82c30f240afc6af0dc61c220adc5f10bf905360af877282371cdc35040d781ae1da408d814d02a60b540ad83268237046c0a68153051a05840adc165029a054c33d815b05dd0a360b280d707020ddc159877082cb035c3b4811b029a054c3438161851a1d4a0afc1df0ee9046e0a681531476057c3a7815902aa046c3b1874d094a0a7c176415f9476053406b815f02a6056c3b482d50cf60c9a0afc14d01ae178c3b4415b87020df423a816108dd055e39e872c829b05340ab815b02a601ec03c838102920df423780bb05ce1d8c3ad8165019a1d320adc0d70ed2056c0ab807b02a601e40a4846705ce05340af8a970d061d9c163874c82bf19545de815d8be217620adcbdb02af053406b815300f601dc0ab815d02b61e0c0af877682b72a5c06b838106fa0aac51d84790ed619842fb815b0ece0c3c3b442ab8efe1df4330877b0be20c3c0ad415d82ae2a5c0a6838106fa11d451d87790eee199c3bf4157829a0e041be82ab02a601ec03b82ef02ae129408c414d8a82035c0a9815d08d205343b4867908d905360a9815d08d2035c0a68679095228ec3be414d81ae1da454b85f3061e05345d6876682bf28ec23684a3023604643b7414d81ae054c03d807908ca19dc33f87830f0a057c3b6814d0ef915060ae815308d2056c3ad446582a6119423480d70ed22f54236c153177e1302232ca97093e11b43c0430f854a1762155c47505dd058603d807905e602ec0a3415d88da1d6a06bc0d70ec60584155815d0e990aae177816101ae054c15542ef82a601ec03c814915a9057603c815300f605743a982f3028e02ec208876085570a7c15580cc8567116408d42ab8042004c00c837d01662e620b0c0d702a61d8c3ad8bc102ca0b9c3a680af0199035e06b81610eb5035e06b815305660ca417782ab0eae077c3ac42ed865209fc06642b381ae2a5c150829f056628ec3b3874d0cae1dac23282c788261d82159c30f0ea50aae03c82f11765035e0b080d70eb5046e03d807717b226bc07f8ad281af1a2434586810caa0c3c0a9807b00ee1d4c3b587650ece287451d85eb05da17fc2e884a50c7e1d0c3a387450e821cfc370854102360acc3a78759058e094c06b82aa8a830af42a08616861f05840a9807b00f20524233830f0ec21d6c1798689028e1d9c05784130e990c3e0a98161051a1d6a173c07b00f209d41388146851b01ec03c8bcc82c3054c0b08a970cb60a34234876a851b2f5c3a941618caa2f5c5e9815300f601dc03c875308d2052422e876b0bd617fc5ed82e70c7e1d343a18161051a1d143a786e502360af41874bdb80f6054c03c80af028e09c40664bd981e203d44eb4bd797a60c0c0a9807b00ee048408c815697ab0f543ae4bd397a6129454b866b0cd21d943b385150eb92f4e5e98ad58ea628ee03d8079143a2b540918a3a943b01ec03c8125025228725e9c15300f601e42348149094a2a5c32d876a97a3109409580de979f09fc1944bcd85e60ca413a8146979702ec5e4c3e708112f1e37687370d692f1638b873b0dfd2f0e234875288db054c03d8021002600641be8079178205242368301028e2e643b181650e992f063a9815f0ec5056e3a9815b0e991db63c281650ed92efe22781578e9e055c3a94bbd8eb61d9c330876a977726a45dcc0f114c5136e26d85ce976f0bfc2b84b85837609b45c286d0975b1d6c33787648c0317cc300864a82af055c3ad45e3889e05cc5d642d384b20b4c14a85e304cd2eb603d807717592ed60958a5297670ca4139822a88d301ec03c8469029109ae12c826a856701ec12d82b28e67096414a8266829b02bc18081468293052413f814c8d37296407c8a9c85670bbc15945b58d361ccc2da46d78e821b5a5d8c60d0c9d1b6634d86d904d91c963a28724975f03fc5294bad85aa046a5d5c5e704d12ea607c80f114dd09a612c8268974f07c40f989da8c6f2c0c0fc89c484631804326422f845e09f411841b3830a06ca319c42d01cd099612c82648b7318dc2dc86328573096c30382b8909b17dc05983e7080d18d612d82b28657178431a40d38b7217141fc40cb81a609d40654327865609c4193484b9056211c3378848905b20b4425865b10992e96088803701052e8e01a8b76974301dc1cc803501092dbe01b8b6e973f01dc01b839301092e6e5cd827f0ca12e7614e82a302f92e6e2f984070b8a192a5ccc0af015a11c41c08024972f01e404c4b7780ee2dda389c72f0e252e5629783849727169c1ee46d58e7a1b525c8c215011d2e3e1db83da971b10cc1c24b8b876a16541ed45d98bb217f25c4c1d700dd2e1e14f83288dd31cec3744b858e8a1b625c1c045011d2e060e9806e96ff0ed41ed4b7d8e761ac25bdc0c705112de639d86c096ef0e3404243e1876e02621efc3df06e20f825bac3bf0ae92dce2fa81a905110ade17d860d056d2dc61e1809c96df0e4c19e4b6d836214125b5c1d5038a0a225b4c4c309f1) (ReplayFast.packedGroup 6 0x313e1c884e708d1302e0188c0a989b04f41e0868a81330f0c04c846d0d15312e259845897a30f0c5e84c498a66311e29885ce988b098410784f50ae1310e1ff8346988309fc1184c2980f20f0c2c6852f09d230a261fc52d0db530f61c8838498770eb456a4c31872230c261ccbf50556017a61acc350b9d30de0c38c3589fa133a619c29b02b5008e0118198986313c45aa42678536099a617c261178e2e0a614c4fb185130b621a85ce98572da41128099027604dc2368b6b063e0932614c3950a92189437383848c1b0fa430647c987fe1f22603c033180d1d661ca86538c3e1522306c6050eb1139601c84f106810bee17d860d0ca5136e27284da984f08445c14c25875e086c56a4c2386e20dec2a64c21812e01441444c1f87ce101a60ec52f0b2215325fac3af17e9306e297858d0a9930661e084748e670e542d081cd09d2154c12781970c4a1cca163c5e9058d305e20f843e96f703245bd4bff883e2ffa60ac74700fd304e2d08c1189d21532318c5e10c61303e374869c981b0e442d084e70a99302e0e9806a98130fac0524c0786b2013c0364c058c8611ba601cb7d0119199e33386b70119300627f834a97ff11f421f4bfd877e2e325fdc84d06992fe634e86e9068d2f065e0806a97ef0e4c0434bf5807a2e4227dc18709f52fce191817c97e317441ab8011067d2fbe2e286fc97db075c1264beb8646166412644f389c613cc2e74be98866193a5f3cb7908462f9c06f474984da1d225f3c00d0d7d2f3601e806086270c4c5e64be5805201fa5e8c225172d2efe1ff8738973700f404644fb89be13ec2674b69844a0f0c04d4ad5807a023a3a5c60d05f60ad23a2c21517051d060958bd10e7f001c046473d89fe0d3a39dc0550ba11ce602283468e6f0ef402a80968e6b2df4047472f871e11a2391c029177d1c7e1e0873e8d5f0e743574717873a0f2a327c3bf0c9d11962f684648e1b079c5d3463d8be62e6a2f5c5ed16d113e62f684f8869317ac31e4345865a0d12130c32d069109461288260868f0cb41a3460784b6181a371c3c115a917461dd85d08d8b0efc362426d8e7209b235dc6e30d75175e39e85d68db71cf436d400f8e7a003a34cc7410d311c2e3a08722813f1d1404f46fb8e3e1d2a37cc72f0e191bde39b870a8ddb1cdc37646bf8e761afa34bc73b0d2d1bd639d87168baf1cd42eb436f8df60dba36ec6f906dd1b6e37b836e8d7f1bd41b7426d8dba09b235ec6db04d9027e35e809e8d331afc04f400f8d32003a34bc697001d2e0e1d48b8285df0fbc17742318be608c2319c07b0c6503a603d80e881cb01ec07240eb80f603aa076c07b01d9025603c809496e301e45b8409d80f20272325c5f30c950aee12d82ba8ca717cc329464d8be61932073c07b01cd020603b80808ca317cc32840a584be0292133c25904cd2db62fa8b6c8a0b17d4282418984ba062204bc079012d0f8603c83e0810b01dc042408380ee020a202c5f70809101e2fb8406881717dc2054099878602625f1c3b70d151c6e397871a97c300e41c783f709e60d025efc3bb07091b9e21586e697bb0ffc1b783470dee1cf43754bdb843a06ca5ecc079026218cc0bd801b01420c4c18f809517af087414447318e3e1cc25eac4dd09d6173a5e9c63b0ad115061e08427094e15025e6c31f17812f2e022832d0d3e1acc375806100c60234047834701520ba40d08bbe9783012c5e04bc98626088c1264bc1809a0a225dfc67900c22e161488b84977b0efc21384a708e11d5e03b839702221d5a207c40f00c11abe01486ae8d4b1b8c35246af80fe1abc3718709079501d60eb807380e6004403a4bb3871212bc1ee4bb18c2a11025d6c03f0cf12e96061849302d5067e01f8a3a832f067c00b8196813301e4029822701311b9e21485ce8dbf076414446cd84da1b9c36f46c38e7a1b0a351c6a30d992e662918521098e14125afc38706752b5603c843302822b52354c73d0d512d661868aa496ab00e419e42b784b60ada578c42708ad2b56073801b012d2b4e354873d0d3e28ee0618060810f01dc0434a1d84062b1a394c7390e511efe1f385ce8f1b07a454d478581861e32351c72f0d451e0e32485ce815f02bc23947818f7e0f543dd477f8186019a3bec43f00d31c44380406780d20004033429f870e0a7a3bdc3f707ea1daa3bcc6ad0e8605aa3bbc5f7179516562ca83d6881311bc2fb80bb08111dd61b083d8834f069c116473f80f21a1c238809707ce1cfa15ac25b05691dce2d483d68ee30e5c03b8ba48d831b0439d86c8851b109c146476f809200bc03746cf8dc61b3a3b6c5f717911dae29b85350b9d1da63098b4a813701e404d4767802200740cc4765871212c41ec464f895a193a3b0c6430ae51d662f085ce8c0f181c15a4757805e020a3a9c4b507b91d3e25483dc8e8f1b8c35747438e5e1b32388c73d0e211cfe02884088e5b10bc37ec5f708111b9624e83d08dc3109c23a46c5884e190c25284748d63040422046a1872600dc276833c8d1701e402480968d130e5c03c811101051a1e2fb85f308f11a062fb85f308dd19fe2cb85708cf300a403146678e5e1b12327c64308e918fe01980708c2f013c1ac834e8bff06c41164321862a0c8414445fd84be097401245e3891e127457845d9891e27d22e8c4ff06ae0d3a2a0c13d08e1)) (q (ReplayFast.packedGroup 6 0xe6c1c3835515960d3420083f90bca0cf45b78d65807226a41058a849597050c55c8355070e034c6ab8ac7157e0e6c008804f067a254c2f283f908020d2c28383d7095612a453a80cb159634cc0618d618c2220021f8c0a307e1355e0a18ab907160e6c1aa83db0286167c55c4c018bc20fe20a1c143152a2e7c0f589a8854f12740618c0107a1050e0a18243973e26a20a1cd671aca0e7455783a3143201541e2839f1aae0e6c46a88d703ea2a8c39b8b97028635845eb824304c632720f2c2a7041e07926b3c1f1150935960fc8ac69ac718842a54d6191aa235c5eb81f503e22a8c54283170392093a64fc427094a327a6afc73708ce1f2a6aec35716a9356e09e873698630d5c6184d5982821cda6abcab507422b0a62ac38d18a935560148d4c9aa70e4c19d43cf89360f3a6a8c0370681353e38283c898031af403347a180aa0ef41a6479d877630023cdc27f04e20342206c7a10f3610343ce4d4d807a0e8c65fccbf00c1352e0088c649a930e3c1a04d4782422dc26a2c39d1a8712741e44d41891a0f2269fc3fb1a7b0ea439c4d3b87460f2269cc12b173534de1c783389a6b0edc04b4d33889217843164d31872e04540414c998dfa32642034d2f80720d02696c39f090a0f22695cb0913b5343e68789d28163044c16f40ad816202b40124d298746023a159c03d0566023a693c6ff07951d065bc8b7d075a1d02692c03d008a24c2593c5e904d12bee106820b15f52c265848b27040e2c0a584c20103fa2c22691c1fb139934861d180909a3f121468ec39f079d346e1d183ca9a330dfc1bc8d178bea17cc2b64d158056344e01e806280af015c1a74d1180b617f2687c3ff13b1343629383a10d7d300e01e8c030d4d32ae65583cc9a1704842384d098e7e037a683c70119f9341620f839f0db5340e02282609a030bf41164cff871a020a67ec48f079133ee1c683da99f300bc2a94cf7876e0f6267ac63b08c533ce08a808699e3041c319415f82be0f32391c029007a2b54046867900c20ba4053823903421c8a677c03f068d154e1cc80848a97152c1ba8552835700942fe81ab05111816301860507090d261758348845308a409d809a99db0d7c027873c99d70e3c1c24ce980aa0ef45cb46778cee0bfc2b5823099cf0e1c2344ce58b121c5a671c3a3079632b40474ce187620d6c19c833b0a0e00441a74cdf8b3e33761c583d699b7109c1df838499b316441e1857096eb190c5ba4cd796821c5a66ac21b011d334e01a8084861f0dec187846f06021932615c59718552f660838bd899a3109c5924ccf86fe1532666c70b0da51cce39989469997129460247338e6600dc0424cb79992057c6534733953632dc3994cc98052331e07f807e998b046c0cf4cb7953232dc661c39d198312740cf8cbf8d7a0f2265ec64309820c3a399cb9f0e6530161df8c04996b300c34e436f86de1c4c21e4cb38be2146a60dc5530a9a180c62347338e66251a5a2c4e718351cce3998a98947b0f0409e80968e672a2454d8a3d0e652d0e09e817a94b3187c259845906fe152245ec5c90a711cce54d8cb314b229a454d899d117a0f2423d848f090a126c3998b4516860c8c09a817a917b00fc37f86e904c20d1c2f683ff153e22f43718a0d007e1bfc3818b7d0dd2046c56a808d068e07c410b821901561c8a52cc03f196e267465a8a5901f21ccc54e44118d52104438083c88e6707e40f88aa10e6629e265dc455197314cc29883f707ea173a208c03f082132ce0778cb2996b01fc65a83c908231a9c35586e902361042659ccb3196b32dc65a8700996732dc65983c8996f00a44ce4cb3996632d6354807f133932ce01f869f0dd610460308411068d32c6191824e995f125c09183a319520f22656c6bb0e1132ae35f86fe99531bfc5be8b9a994f125c1e44ca58dfe0f1a35ec6a50e111a6634c86bc9947190c1bb4ca183e229e264fc61f08a932762788196947b0e8c51e4b418dda1c0a59fc06908852c961e0847095d7108c36d4a3d873a0e7c1d08aeb16822c9451e8b3f193704f45b44c19827a3062263c4cb098e00941a8834f07720bba64cc3b9069d325e14c80cc992b10cc0a741658d760592649c3570d4132460158bf8991f06d41244c3f874e30fa646c143012d32260228c8899170ebc0464c898752023236ec6ed0db9321e35d8c5c899b030c2664c858a561b6a627c365189d0be607582f901cd2e461d78b9099070e5c08580829903086c5c14c7f850608b263ec45908ae178430185ce98f70f9c1fc4c79982e317435d871498ef159c39886b8815f02bc0364c7582462e6a266c03d18c106b60d684cd03111b7e0e386de98e70eac35f4bd7812e2f5c5cb4c71844e08a41444c6f828605141444bd785fa2f5a1f7c3ef0df9305e2418c1698d731ac0cf4bf9833e00fc1d283ff17f131b6213845498d71a7c3548be498d30144029828898b30e4462c4c678e9611e2360c4230246037c360816695a700f456946678846048c33380de98cb00740cd41bf8db21b440df4c6388f211c432184c098c304a42448c5d02ce1d0c35b4c5d875a317262fc0cb0f0d3176094808c98b7032c3c74bfd8a5e181e03d8bfc85f30be43034c5989e2307262bc0c317991cf61dd873c8903120421e4c55805e020a629c39918a300d40414bdf8a5e2f7a619c5df1865) (q (ReplayFast.packedGroup 6 0x383e1de8e0e839f0f040a081cf01d9387e21180f5087d14062118d8f1a1a1bfa0d9c5010365387621680e898fb31f41c24d018e6e34046744baf8442026c179824a97532ea45d78a5e9c37065c169824e804700540114e1984b209740ce4c8d80a2323270bc42301f2110270ac5f30bee04f423c42e386320b8a709c37306fe153a5ebc05317ad384602a8737026e2f5a707c5f50bee01541a94e0d826203a210ec5a109d20734659819704b208721e7ca6f020629a2114c3a10b020f3a09dc2210276025210ecc2304520874705c221053a382618f81d5049d08a65cb809b0492014409d8b6a817308945b982290a5e0f0c2c885730172092c2e3832305cd381e315854a9c0b17d41a94c1781fe305a701c3950a920dfc22a47ed86e21fb2700c3a719dd1d862d283c1044a14bc3b04dff884a1afa639c41f0a5a31ca6b5c5a11ad537f60e4826281c3109409280e09bf7097c12d80ea9a3b0e840a14c2d8782050404b41cf8036025a035c1cf00d510de21b8c2c99b3123468e4c218e0235e20afc15f00fd2dce1e0813d0135098e131819688db0dc41bd8550853b11b461040b9844a0f0c2978cd917a215cc124824b013602e4180829d16e532ce2fa8cb29bf316046be4df7872a18ac089828c97a70eac5e94dbb8c761f9a2e0cdbb0dfd15961b58564898f1704263466781ea199a360c0f50d811c7e39b871e85db18041764c878752321a6fac39d194d29661ca8a5897130d9c5c44753871a1d4a09fc4ad027d2efe1d48bbe95f7081457d4cd9844a336204fc257013d37ce1c38dbe9a070ea46814cf3872e33ca114c3c304512fa609a8be89b330e5c6cc4d53806e354a6a8c3931aa12c9e14c8b269be302cc3b644fb8a6a13ea177c5f705dd1fb61bd854e8f8b1fac3e286690fd936761ca8d9c9bdf0c641274ded86b60ec46854b93876612ac5c94deb87620d741ed4d3b893a34ea6f4c62b1ba9379e0e98072978b107c23045618ac2118a2b2c41f08fe156c2b28d79178a118a6f2c6110a4e0dba5dbcbb70ad9378e1d8835d0ec9378621384a708ad377e27683809bbb0e4c6694ddb86b211a2673c36319cd376625783d689b710ac26d4dd7873a0e6a6eac42d021a116a6e9c135086604140734dd189460f726e7c3fb08e1176e0ad85bb0bb6141428e4dcd854a056a6e5c03306ca2e226e4c3a319f9103e1d8834c868f103c1a34b9387162e4a6e3c2ab0cf1322e01e8c8a888b11141c24dc596d6093a6e1c39f08fe0f226a0c39f1a8116561da85949b83048404b4dbf87620d541ed4dbd874215f41e54b5586c22d52647c20f191d2d562768b549b770cb420f83a50d7d36e601f8c429b6f0d8466f4db587220d84273833c9a9f10fc1cf87131a9d36ce07c8d0797ca1aa468344e5872213926d8c03306b20cea654c3a31952329a6d7c3a3194d36b61d983dc9b5716b41ef4da987ce101267bc36307b52f8e1c3804917c600cc1b18cf702e201b25bfc41f18e515d62cd8363070e2dfa1ecc3b307b115be2ba837b0add369e1cc808298870e9462142ed8ca20bb417a82de9b4b01ec03b80791b491a1634282a102b936964c281231359368e0f989be98070bfc32842bb85ee0aea35cc3a318062f922f3c3af0d710a5e311845883270a5c2f3819304d136861ad873c9b3f0ea46224d9d8c56153a3b1c7630049366e2c283d0827f191c09f84748e431aec39043098612184c33a4d99822a31426cbc6290b9d364621383b31b213656156822c9b2701540124d91894611d269cc3ad1a71363e24b83cc9b1b014c1164d8b8056067a6bec03f1af90f6625583d89afb35f438b4265853209926c4c18900491ae635c808e9b0f013c037406980d211026c2c3ff0fa1049e1128ce880830104093808c996b32d40304d83824202fc0bc46b98d721cc42b44d8187620d74027834e9aff0e8c01e83cb1afb1af403143698e2e1af45d640df805e2dda045c12302d21b2c36486c316fa02440458369000e037a097c0a1025e039a040c10f010113be02a873c89c313bc27085ce9af70f0404b4d7988fe3472667c373199d35de019833e8cff0f0c112867e9aeb0e842be83cc8e730ea439c4d73893a030c6a64d0b8b3e0e2c1ed4b55870e2d52622c04516fa1ba4622808e810f0e6404340af809202bc5f14c87977e011464386f299c3108c07a80de97630404241841f17612b2e24d83c88eeb0d9423447398dd22df40228739011a0fec685439b807e09820a1c14315722b2c1c4839b0eea128c56183a5075a2abc50c835500aa0d346b987370176101c1fa8ce09ae7050c55c8acb0eea128c56183a5155e0d541cd838907b535c61ad878e9adf128c1ec4d65805231ae07f8c6a95972b2c55783a515860ea450c8143157235944a9804917c631340198363015d35966b2814315720e6c6b7836107b535be5658aaf00ba0e94561814315721dd425583d514ea032c061878e8eeb050c55c8d6507361dd20bec09702fa014402983209acb050c1c38ab895972b2c56183ad143201540a18ab90736359439b8355069a0f9c6b6c0bb080d35ae274854a9acb3594563814315720e2c1aa8d6989ce0ce26b2cd651ad1359e09887369aaf0e1c1aa833a9597355c5658d671ad3050c55c8b5f02860d5455c4c158882305438a4d67958e359601b8d649597355c56381431572) (ReplayFast.packedGroup 6 0x5840a588d48dd7321437548d596d21cdc46a80bd1181058645c8e9f02c2232c6e187010d523ad475bcb9f10e1164674f885c8ae308941e1852f0b2215c275accc910b9058674f8d8901de042c246839f10ba21c40b08be49d67042c6c441cf8866073a758c43301d93abe0868d889c8f112c6c4c42d1bf50b5e0e684e91ad60b5c0cb4c1b872a306c312854a94bf01541de80791c8e0d3c17785031b111d2652f89ca89c7138c29c469582021d22348c6950d2217ec32382889cdf39bc05e81f9133d39be74f8e6f1d5b07e44924ea786ae2c92737ce9f0196030c1ab878e9c4b101c05d87369a8704643c34b2589da2c92670ccb3189132960e684e90a9930866828c2098cf125c6524bdb928607bc4a340bd973e02f234fc14118ce073a05ec0bd0d3e2682401c63b10050b4e1698246964b00e41c7833c8d3f1a7c05e8e1b074f07e455b41ab8866050459240bd874e3abc1d3869f1c36073474f803909da38940658873134e15f438b80c90dfe269437483c11bae380427a83fb03ee1d9c011899d17b637f4637809d017a06aa1d3c69f19c20e9c6a14e458c1e110a6a1ce9f1c3607e44a843a7874e33060148cc099c333840fc8a7299c3386c34f47f7872a391234fc69f14fa3a7c4a18999074e00a46608a648d3f33843fb869e89b710a426d47f78fee07c44cb40c9819236e2402c5ab09ce358a3fbc02b1d591a7e5368ce11a861a7c4d04191900a0b5c0c887f68d3f00ac0cf869f15661aa46644d439a86268473f82071535350e4d0820b156d33867538ce11d3e250474f8925074e3a7c0168e6f1a8533866708eaf9d3e2492670cea71d5e338474f894099c300b473f83a71d3e33846a1cd4300fd3abe74f89251d3e082c4a84e7f89ce39fa756c3a719813aae1d383ff1b7218ec754c6ef0e36117a753ce9f1295395e181824e8dbb0cb420f86dd1b712f8e3088e568e9318542214305860a1d22057cbe3015d3a9603c80491d4700cc2fe4d85897236122abc3450aae347a750c2db05b218ac08c40af80660d8c05740c98dda0322317c5c50c5d02ce059840a9d3f01246e54835907618f441a4d438d52350a0d5c079044206aa74ec8d1119e0a22646c3c11919210631d88409d3700c473a4e9983de278252fc63b13a11a6e3b6845682ef04c40bb417f864612cc0bf40f78d3603dc0818a5e9d2f07c447b4e898a661932125c5a504950ad607680e7020a0ad273bc5a51ced39163158e449ce3188c7224d978c3a365a70ec1f91d11338673889408383070401142d194e603f455041c9832e008c16841c183920704144473f82660ab470e440f82461cfc670435d809e0d742074e95873a0f220d7c1ab035e0a22749c0ff153932860fa8ca09c07187c2598e0292c707d44b14e1b8b4207342748e1b1ad508d613982349c97065c0118ccf05a12db60fa8a9a943f030c539454d8b42152c2a68c1d049e0924298868516da146a138c3b30946392a11ac2710469189e2a58627183520fe0928a1e8f9f0ffc243863b107d10461ce8410882b1f3c20a878e88b70dfc22d4a4b8742292a2edc3df0a420e242578b8b0bb62e626a1c7011a853a46569807e9d070e8c74146138c26110a747c5050a353a361d68cb495e3128c57848fb83e223ea745c1f116310d7e1af834c9d1307c45874e8783e22b7a0b1c31b15f105660ac81631969258e0f889629a37346c2bc8e829d0b18ac1ca85509d07344c6478ad49d0316846114cf5875e10940958cf49cff16847034e7d81fa2a8a73dc129191139e615280cc9c5313d47144c4587520efc62245218bea17c42904e778636093a73ac25904ba0652739c31b1cc1361e1ae8d869ce303f44a3455f9706157c6814e6f81fe2532736cb6b049137461c48dd09cd716ac7334e69832e091c18d8c328367014c0d94e678636091a0aac3a30e021bfc38186a916fa046c5f28b9b02aa2f32125c31b04952fb619185ab17d905de08281769ccb37fc37f4e63883a03b2730c1cd0b56093a72fc3190489397627f879d00ae15b45db84070b8a0b9a72dc04f06a139662e2862c9caf149c2bd8542996b00f465a4e558be615ba729c41f087939465be811b0e450b4616880ea9c9f0de41b983da9c9b2df46124e4b884e1ce2724c4ab07bd0f1e24d8587078d1a4e2f885f30d25088e2d7873c80b316ac1dd84ff00b2015c1118b6a80b316ac02c473d896a0f7a322c6b50dda2efa02cc3bb09fe1cf4290805700b217ec1448223844619142b74e4780aa0d325d9c5a917653916216810d08b10d1e01f83468ee70e24257877298db0e242518c6c9c8703c40b3409980922e02035c04900d6026270ec1071c393836083842d1c193906186816a9c7f061c0124e3d885a03b271dc3a11c7534060fe8b0e970300c45c04081806a02020d8c055077a0d3c67481b11a0137fe1d58dfe9c77149c2b34e398dfa11e2686c48f1a1a15f41d08ca49c5f32147174e379a3e38d65a08c429c67123c2118caa9c6317dc2f983769c5f1c046e14e2d8dbe2dec039467b8cf608c2678c13119e103263818d1e80d700c4064806a9c5731344d24dcf9b9e33ba714c20f0add038607982a901c1351e01d8d469c4f123c1e84b758b262dd2686c4231a1931fe13f8c7e9c4b096412e819a966f125c59b4e2380063382710c28304e6033217bc2f70459)))) (q (q (ReplayFast.packedGroup 6 0x245605c891497970ea45e54cdb876236041c6802f19ee14346c34ad395a6332231fc0ef09990b1e01984ed03a60cfc0cb82c70c7d335e2f283f891fb0e7447e8744998300a42088be4985f011432183bf0ae715cc2b6820f09ea30ba5bcc3a316f132fe1d2803f173712145cd400b875a2df435f800b18b9327e2be8e3a87b30e1c1ec4bfb86b2013c0e984ed0c7e376c6bb837117f532561b286a0881f1c0420786fe98f700dc0cd4c79836e3452153c1b7054d31d610a8ce298cf0f2c35e8bcc80b30d5c02c4c6597a201441128597175e39b2628c39d197d312e1b38b8a982f00dc6da4c0986f615222ddc5c90b760fe22cac3610b291d961d883550ec920961a5805780ae307a39ec3670b521cf2337c2051a01196632c866f10492c265e38d3c8ad715ac17f864c95f72bec5844851803a005c037484f83fa081458c482f85fa08b2416c5cd0df919be337882f105920c632c87c4905f19bc42746598cb220b4337882e8cb3197433286591061213e33588508cdf19bc330884e905f197432b882e909f19a44274bbf84f617342034747982e03fc63c871500021d1c6634b9b9c6a0f22085c10b17ed2de624283c916822efa48dc61f189524061f3834c91fb16145be8c66881f1b0c5be840e91df32e467548ed87722386027834f0a1601ba1ecc36307b1237e1b188aa91bb30b40a081cf00a60bdc04d48ab876635ba454c59b1be521f603b8d530ef71dec43e48a189821f2a44ac0f917c921261d08cfc90670424628482b872a327a414c5dd18f519c641586711052199442446718cc619c4419482b8cde19b432e882a8f87195c3e140e38a62133a05ac0b501c630223bbc427180a1ddc362487d871e336a436c585172232b41e842fd972e0bf404b486b80623194038486589e200e40cc4863877a384242fc4991c81216e1db83dc90ab17740ad47b399ae375a3d3c1f901711e8e01c81cd1ce91e5602a83bd069d1d5612c86b9839a32721c1ccad1901021e087808685b301e412e825f1b2508ae0838d8882c314bc1ca8cda82ab096c12c82d88173233c05c80890eaa09e413d8c4f02aa066c02d81610bf905561c1818b10ba09e413781db02aa1ae413c808904ee08ac43c82110f29055613c827b011205521c1c3830f4505560aa819b00b51e8e5cf8c7510ed0e0e044827904f6066c02d85fd0d7205861c18c0c817302e40b0889a83370e443d141618eaa066c0b046b998ea1ae20cdcea504f209bc0cd8c7503b5066e3d386b904ba0964278819a8f4f154c43840b98f4e1d540b080b903e23ada05cc391000e2e7c12e825f00f2009402a8e9f18ea02e443b885f11de23f401484e70b42152c2a681b51bf224040fa862111d91e9e3aa88a90f4e31d445047a7973e07c443647a389ce0d5c19e4795836e1e9a16cc31905b11d5601c803710e207c445a46b983d607c4475459183d6222229ec5790883139c2a542e181861e42161c39109ce1522003ceb703d6001a0a5c7b30f6e0b0c3e1408b806e31d2003c8b9029622c4003808a82ab01dc01b85fc8117226c045815503f221942c88e9682ab0e8c014815519820f240ac8be48553096c12f8e3c83bf096c12f88df1d62246a045c871011600bc0b5c393010903561f984d11aa1022e06a83a3011605ac01e885c82d72df412d825f011a317409088dc8117022c45740d581aa1bfc6d788ca82c309e413b826f04f63a7206ac87111c2022e1d1808b01aa220c06ecd5f0dfe36ba06ac27704f603540a388cf00ee048c1d1825d04be03740178755004a00ec04686b316fa1bfc465814d8e220e8c24b80f50846363c36d853d08810376465885d0746048c5cd8b7d0dfe1acc388803d092e03d421186671b1e1104006853d0db5022e13b827b01aa051c4388cf302c2048c06e40079162052c45c827704f6096c12c88ab192a03540a3800710da0e8c091816b03be18ac17082db01de0c0c18d88950942022c0b4820f0d9205345be885483bf21f415480dc82d7048c06a888301ea04643ca4007800e03c40ef885b17ca1aa438086ad0e861aac08d849d0efe030c1e881b502d615e472b41df8b2207c445040dd84b61e8a003c6b90b22048c1d180f110c61a9c5be8b790122023400381df01b9218e03f802d11691ae607881230d7209dc13d80d5028e096c12c87a30552218c75083030636077c43584a10115357e5be8b79081d325645588b10296357a42acb9b011a215401d8ea281cb09dc13d825b04be039464a8dfa9abf357c43888af1b1204340fa88be9abf226c43888cb1b5e03fc38086a900fe009c01688b518eb097412c84f103392f7e0148d729157052c45888ab1171238675988ae91bb03b421988cc915723741d183a1115614bc60648dd99f2217444d827904f633e401b80770bfa016c01d8bf70732357c5cd8c7518ba023c0908d6902361c0c6d7891702162374213821b17be238248bc25b04be236c75889169ad300dc03b85fd007609640618a3b00ce00ac0da8c9d1169357e35b8b7d0e861bfc6d788cb01de042c06188af093a048c0b34d1b8dfe33f2660c02907461a9c35586a916fa046c3808d1a8b23072c74d414b916222e40a58b9f0b2132161c883571ad11646466859106ae23063d0849d1abd1646460859110e223561ce8cc082c30aa445f414b91720f1413b827b08ba) (ReplayFast.packedGroup 6 0x34142ad855901221c8423141bf85ca068414581be8933126430944d997ea08541d78c7689ab13542d984d88e1b037c382c2cd1c2a1c344e646e780662d7a335c52f072a0f0c68b86e71729196609e871e852f12cc14b42dd91be167432c42af855e0b72334c38f00660d943ba833b09ba13ac1fa86e71b2e116232cc4db14b117f61ff84870c7620d22efc6e718f90d2e2fb85f50695133e1f9841a86f3167c1d8835b19b900761c7842908562f5419c83f706f20dfc37384fd099e00741a745dd9b0602322e5c6e707ea1dac67545c78c4216742a5445b8c56116a2dfc36d0a85120620f8611090109be0db802b04dd16460848bf688d711ac6b6456386ae0fd469b455785e6053a04accf10262006c04a436f883e0eac1b744a9870e0ce2226c3a3011a32b46d74445883a10f2206c02b19850f5e21980e686fb11fc20f8d4e86d7165c0eb8bc901c909761c385ad04b90cde01988ec85cf07fc544429b9c6a368a137c03d1a260aac5c840cd86ce0e345c540ad815a0332134c3651649099e1e18c6484bf082c391425b8e622f4a0efc38706c20cf20e0ce3f0b9d028605081c0838b1134222419d8bba37320b9c5df04cd05be2ef829b04d1056e1f38c9882ab3624300854e829b314c1cb84f109ca32e4228855081db0ffc1b6836b090a03b438d845f0ab2158c68f8b41068903b61ff836b0dde1c142ab40e581ca01340258e2c81cb01b403781c716f503462438eaa80bf07340cb402d917200b402dc05b033a231202dc033006a0d8c6f98b5f006a16fc13c826f0b9a075c2ed83f8805b22e401687a3116900b642e815511720d842c883871d6e00d42e585c70b7e09e4137827b04b6097c016822307be37cc39383db1c9e056c258805b06fa07142fe84e7066e18b402f80eb02de03b202fc5bf04de056c2e3827705ce2efc465805f01f222ba02fc035081a05cc32c88d8805b05542c88eb7005a22c4061805f01fe332424986ad0e86059c44d81291199017e13d8277029e226c46688cb099a0aa407888ae805b0d841c380350b7e09bc13d83b310360f5c23d84a901a2056c07288b1005a017c4538c6b1149017e061845d005a017c48783a9196a0484091891681cb16fc137815b116211ec016803504b6097c06180e5114e22b407f8cc9029a1ab43a1871302ce04840ef8e17182a398c44f41df8cd619a440340e5818611ec02f81df01de03c407288da83bf030c23d845d03be048423381670f3a1b2448c8b7d1915077e48b81230fe1017e01e845d006a03fc66486ab0d5a046c3a1805f02ce06d409081230a46139c10581de8e4f12ac6d64591870e00d412ec361171d05560aa88b884b314ac27a83a10afa159a0cec7a71d6d06561c4881a806b1d540ca819d1216096447581f910f200d439385111ce909660ca8755033a07cc485419d8eaa065429d859f120d06560f3819d0a7602e40ca859f11e106760f6819503ce23da0cac1950a762e8405c859f03d622020cac19500fa16420cac25d04b2065428888710339065612e8259032a21c601a81ed1111164610285908eab05542d388cf173e21c20aace570eaa245443b88bf02aa245243bc755122a3a5c0fc88769d2f07cc48a48bf83e623c20aac155041222d20aac00702aa22fa3aac755122a3774438c1f910e13a361e084a7027a1b82743c21b19c538661168b728e4f00d470c44d78e4e1c2c26b4e6d86aa2dba483c0b9120d395e29d80b9118938ee0878bf698cf174400883570f3a0dd429b833b067a0f9c5ea46d999c6319c6be86ff03420a445be81bb011a1b4417480a70db137ee5738dfb15c9116e22d8d9c97532ea471d89a29c830f0402949df93be18444ed45c38b860fe271ec0f5136938ee4cb80f513290b360f682cc9c6b07e47434c678746319a427c84f13ee07fc4e44da39b4626da70ac1eb05992f5e1428bd68923124423e89fe9c230e441a0405380a6025a6fdc48308fe2b8a2f1c4850bc537461b8837308e9357e1cb8cd2830b16bc1ee40fb830a066207bc0f701f626724adc0bd12b5116e1ba845a838b0ec40e2468d8be217cc34640fb81ee265407d89a29a6b014c69a48ed91da357a569c02915a51ace29b83848ac304a420f83a3092e1acc3808719012215846c7429f89520a7a6c9c1291d191de61bf8c048cef09c434e46678946109c09e8d1516e6364438f867718d915ce02283a90ae5053666480ff0ef100361d181230cce023400686b316fa1bfc0a64d898c12192a5cac07907862e526c3c4c103552cfe1b083871715288630f82c28dbb125c59f8ca680bf00ac02f46c195b204a451044cb89960622351c3a50db907161da83d30a4614640e2850480071b04091800302ce1a8c62b4637874603722b5c3b3095604f4646809b07ba18dc2b586fc9aef03bc5fb4d738e0e33f26b7c3911b6135a60148bf89ac732e46424c51807e31425d3c73906fe367a40dc4a307660f5a071c4fd01c515ae2e2842f0ad611d231bc47106ee10c42b542cd974e18da164c2bf059a0b2440d4d5f809e0d640198c0700de21342858e5a9a831bfc6a04cd99a8232b462e491b98ba32b466c407180660d64027807091bf0e5448d41c3871e237a0d9c1c30365218e7078862987f0cb461f4155821e0552455c389115534561d98dd099ef16946b143ef8782385205bc0b707dd)) (q (ReplayFast.packedGroup 6 0x248a24cc3c51bea1bfc5be840d139e02f4640898484c30e7404585a1006e139c5fb8e110a9603bc1f986dc833f0644045819f19f23a7c4c585a1008a09844fc82a7870635120cfc19101160f145cf89c912661684015849d17f2067c4fa869d02361ba43818dd707a213d415389f90a5e0efc2b88d9f13150a9e05e855f1315098629782611316236466c86ff13ea3a5436684a113f509862b884f504c2128424689fb0ec227d20c8c227011606441538c4f133210340f3892c883713043c842a7989e022c15381e7081a2512153c08b006e139c70883f312860e7465387010e22125c70f87030dee046c37f86e90186375c033841b09ea06d42fc851b0b3a0a9c6d3810914a90a9e53c8a87020212620c8c1911392275c14d8c4f054e24ca0c8cc4f078a00dc273849d11be369c2e380cb098229fc47183d10af219ec2a580c30321238e381811b1b16253246fc8df0eab079c3aa48df960207a458348d9808a33646cf83bf13e90c1e1838b588dbb183c36e475583de2a2236ccd9f077e272a33dc9770b0a25ba14dc9d70b0a27e2045c08b14d5058e1c784e509e20fd465c85510c36095a045c7550116165c33d83651d3e058c2768b250eea0dc41ba8a071b3e1bfc6e48a6e82c719ec5cf8c4f0535022e33d875501160f1446c88df03f20d9462783c51452238c5928af30db2058a471cc4f1c69237e33d8c4f0eaa022c1e288d9173e27044c1876b137d22ce2fa85f10a3d1d5653381eb0ea91f863f08de703a613b40258c971a9521466278a72853300cc1b284ed03a61f846f388510032352c14c80ac8fc30d945c04755973e1d545cf87e1137d18162a8860504ad1f865cf808b189e24a226dc58d072a2e5426d8cce8fbf161463a476b990232b46de47598afa3a1a395cc270db32df437f8dc88d9b14bc2c788a48cf7022c4a0455d9972099e2ce8758831f00fc21386c5094a063c60241b9805600fc19686ff04aa1bfc0dc86e90bda375a0c7c12107f602345e38cee813b17d472a408597a200441e1859704ce02141ba8d1681172e7c04e855d044e2e7c04e808b14d6237c0f8898313821684273818e8abb062c14d418f805600fc2a586cd0abe1a7403181b50492093c107867b1a521ad43768dd70aba063c3f046cd805635f40c787de85e733f40dcc02b007e0e7419687010dfe1c0c5be86e902362e0c6448dd719de018c0d282e9015606e413686cd0d8e1cac27c84c50db63414211812c82c72bdc05e8c81145102760458a6b11661b64471859718b202740b1829583f2265a0b1c1cd046e0e744df88e911ce28a401488eb03ea2b2c1278163154102760458c590b2e073453581b3044a0f0c04e8997052a161c106876b1cd60bca14ac4ed039a1ecc27a820d0a3639a4179409d89da07346598007197e2bd402f8767048e027414a8c6e91c7022c36c88b314d6237c53a8e1b11c636f437f8b7d03f232044c148e3846e26fc47488e7145200a447581f504522a847398af891bf022c46f8a748db322cc47688b3136e29ac47288e3011608dc4788a23005200fc1ce88f715be15f436c8dbc91ef0e44273854d184a06d46e348f19166022c46f88ed95c2089c14d48b39bba299243bc03f16fa1ba46948e291bad1de6637861285a71ae46b585a1039a089416943f18ef222921ccc42907ea0fc2045c08b14cd0df62138cca811721dc53381e714ce0e641be8a651166022a1beca6706fa21de0f68a72888716242c28af686fb299c1be839983d6265a1bec22714d60df453a858514cd0df65378717073a1bfc3748cef0e021c442738d5107f60fcc5b7839917ee03bc1be848f0886183c2a585510b3a14cc5388877052d23ae01e83a30dfe1c0c5be811b011e02346898bcd0432085c0538b8491bf0f1446dc0bd14d5236674f895b12bd095e0cc8197030e17a42e7425584aa095c34b450b8bca1efa1aec35d1b02339c235850b109a01c23f4c3570f2a13f452f467d874e26822bfc65b0cc21fa226cc5270afe13620d7c2ff035d0b9e196841f17b9096602a8ce9077a083c12c8352841308241734325873a1ce4693428b82520a2a130c39d1d2a2d0413042f59d1627da150c2f5054219f419248cf87063722466c9a7119707b44cd48c5840629ca45fc175170d22d62be89dc91632a8457d8d231a5522be2f885f30d1d0c3e109821b146d0a5e1bf830e829b044c14b408b811605320c2c3b703090a7e1d9829e89bf137c61b48ad89da3572373c38915e1089e1c88b448367089c0d9446b86c61b9a1f6c3ed08d519ee17a867a914f00a45e546918d261a42452c3a9185d227e1dd8e5c8a0315f428048818a422e62163c365058d1dde252877690f3054c737422b84562f6243bc3d509810c0618082308bcf085429385e690e3365c6ea455f96fa1ba42af42b380520aca0d4c1a90a09103e2078d8e90bb043c67f46b388621aca40dc275179d0d7e027835e900f086c69047c780660dcc217846919ae0cea317c5bd0c5d1e9e08286e2879f07ac54642e581de03dc21a82f881fb0f3c17280fd0202268a20ac4150f8d1e8e1ab879c8ed7270c0fc8af8879f0f3c4cb475583da26e2179c1f913750b961798e9305ca278a179c3cf13750bc617982f101351c7e21384588c2731a404e45b3854221522b0c39118210b96080899c8517107c1d184970ac2) (q (ReplayFast.packedGroup 6 0x1a564cd85930bf707ac2fd467f989e2a0a33dc49701fe057a31ec7d50c7a1f9a321c4b30c3e1f446d4840508521152306cdf703d224ba183c937060e24ea2fdc1e70add170607685c08ba7248c627898e8b830e7424783c90dfe0cb45bf45bf981e38022c9c1f114ed16265cf899a8ae307fc49b456f973e266228bc20b14ed14560fe8a828a0307cc4fb44d78e06046c11f8678899f2e7c49244c3878611d222cc61908b101a620f847f00d235e2250cabd1592370c5f48ac088eb2f8427d84ed0b960d02232c4970115043e0878da6888b18dc4a14431873a2e6a16ec61f0d1a0b72185c5c11b850b4e1df86b2857b10c41c242a183da2a22126c5810b0a2a5a06ac00d053203520d5ce9f12fd03560068ddd124a003404580d5057a06ac2768df50dfe2df43748b831bae083c27a82d30b2e073443b851b049a39a415042d3873a022c15e8df50dfe1ba467781ab1bae32a4090800d01aa37740c5844509da0f1424b85550616343c25c858905a61f62185c39d0dd233bc1fd8dd7078a0efc1858570888b11141138936888b01141ce83c51bea32a46578cd90dfe04843748cef07f6089c4da89fd077e10cc631443f8a5e163462241ab81160af41ce8ca7001a37744bf800d011603546ee82bd035613b437f86e90e021c4424b839d065a0f1421f81cd044a111427a8dd70a5634145758935124e05043b38b70888b08940e68597046e13b433f851b06ea39a469784750e6510fe0d5800d1bba232a185c4ed0aaa062c1e2859309820b4e3e587d70a2a145c26187db0f5a174c26b8464835700346ee897f0e061bdc37f86e901160af424b800d01aa37740d58597039a0b4c49b8dd709ea19fc27683750a3634bc2fc830a83571c24367870302361bfc37487010e22022c15e8497001a03546ee839d000e0f14276841b126e222c4ed8cef1bae0fec27a80c31b72019c4fe81b5191a06ac2c986430a3615bc2fd8c708357280c260885f035638f220dc3c300f214bc2c684e5058630f41f9860f08890c2e06184ce850f30f430682c281ab00340458287061637744bf80d51352125c20d40d58ed627e200fc01f01aa1a5220dc3831ae90c2e143800d08360c2c50089f7119e263a185c39d0116386c1858ca70dfe2df44bf8c81184e2772185c9f913160c2c4eb441b8836022c5d08ac71bea1bfc5be8c81142d106e0458ba116c20a9c5224287801a0cb404582871bba0af424b841b135235d437f8c731349106e04582bd092e00341438ddd087e128426d841f078a02f4280841b13b514062728da91b09136e4fe8c4f126912865008c4f127110fe04582bd001a0a1c6ee803f1bea1bfc3748c431349106e6cd8c3f0e010a1e04582bd050e00346ee89a9073a0cb428083c510f20f044cd8995040605040e7899d013639046ca42bd801a37744d14287801a37744d182870116269c24b83c1073a0f1462784e512720fcc05e8ca70e021c4470f88dd124d0a1e045800d1bba268c4d483c5017a0e746fa86ff0dd233bc1fd87010e22269c24b83c109ca0fcc70f841b057a040421f841d0d3e0a1a20dc4ed00ba0f144ce80cb0b8e030c20d428783d226ba00fc6150b7e1282006c08b001a2e7c33d8287003d103664389a4850f07cc4cc4147850e0a040a38686803f127400383c509b6007c20686d90dca313c4c78c8713f91b9649a8c8712451b6602e80c3192227f429784e70196099c2b9c4bf0f2110364c28021990e272a00fc49d003e10344d38c4f1249007e1df89cd130a14bc2c681610ae6007c00c8013004236945e1876289b7269c1e1852f0b1a345c26d46cd871e1dd449244a58f221e4c25285b08cf719ec5cf808b1a761bfc5be8c81135119ee5cf897f173e26641e289a9017a079c4cd4653878a26a405e899a8c6f3a7c50445378a5e194a185c5850e8a32b437243078b3a28820c8c307152e0c2c54440dd884e0f041c2400d81162e7c33d80dd032214dc0f98045001a0f144d68c871b92272c37f83bf08662df437487391706340c260820f09ea2dd229bc67b01ba2e7c0f9876b139d11362c488b483232e7c4e481f301bb19ec0228191173e022c4fb89cd081a24dc019836501ba276c3588597190e372431b844d13fa1bfc4da8121077e10cc6cf83750eea14dc19d46b193ee233c50040dd811627344fb840d126e0d9424b8045078a23f450080dd136a321c6e488a1089a27f437f864302420efc21986e91a7e11e206ec39d01b919ee5cf897f0d6219ec0c88b9f1d3e0b32358c08b173e1ac4491840d13091ac604586b10cf62e7c36681ed0db21d840f9892a8ec308942cb839d065a37d438086ff0dd2375c67784f507f619fc2b7852515d610341e289ad1a0a272c3218d868d9b0f1436680bd0dbb07cc4e746cd8d9a1b66496840d13891b360ff89988d6306445cf808b13161ac44998e9f109e275a358c40d139119ee0c88b9f131e022c4e6840d126e3a7c0f389da8c0f39e4440453789ba001c1e28607077e14dc343850b18c50596196841f02ca39ea2b8c877197a367a250c6150d6112662f685ef068911d61f9869484c3190c452837f180a11d41fd812119de2f1c644419f877e34643404191989e06440cf826101161264492852f0b4200fc6fa86ff0dd2375c27a8571081a1ba44c28c430db112661ce83c5093224e405e8ca70706) (ReplayFast.packedGroup 6 0x1dac06040c581921acc2938009068613b41c780c51b7a1bfc37482931d3e00240e68b9f065a24d46ff8927004633c2064c6b3001213b42be81cd1d3e0a6c064876714790a6e5cf832d126634342e081f7124e24d43d3892e84b7011c12d8588852736e40b6425b83da1aca126c105056203a204cc365013102ce1fa84e4808f090c02380b3001213a429d80b9007209340e685a11966058a126c24d173e03044cd803f0fbd09365cf8009072a14ec05c8be109ca313c1fa85d310b231240228c13060e24b424d886c8167011c00484e906860e4401c80b30182093435c81cd02e7168460980fb0a62141428d8c3319ee05ca126c03f0fbe2e7c1ce89d7070633f2059cc4f0a762e7c49988cf0ba5011e5cf89a901660d0c04580470012087465f84e90a7602e45cf8be109ca05b412683d10b0a160443d855d152d09361fa839500f214ec05c847b093606f41e0813d084e06e46758e31188d06f6443855d13fd05b65cf839d0dfe1ba467783fb0a822692059cb9f13520d0c04580470166002410e8b9f073a05b42c285810536276454b83c1027a33f425687010dfe30fc374841d1b9d05b6004821d173e0e7438b87010e0e1bfc39886e919de0fec0c183c1027a05b44cd41b98a660af20b6c52d042630fc2b4841d0c7211e2059c0090686022c10e8047007e2e7c2e0829b1c6d011e29d80b90686022c0048b9f09d206e412d8c4d1d3e01240e98c0b017e02cc0b689a5173e26a41268d1f0012062c1ce86ff0e061ba437b83ff1c6e121420b84190f561f4c1a280470baa0a4c27b84d3199a06f20b6c4b30b3a099c16e837b02da1a2a12dc1b900122e7c49c821d125a096c306893484b72e7c004821d125a084c2c2834309d211741ff848501da0f44179870704b624ea179c4b30b3a1a7c6d4883c83732e7c0dc8e2b099d06e65cf81b9173e268a0f2c9ff02c227ea0dcc5c11351063e1df847906fe15da0c6c599095a104204ac6c506fa04841fd8b091911018e1c8861f0966384c3468cbb0a9d00362a0876d105500260c681e5012a0d0c004800d02a6018c1a381b9031e089c21041b9868e018c0f28095068600240068153173e0e740c783fd08760bcc565858703710bce5cf839d1126225c17989fa887700241a1800d02a60254031834703ca063c5cf83fd0af20e74256842108221bfc67e89a288432e7c1ce888d111e0bcc4fc4411877e2e9a0c7c4a7084e2e7c1ce818f13562b2c37f8739077e26a20c7cb9f073a063c4d4434780c607942fd8343001200341a3841109ce2e7c1ce838319fa08a44fd81ef19ee278a208cb9f073737dc0f7899c868f018c0048b9f0ed6269a031c1e5012a00ac2fd8343001200345cf8063073610442d08347193626a21a3c391173e0e744c58991091e33f45fe852f0e021bfc381898105861c44374811b0846183c1a3843c88232e7c2088c9b03e62802208cb9f03e6263a1cdcb9f071e10441cd897f0827109c03c8c9b16e60f047468c3d04423a22208c34301820316213807919360f0464685411d1a10441c2406383ca02542fd83430012003406284130722139c2d0802b007e2e7c1ce834301822dcc646822108421c0c08d8063036a1532210c237005a33f4114888513f62dac6584413973e07cc4d340c583ca0d0c004800d0bf62e7c25384130b420e6c06289aa8827109c2aa897f00f20f0464685411d1a33ac208c6fd0c1222f20dcc1b913ed0ff65cf8717037214021a0c42d05f2112400a8340873712cc34942518afa160450141e5812a00245cf8cbf1349078e25b87d881932e7c06489a4831b00242b74095973e0254004899883072e7c4d240958bf608dc1a18009001a00b45cf81f3012a3a7c49b88590b42139c6158939030624cc2e084db027a2dcc1e08e411c15060e1c883430306150451e8c8d0eda00446a44183973e24e41a1893507fe1214321893b0c76160431e4095812a2e7c0048924812b17ec0048343001a07cc5cf80950ba60d94627836b0d61031624d85810fb103065cf897e812b17ec1c7818c8013002446a81f1012900260f885fb046e0e741968343011600b40048045012a00a40608a7f19fa1bfc3818b7d0dd2095408d839b0bda1c8a060c029082201fc0778b79071e07e45408427094e115c54188b71972303204ac1f90cfe250a004c5fb046e00b41a1808b03e20e741968009012a111401f802908222f940fc8a0903ca33f4247889502061c0437f870318a21ba412a811b018a03041cd8cef0cf20d1c2f681a307fa104c0dd86d10da6027c36b870b001e094426a818303c61b6c210843b0bae16d20f2c8f316322c5c2d084e707220f046468baf16d6153204ac343011608dc0168009086232fc01d8dcb10c2259c49f8c2b0b8225aa004c343071e002431b8943005210445f280ef03f2079404a8a8083cb0e3c4518a311466109c2538c0d1972115a04ac427094e1504646869a80130e743b08431197e1214004803b127e0f245e8870112d61b54076870912ae02540f28e0c8ec3372c01d84308dcb165c372418d83ae00cc1b287a900e60cec0c68b270f691486216814c86d7165c11b802d03ae00cc290836a8d27139c2d08237005a0c8c70182670d2632e2384c39d065a12140768e6507911b96112809d18551b665bc89348d672e7c4d3469f8b3a380a2fdcb9f0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x254a064c0c901c102ce5f08237005a13c405981cd0b42338460640e181c201ac4a88e1b001105862788e0681c301ac0708006825b08fc11d8bad05562e0a06cc007005200fc004818b073a0cb435386ab0d522df4374825502361c045c184990cf20f2c11e88a6814f001c5f28029007e0e7419687010dfe1c0c5be86e904aa046c5c18c89093233bc33c80610342029c174829103c2077436d869707c6036434c4107836a008a079ccc1000d03860f5894481ab12e43cf406b80d603260fc800680d70024276806b03961d9c6e540c183ea2a82035cc4f15260024134806a81332de4560406b80d6313c3958abc812b13b40e98767058d01ae62780090132285a023c82f172d00c607f8abe800f025400382a70061001e0358b9f000e011c0648990808f011c035803102a62e7c1e280bd1351011e5cf806b000e113429d8009008e00c40a983c5012a09a427680cb1b7a1bfc374849d018203164928db91349030636680c30949001e5cf897f001200e403580470062054c0038b9f078a030405e8891140207340b140c1973e269c04a80470062054c0048b9f09e2139462780cb0182031465f8924818b054c00383c509b606f4061849d0caa15ca060c009008e00c40a980cb173e139403c806b000e109c1e08ceb0ca632e4140828510b208b410980c30f1502ae1ca8de8812b090c035c031173e025402280ab00d60254023800917c200e40188153000e2e7c1a1842709f613b46a483f50eee05fc1df8045073a0f2c67186ff041e2df43748c891a7a340c09083fb09ea1a1c3c1818e812b2e7c4bf804700122e7c0188153000e025204ec225077e165c0d981cd048e0c5c188809d0ef102ae66c89a4812b21cc03c838f0072130a035c6b3008e10e4018815300122e7c1ca852f00d613a460e816d1d0a0644193875b02c2025464389d90b16079204ac00918b200c4035804512362e7c4d2803102a601ac0238009012a05840558191064e1d6a055c52f09e23a12035c52f008e0e540188009173e13a460e816d00d615e42a480ab130e162c4c940ab872a13a460e815302da14bc74283270322001c03c83c3172a05840e2844701560304246880a8183030429784e91d0a03cc43f8c2881830e545ca842d10ea30a2055c887185101ae1ce83cb0e021b0c5cf80090062011c035852f072a054c00389a501822e542158429085a02ac0708873133a138474240ab973e2652035c395084e2e544bf4047868600c40a980d480632e7c0238287018a00c403587170b0e02ac04a89aa815706fc0c1406b806203140df8292806303140df8031050e011c5cf839d00d61c5c1e482190af2161c23d80ab1b9227ea055c3bf04c101ae0df8b9f134a268c37f8047065a0e7414380c50dd234f42958d0316fa2e0c644806b0686022c0c680ab05d206943808157037e15545cf8aeb025a1b1c39489ab0b0e18442f58542818b2e7c1a1808b008e01ac0df89a5193625fa018c28700d608dc0168009008e0d0c0458b9f018a06fc10b8031039606ac0228107051e0efc21384a7064a05fe2c389aa82a307dc54f41079d3e0254259859917d6221c5e4821f16f62f040bf8bf3020e054210bcb9f0686022c06281bf126a129c5cf83430116011c03580c5037e0a1c49a82f3077e109c04a82dd064906fe5bc804700d610c401d8bd1018103160628287001201ac1a1808b173e0c1c0228217039609b40df89fb0b0e338c1078e5f03ee278a0dfcb9f00120d0c045806b008e0a1c1838045042e072c062826d051e14ec11b8dc9091e1c1c37f86fb16fa1ba45c18c891a7a340c107812101560fec2f784f51cbe063c2dc86390e960a6c2c386110f5e1ee433a8253037d0a6e14381f715490a3e4ff858719c607dc1078e5f153d09b603580470686022c1ce859917d6083c5c186b516fa1bb437f8d3d07920fec23d83f104332e7c6e489f4842f0c1c0628287008e01ac1a1808b173e0e74196885710a624cc14d852b077e123c6e487010e0e1bfc36d8aeb0df62df4374818d083a249c5c18c891a7a24ec09a821704320fec05585870c2211e409686390d8e19cc33a828f04d90c1e062806b008e0d0c0458b9f03560bce4918c9b12690b762c3893a818b0a1c00480470686022c5cf839d065a2de4062841f1c5d0a1e035804700122e7c62c89a682db0e542c7853680d70a1c0238b9f073a01ac0b68b79052633941e389d9012a2a5a149c0470686022c5cf86ff16fa1ba46448d3d02420fec5de89a482db0a1c05c8b9f134e00245f08047173e14bc059858d09f60b0c30d88730b9d01ae5cf897f052601ac01f843106860a1c004838f0072011c0458b9f00f205b467288b910f6130a15ec07909850a4e143800917c2011c5cf80b90d6602cc27d852f0b1a0b0c30d85cf0cd621ba143c293050e2e7c4d18047173e37245bc86ff16fa309c4ed843f13b10a1e1438293973e232a143c047001213ec5cf80b9052622144c5828713ed0a4e0048047173e0e742478cfd0e021c444d3841b12fd0a1e297858d09ca01e41e1828680d7011c1a1808b00122e7c03581ed09f602e42e9829300f20f0c04c852f0b1a139442c828685372e7c36c406b917221ec4c3806b12590a4e4c78937111601aa12dc47f1ca503164428883131601ac4994047973e26a402383430116096c06286b30193) (ReplayFast.packedGroup 6 0x5560f581e7139902b6056835702da04ca056c35703da04cc0aa8585015a24dc4fb8a010e76015c4c78ddf01e62732056c1ed015a080455040ad826605542c281ed050e02b40e5893713ee263c500805717e203cc27689cc839704cc0f681bb073e072c4ba8a45007a135c1e441cb8b0a072c4bd805717e213b40fe8968839716141ab81cb051a0c7412087ba851b07f459041cb86ae00e4276833f00ae072c52740ad86ae13bc50080ad03fa2c7a143c133090a06ea142c5b70b85027e6bb809e84db001461041dd800e267a0e3c04f06b2301c0e381dd109a376c1b8834c84c3319c44f41d986e236c2099c1ed156d03a609982ad01d1068e1ac81a2838f36c41b8803306b2238419f41a98966007422c8bd4826f22b41ab8a5e815b0d5c4568371069613b41c08057026e1e82036c5190352148a007c149001e1e92024c36516de325403b803300921dbc03681c703b2132c05641a3871e068c3974255872606c202bc35709fe0eec02b87a2843f001c555421d806e0d5c16c8b6f1aa61e840f1c4dd01a607920e5c03d1b92135c3e64137977e13b41c083e7080e09d413f813718fe184a0ddca9103da2b020d8c775034707746d8415586ae1f32095c357036100c632a8441044e18040958dbb000e11040aa8b9f0062089c0dd844909ca32140d141bb8caa12dc0aa41b3803a32141de88ee8357300464241a3962227b40fe8b2e82c70e446ed81dd1add055612a812b8062089c2c5821c806300c411b848b07221954113812b0c76160462784e702aa211c22081630c4a113c22488110682139464282b904d61ccc41182c1103d06060e5829c82ab362430082c28257001c113812b02c6139c2a58449030104ae1c88655044e0554018812b181a06ac003853b017217c465c8181990a2aba095c007173e195460684e70a66152c318821f190a029a018c12b00620e4432a822702aa122c0c084bf034504ae113812b030300c432a848b03c500c673f8581044e00c40038c7b155d00c60dd8655097a0e4411381550b02122c53a84e70a96060401889a8830306cc16a8685030106ee2c0822702a604ac1138a750caa122c25b83910caa089c0aa83190365068e3158e13072a195422a81a30b6606ea12dcd890c96182c1c24257889e152a12ac48b0fb1094e7048862848f079c4e3412b8caa18ac6ce811306320b8c6c48c331061024e1d7812b19ea1c84049423f989230d211ecb7d0d7e156c56a4229807a086c694421f89ca15843018630843b160454a40e9820a03a20c0c1810cda198c409418388ee12dc0c1421986e230220d5c21903561f8c32f87e684331f743ed865d0fb1085e21387c683d30d941b541e58bee142a0e5c2790395078629d82cc803b0d5c00e41dd86660cda0e5c28317ad07266ad856a832f30cc0ae81d1032d071609e8e38801f003c41f8a248347210c0d18844837f04c407341bd9bf6123459b41bb908e211432d882683671ef43ec86650fb906ae33686630fd506960d282cb058a1eda0d2c797057e1e620d1c657108d06863e2857f0f861f020ccc5c5080d063e2fb8e04831b10dc07341838ce2212c4218661104d0606406865d101d052e164814a813302646e1417f807a33620b6c4b90bc61f2a0b1c655096d056637f870316fa046c741412d87f6117a083ccb7011503ce1d18cfd0d7a31e206dc6cb0d921b0c5be8d0881b339dc289868e81930e8c595840f15a102a63aa8afd03d22c12053c0a7138e07d458240a783e23a6204fc47f083e1df46bc40998e021c4412d406b885a0cf419c801508a20be2007c1291769002625b87ca800f001c0fc806b001200e42768d4907ea0e3c04f8343073a0324003800f01b22f9401480a70792056404583cb025a03bc05c80991526234414681cd1596095c30c8ac880d7027c0358abc813f0d0c1ce80c9000e003c06c8be50052029c1e4815901160f2c096857901de02e400484f109ca1584297809f0166296465c8a970452243204fc00909ca0324003800f01b213c41ce80a7079615e42a585e10ac214cc29783c908f62f945cf83c507f20f9c1f582e50b8e0a5c23b400f813e0024276817f01e60f145638a93142e003c05e8581039a15e46588ac8813f0024276817f00d6001c0078579013e02cc0b081f51511027e70d8a8e801f001c0648029007e002401c818b073a0cb41b486af07961ecc0da87010dfe1c0c0d181990dd2046c0c08cef00c2003c14880a907ca06ec3688725013e036c35f8c3f098a13e2079c0b900d600241138039157a285c468838f057901ae064839d02da001c0fc800701e6040c07c80ef02c60d0c064839d196e022c0358009078a041c0c18ac7142e298429686e306162b020c1c1cd09da08dc1c8821d181a35ac3998a0506fe0722083c00701e6040c07c80ef02c60d0c064839d196e022c014800902fe2a545498a0b14ae2a2427881310b8e170454b8a911bf2041c1eb417f83d6001a0b1c00703f203241ce816302db03640538cfc82c705b40b180f3068603241ce8007196e022c21c803f01f2089c5498a6109ae162c25040f381e603220b1c16302db0d0c064839d000e32dc045800918b203cc50b80f916d204c453041638172001c064800900720da435781b501f207ac45d8a571526282c03d84f109ca0e442978b95078610d430240e1817a)) (q (ReplayFast.packedGroup 6 0x2361128029199203fc35586ad02361d0c0618a3b1a8e059a033c02d00ce02320bfc1f715450236046824282eb1684129408d83f202340ba8d5b10c605fc5b184f103ea37f4551417f9ace370c38086a9112a298a0bac0071c362d42046c08d02fe01541de8d5b0e6e0d5c1a6812107f605d435386f5030e07c458e4187873e11fc5e24175912a07c4567408d9ace05fa033c02d0dc9008e5cf817500ce234c4d481f90045017e456837509be13b40e683571166377c1b8805f0ece034c1a685e90f7d008e4d4803d074600b40dd8ac709ca13c46e487010dfe1c0c3548b7d023622545f2808d0cf203bc09081b5193a219401185e9030e235c0c68a6283770e8c6e486ff0e062df408d81f111fe1c8a0bfc00702f307c45884031878a2a940188a9e80cf00b4113817f00ce016405fc0071c39028600a833c80b306ec02c406782fe019c01681bd044e001c05f80a107762ab205fc227007a0e8c2cc8dc90e021bfc38186a916fa046c5f28ad50cf2040c10781b51cce2a82050c03d074610e41e2848f1b92355438086ff017e1aa45be889517ca0234077810302422a8418c817914c2028425b41bd83f205fe5cf8135826a001c016899f00b30eec1ab834b00b104d61138b9f134e2e7c016813502fe06ee2cb83bf06ae1e8c27f834b08061004633856d176e19245b58bd50a3905fe00381f3138d04d600381d3133d028609a84331ba61a1c12680a309e610cc07480a11ba505d65cf817f03f225fa02cc59706ae01641304067973e019c0ba81bb03b22f7c11389a682eb05d450c8227131e332407f86ab0d5a1aa408d87430e02389c5d2877f0af20c0c0da824e80cf2e7c0de806714ea07665ef89a880cf2e7c0de81f900cd074e2cb835703a5019e4cb803d1b92030c37f870316fa046c6948067041e06d42cb824883a713fc27681cd0a3906f60168a19000e283c1dd8439078a123c1ab834b0f96016426041bb94ea089c539417f9432089c50b41759452089c515416d86ae2dbc26e8d53072601dc3d1805705a607920b4c03d0eb1002e20f800a82bf1aa4380884882b72124080ce4d0dfd02660818d0680e30b5c6b585a109d20734725400f801e01c471d8099020208744ea41018132003c62780711c76056c0388099189e38ec080415b800e05560f689ea8133026400781a90132003c6278154813301c46278e3b01322754080c1ed13e1026662780991519031e1c78520816b001c4f3409f816a0092038c071001f313c676800e812b082c57e407182be02540b48c4f001f0d64019800f006a16c40808071018e056c2fa8507013e376c19f837106e60d7c09f884c82b70d6402786171cb6056c0ec416999da0252080c50d0a22185c1b88dda812b02540038a99189e001c1018aac812b313c04a810082ab0814056410182022a6a020c39f008104de0038aa8820307ec1018b12801f313c09b8a93001e040412a813706b219540b481548203040413481010eae05fa080c16d001e05d42c5813702fe38ec080417f82ea04dc0038d0113d505d609b8ab682db003c1b2865502d104de1b2800f0caa04dc0b4c1d309da377c2918c33033a21aa09bcb9f03c1043e0898033071e0cec1fa872f09ba19a45ea8d9702ea0abc07241018caa16e455080070ed21f92017c007141d003e627810f005e003c54b81a9077222e4080410f805e003c0f68915015a2b241dc810186b2013c1a684030c2e085c0c7813f013f140c36f8b7b00e100be546809f020200bc087878c82032aec04f800f1c760e4c2568757005e0d943ba8d530bca0a1406983f906561734072827f04fa0c54348409f951a07ac4d04099840a2ada048c007155d003e627800e8087001c55840418746292a007c00f013e2a4a007c241006e0e4c03b809f001e2a340d4805506ae2dbc2638136801f090404c809f0376003c5058a8d006e0104094804319060524065878901862512021c25503510106242839f006e0f245fb8c830dfe03bc3a08a52801f026404f81bb001e001c0de804115ca28e425c804302fe25ba021cb2b06b205b42be8838808302640dd809f001e01040de84b906ae1f2a020c41f000e28d4045852b00163502007c0990482027c0dd8909120a2b8c5988a370906010454d84b90b22003a020c3ad0906107c5d880410e1e149c00540418252107c5d881010e1e1c545be86f500161b3c62e80410122118c294816900860d2417583048133090404f80990ee22a3a04cc1bb013e0904546815f06ae354c1f980990c2a38ec544415f83522a32034c0ff091a0e7c0af80690a7e09b2120c09f03f2266a10ec00713a5072e2fa83508353001c545416d99da2cea099c27b04f23442092c75713410446026888081e711841fd8258813f027c0f68133015b001c556409f815a09540568037072607b448a81330376027c1ab8b6f1aa6137402b813701e612145fb8c83089605243ec87a50886049436040f386ae2dbc26e80370726354c1fa813700ae04440b680f30b0a2d9c49081a882db219c0d4897c81e7015c1ab848510720f4425986ff16fa05b204fc0ad03da04cc0dd83571aa6015c350821d0396027c2c2897b163e03cc527409f86ae1a846a98057043a072c1f9809e839725d45228b1904de2d820b6ca5117ea2d9a056c1ed134e02b40f68ea70a2902b60568bfb03da) (q (ReplayFast.packedGroup 6 0x31c03880e70236126c2428b6481cf094450040c7878a15e4035838f0c460c6c45789a7003a0534063406b82c23674703862b00d60dec29980e70156116c08984bf0636092c0c482bb05b502fe2bc80bf020d046e08d83c8820f27dc0148b5d148a040e0ac8d2c80e3293c2c08a50806302c4038838f008200c40818aa1115a041c1e482070dfe1c0c51988f911ea394208dc70302361bfc5be80291d05040e2bc8357190a139c1fa810280d70e3c2a587ed0a9e384c07384548063269c1c7857906ae066c64284e7115a05dc00b83f707ea1124228861b0c3e01ac13580310572047c0af823e823f1e7c41082c11039040e611834b1835039e09d8cb880e301c40c18aa080e30e4403888ad023d02c608180b1030e269c063c15d0052287c6a68a168163061c0c689a7020e0e3c456835702260c64020815b11f61cfc06386510162187402083cd0dfe2df40ad842d071e05440938d33067634dc00a850f01ce05c420a4127808220ec0938a4f149218ec52840b1822610b4097873f16d6031c1ab8319071e0b8c0588dd518660ac41fb83f517aa173c27e851e82a301040a88a16831b27dc0f8805f163106260c98bab046a09120c3ce7f017d05d617d82ed0c420b7a081c1750182263c50081030451060e0fa89f683031544236818f189105de2738c8506ae0b0c10c834b197105d61ab85a10f99057e443848b11310576242849d15e9056e1e686ff16fa29845608d39142d05461e686ff16fa00a401e8d29191e35fa081cb7d0dfe040c1e8413b86660d2a093c03d0bba3552031c5a500c5047e4f181ef1391041e2428ac0820712144fe40fd890a1762033cdd3020d008e0338023035103de0618a6680cf008c5cf8067133607e45494067872222b434a40238046019c067400b96fa002a067c0071291026635486c31c46331a033c023173e0262005c12900ce002a04cc02d124a026421c80bf00be07e4051c1f112d102664928099041a251a04cc95100e30e444568ca0800b00141458d7880cf159469040238046019c04c809d00460264033802d014600b4033809900e2033c1e288790529033e067809900ce00b407e8497078a00b40338099019e01c4065843901ed03f603887370282212452987010d5222544cb40f7877a015439b8c2d175204643cf87870982119c50f8cf701ee1e82076c0c3137d033e0168067013201c406783c510f21cdc09080ed14e103de2848352819f0f140168067013201c421c84b90bc6032c3c880bf143d01c66ad886304ea15546748055019e101c2e485c50e6e0fb4177820f077a01e41d080710a7614e41c280fd0f2a13d464f87311ae5033e1ab87a080e3356c6b3873702420e841fd80f702ea01c40678cfc81fb09cc198832f004a37f40c440f782ea269a076c57d1af21c1c37f87310dea09641fd8186819f1c0437f86a90dea2f940c389fc8147028c1d080cf0e6e03b467e40bb86ae1e8405d87950a06383c64285a101aa0f9c0ea8c6f080d03b6090843901fa0e8429687010dfe1aa45f38be5132903561ab8c8509ce20a429140cf814610e407e811f078a1cdc0a085e301a9028e6b38055027618d4431831f1ab60e8421c80f7023a1d440d28a9f18e6346a04ccb9f0132056c4bf409981460e840ad80991419028e05181f902d225fa051c067005a10e402f80a3017f168405f40a38146056c4c740bf86ae0e44642819b09ce0a140088e811202189a051c15b03e228ca038c0f914c1019e5cf80bf00ce00b4076807101460f1405e832d0afa149c1d08c2102a22dcc110813d1af6041c06740a3817e019c01680ed00e20f1405e832d0afa149c1d080a3027a35ec00d8dd3019f07cc06784ed039a1d9a067ce331359028e1968c21063210e41e285d9110e0f4465586ff083a108c37489b31bae04c40828177049a13d40bd81bf025e033c15182a5096e028c2d58bd50a3502fe05f806681db01c405f8b9f02060f1405e80790aaa10e409383910b42139c07683c1027a35ec5b98c8d037200441108e110eda05741bf842f18020b0a0aec13d0782196423c84ad0c9903b64d280ed0d45049e247888b15420f1405e832d074214b435189fd078204f45b98c8d00a60884144831f020e26d421181ef195627347308250820f04f46bd801b191a0f0421981cf056a1d2c2e281c482070f1405e855508720c6471d89a70b42139c402854b199e3a045d78e09046205740c083ef0306226205fc07101032e7c4cf407183f20e84083800700fa01c40608391194a029a038c3a11b66001c21c83c500e22b5c1c88ca503e22b32038c31902620414371817b096e2014556406780ce02fc0038a0f0afa0e84040808b00e2363a040c00703e6040c0408ddd037902060038081133d040e5cf89c6817f07e4033c067000e2e7c0ad898880e332b41144067800e019c0af889517ca040c52d8a9900e202360f88a7a80cf001c0148a431222244c05f8dc9031623aa011c023011a019a04fc9c1013b0d5c04f406780ce0274121409f8f2a015403c8393006e37746a98083035a027c39b409d94ea332435487011a3a33f2046c023024e008c0c68067005a02340dd8b9f000e27a40f989c7013a06f60fb89e0837711741e284390972022c23280cb05c10236011806701161194046418d80ce049c113808b08ca001c0468b9f13d5) (ReplayFast.packedGroup 6 0x15544e5874913a20ffc243883480d3000409240638d3a086c39a405b8002252a027c3d906b9010e2d7875280770c04237402f939a261426c892a804b0004559401f80022a3200bc00114d9003600089a08013128c1c483b3084e364423781390eda1bf4058862f18d9001e0078a668003013c000804f03da001c545804f001100060008227015900260008227015a07e4004400b8246390a004c0090002016c003805901010006003806300162ab4004800104d202041058a7a801700240d18001800e013c000800900163a7c0f581a88017000402780090066002c0068553133d00360048e9f001a0e4c6698afd03da2c3a006c0091d3e05544e9400b809e00040c583c500123a7c0078049048e274a000c04f000204da002c025096d0006031804f0122013c056804f005e123c0278001011600241e2800f1aea1bfc5be870102ae0e84004805b1b960d940eb803b011e083c5f6804317c6134412288b306250006000804f000e001459781ed16a10016003804f155a001c000804f000a002c51a8007001232540ff8a2c801715f424b8d750e02055c388801f0726001c00682a11066002a006c0070afa2fdc0548109001707b406440058002013c002815305320022002c007000a082c3378afc800b001c00689d28003000402780908003013c0008b9f000e005c5a78a4313d6002c07f86a70dfe001403f40178afa005c0038a4100d2262200bc4971aea1bfc003800b03f227a2000c04f000215f40564001973e013c003806b0002290c0fc898880030e8424b83cd0dfe2df400b867b0002335200bc00906ca13b4234837306e2377c0eb83a1092e0f3437f8b7d0e0e1cc400389eb0a4e086c40385670ad2048427a8639002e11e2035c0071c3a271c0f881f313d5018e6278008809f018c004804f078a372c007406380c6071c004406380120d6402783b9069a100c0198472801b07fc4e34009801a07b400440179052147a004c00700122ab40318ba1002d018e006800900c5005e0068009000e07ac4cf4009973e0024052800c801300241c880b906ae066c2738c850022005c2b183f700e2038c2e78c490c361542004cc7b06ae029c0068237012e089c11780b5046e0f14113822f0f621f34108859d016601ac00440b586ae08ec3d840b383d6262a053c00d012e0ee411b8227045e0d5c0cd8011069e0d3420081ab0a7a1f3428687a904721ec2052c1eb134d025e02a85d1012d027e5d48d42812f003411b812a812b030c53a406b88fe12545264063800e079c53d402582ea18842d280d919ed008e2f981ae803316846e2400d801a25140318019001a008c0038a8b192606a401b87e9006e015403c83571aa61e543d083f5035a100c012810b0149018e00c800d0046018c03580390e760f0c1c78079005a001c481847480d7018c113800d00321cec0358007012a2cb2035c73b0439018e00c800d025606a200ccb9f0031008e0068023151d0066006806300d606a4016838f0ba21e8c1ab8011003217dc19d877b00ad01ae0068a0b00c600340538063001a001c059809f00d60d5c1c7802d012e066c2738c850022158c1fb80711892099c54b802d09361f2c2248180816700344cd40a7800e029a058c1131bc1029e7538a8a813f07c457e409783e22c0a035c1f902d22772031c023001a275c0038b2b03e207e45808c311671017e0708948801b0034067805f004600344a68ddd006e34c45ed405f801a008c4a6805f124a25447538e7f12c5017e756800d973e00340318041000e089c02f4063826a0032020c02d00b100c60898319094e2d0a006c023005a00c4020813703ba003403180b3000e02c2031c08b000e2abc1e288791559003603580b3001a001c10f8d2d0e021aa45f280a701de018c315831905c60bb40b781a1156101ae003805f83f22ab2006cc8d001a104a020c031004600b4020806b00f2383c1ab81b300be032c50f878e80d701ac020408d83e6272a035c02d00d60d5c3ca84fd077a01e4707801d19d61e8429d85390b8a3892035c02d0a76017c1ab81f900d6230404f406b878a21e44cb405f86ae1e5427e83bd00f2383c00e8ceb0f42356c4318275033214e2020c02d0082017c17a83bd00aa02ec04b404183f20f144fc8879137a356c6b389f51362109439b812113ea15f41d080fd1a3e1c1c37f87310dea03ca018c0230062010403580b5000e02340598aac811b001c04640b5800e27ac05980b19cfe029a035c1f903b9010605a800703e207e45858b4b007213c40e6839103ea35ac60985a101f62cf431081970a623a3a018c023006201ac020802d0162109c1dc83570696004c75381f1150502c6016805f00d60ee41ab82f50336139c2d08011069a10040d5854a80d707e4020c97f005a01040b489a880270e3c0cd8c85002632e41c2404193463a9c21383b90082032c1ab834b071e1d743c783851ac603b2020c9990736269a018c023006207740fc81dd000e01ac0208a43016607c4516404180d607740208007169e02cc0f88b0c80830774003806b090a01045a880b302f101060ee80b1008204041e6406b800e2d240038a3f169a04046964031804600b401881f900d502c62bc8029020501ae035897f1d4e05a436e406b83f2262c0b489f8806302c4018806b017d01c62fb81ca80d70f142bc806b0082)))) (q (q (ReplayFast.packedGroup 6 0x6c402540d581aa016a072ccf900190356019816b0019034e5d0800c812704040fb80e680130224004408d82a602245cf800880cf35640334075943e2542034c35500d100861fb85ca80130024003cb55000d00260048109000e00e4010800103360292017c21b0565008600380390aaa0d0c27681cd00020e440b986b88013001c5aa800c800f001c0ac8997000f001c004807501da00840f58007001201d40768593004300840178361011a266c0728db5029a167c008809307620d3c1a68503183e035413a81da81270084072814d01a6167c2aa80931b5211f4074864b04de24c449d83ff0b062102074c21506c2155425a822f102d03961378570812709bc49a408d86c2013c673846b189e1cf42f284dd07e612440878111011a07fc4f5408d8b0608546278033075e0114046841f07fe18ec049845f0e321c7438886fb09020c24444888b136a2a84072843701d1023602e808d09b504460ff8a02821f27644ed89d313be149c196836e805f00841d789c51396107c23e810f12562fd435a86b70dda1c6c6dc89c707620d540178db519be004425a834d0e9204b2017c355138a00bc27a8068821f272c23e841f075e013c23589c707e60cb4627873d139a37944e840ed801201d425583b31b6e1c1203ac0ed0012001c1c38555021e16b41b08dbf0e4e088c1ed837b181a01d40888127007a088c1d7875f0f9a056c20f823d0d3a081c1058679154206d46f7415b958215ec5624127875e25244a8894f008a149c17341118f9a2a0c2bd8a86821f0e1c2d6836104460f6c1bd8c0d0f9a043c1058abc821f2c642bd8b1a81db0024076836109ce3a0468540ed8012008407683870b5a0d846df8e490446043c49b89eb13fa280c20f80d0821f149c492899f0d462692076c55500eb013c1b1846b0066088c03a8b890b5a075c0ce81108013043c0064007824e056c003800902ba07c41b08a7714ca03b45fa84b10b3e36dc35a819507621bb45408db914f505761b0855512822514258820512a2167c273814d1b6e08640ca83f50762187c300894f080a25243e7895482b7002409385ad06c2055c0acc1f114c9055e25883de824f0024087c1f100fd001e004810f000e049c533820510a1049e1b384b107be167c07681fd04162a4a076ca77040a2a0a003c007001e081462780ec821f00242aa8237005a049c0398017017200cc1b2838f067601d4593810f040e0402039c1d706ce0e242d6804d00e5049e532807f09620d9c6d5407380e60f7c09384b11c41046e08d82b2826f0e2409b4151805600f40db8c388257030c02d412583da039a062c3611a15008601089a280d30ec41a788250022355a010c00d16aa0082030c4af1ce1008600680c50256054401089851246167c6f68d15131232444c6402182a2018403480c30b3e37b468a8021005604920aac59f06c20552092cd93024901a6496859f1bda345449880691269055668583df09ce0534224821882a30184382414d86c2139c254413986aa0652032c02b00c7018c62b406182a601844c28923018604d44c6848900ca054c09c4065931a248c015855513120ffc01f8db90dde1bcc2d686f90d4a106403285f9036a0d8444080cb0506102c3fd413b818635c2030c06102a62494061813986aa316a09bc5af1bb1018609a80210b5a34940a9836101962494061802b00c21ffc6c9869d0abe27a2010c021138d04d62d68d14825700340958c4f0e1904be251871e825700341c480c502a615541b3804d0b5a075c0398e21024f220415285da818b00245378009018a00945d18e3b14fe07bc54e40c5934600260048997024e281c00b835b07621dcc66d812b072e01dc2aa813704b604e40628d99026a167c66f8c5309d2095a062c215072e155403b825b14ca04bc2cf826f0aaa25844ae85830c76031209cc0cb12b22a5c07b880315cd04de2518cdf14ce04bc6cc8135918a29a2097ca6503fe29ca095c01707620d6c2d68cfa824f049c503801706c222ac5338a6b00d229c2093c997002e047e2d6836107be354c2258bf6818b08bc40c404d8b5a37aa025c36103ae16b46e58073009a012c30340098ee20024006403b807611c2034c6450e890026034811f12fe00244928765133e266c0628bc717e900264928765076634545d985790b3e002431c803d1336179c4d3412593b209bc4e5411f896216b41b083de8003000433e411b80020c3a089c001074d042600083ce820f00045b6410380022d6a080c001153503f600089f281f700044f840f380022bba076c00115d9039e0008ab681c7000459a40e18002242206cc0011209033e0008b528193000446340c780022ad205fc001157102ee0008aba8173000446440b58002230a059c00116ad02c60008972815b000459940a980022972053c001168d02960008aa6812f00044f2409180022ca2047c00112d9022e0008afe810300044b2407f800229f2038c001162901be00089d480d7000450840698eae01a41b3873d0962378c455806b0aaa26244c685fd132501ae1b384b107be16b44558de30e7a1d5c2aa806b13de27a44e9863b090e085440b8c03107501ae1b384b107be167c2d680351156378c39e846b19ce00cc5aa8da90a2201bc039804d164e1d5c2aa806b00e2043c140887b110e08cc10a83ff102901c610488b080d7) (q (ReplayFast.packedGroup 6 0x8401d800b000e009c0658089029201d401583550fe100ae003806e80132fdc0108015000e2eec015803b004e0024026403b989e000a015c02b00c6000c1c88021002a001c6738363008a01345dc803a808b04bc2a381948077008400a80070112052403a880880570084003802718bd00560018015006e00846da800a802b005403183b3018a000a00ac02b004200ec02680150006001c0a683f3157e1d1c561403b811201c4010802b009a001c00180cb004e00ec0038061008a21a46b4891e80e309ec13b814f055101160308045002a01ec03887f707a61e3a038c00700e101ee0308045085a001c03d8ceb197202ac038ce7d18c22b0a01dc42d004200ac00a800307620d541a58379029a391c0094015800e03f40588015016500ae0018391004201ec01d800b19ce0d8c1d9802b0a8a0f6a031c021001500ee010800700760d740374061800e2aba01dc003000e02cc6438163014d00861138002802b030c0148d92800700540388003000e287200ac00700e22a8c00a806300e2001c0108093157e050c53184930246108c07a80db02ce037c013402180c601c4001800701260e3441981e7150900560318093022a315403b838900e2022400a80610766109c251812f0dce051c311861d00760f9c01080371cda01045ea4061802a018c049811518aa032c0038071004e02240a480750f1100560318093022a3154065800700e2009c6cc8003046e018404c830d093e005425187f91036020a00ac06300c2024c08a8003046e022404a881b0aae18cc00a8d30812b000c003807101263664031811518aa009c0308099061a032c04a409983ce2c8a04ac237011208bc10887f48043109c25183b300760084620876c812701c4001800713520814563408380c204342168eaf00f60e241d984a3005604bc3738681007618a416783e70eda177c07583550992028203ac12302522b6a030c38900c101c659f8063824a000a025c4b90f22122424980ce808300d409c81328043128c21384091b21000e0038021152a000c0208021117202240258427077e042c0a3801f06c221f2025c0210082012c001807519e602240a480cb00c601c45488129010612bc0c883270fdd020e24481290fe501d6020810b000501c604180ac809701040668021003d010602580218006010401081350015008601080410006001c04480710196042c0a4800717ee03bc04684cd00ea048c56d408d800e254a038cd5f01be040c0f9807080430104010804c808302340208003006e34c4049408d8006047c020407581861e22020c021001a008400180410b36345420640418082267a001c07500062a3a03ac00300ea007a041c08f0c7e2fda03ac07501be000c03a8a93000e020c54a83b5006e0e3406b88b906c205b40ef84eb1aa60fe41f483850a4a2a2c1d481651521020e0038a9501ae0e34169803706c20a7c0ef84eb0c5a2a5c30880cb00c6200203ac003009700844cd4003973e000c02580210019000e001807501cd000e001807580422cfc0268073806e2dda026c0071351000e010805b004a00341c98037000603bc04140038926030c0968003015100860fc8a9303f2044c04a8021009a15d40038b510386321c5b140658712312c039404d87120132010c1f9004202344a84021812a01d408981f90132166c016802112e2321c68a897880430ed41c4802918ae1a74010827115ae019406040218052315c34e86e90186364c5a7891d15b2367c69e807b0a6a0fec010839910e2028a04cc00712f62d4406180291b26315c33b8b6280eb025408983b103f20d540658075026e22a4003897b16ce00a424f8d930ffa128c5b1409582260254025c575009502560fc8abd03f22b4c4a84009957e001c249800914c5023607880291d2101be5578c871585019603d810d09461b9c0cf877a80c703dc4a24027812a254a005c007017d002609180990d96002a003c0070012037c01380ec800f009c003808d128100260048027973e018c013806500db0ecc0624065804e018c04685550b3e0d84062814d09ce0ec410c815507be16ec25d868300d9009e0318b55004e1c12031c027011a0224031821500de155462780cb02560192037c027000e016c04683650fc21c12031c027000e01bc04781f9189e038a015c3b31719001e0158007006e36d40158b5501a6018c0468a6502a207fc50f40d3800e00dc0158db500c600ac013808d15d207cc5aa8adc800f00ac003806380560d84061808d00ba316a017c01101a900ae0468017005e018c069802a80c7018c5cf81ed01f5018e013801e805f03a4017806281d3023400b8027075e0224061811a80cb08bc3c5406380fa001e0448006804f009c5aa80271c360442013c06300ca009c017c0c3075e00ba051c2d1099a2b02040cc4f0225009e040806300ca0564074815b0b5a124c07f81f90146139c6da814d004e0fcc66386ad0e2639142a5415b83e2259a0acc06303e215540408073128502060318081189e044607381f900c502060f8808081ab0d541c38d5703c60cf2032c06300fa0022031cb9f00c900ae01e807f0056018a032c00d16aa0354088803d075e01944cc4111973e0442031c3af00c504b62c8812783ee0402088c08d132d043e3c9878f07aa1e42076c08d002d035606a84cf01d302342aa804b870e) (ReplayFast.packedGroup 6 0xc11b802d0109003e12e80038032000c01880268007009400d806b00e201a4014804b00ba030c01180cb0056019c6b280770006020c1c6803d05a6005414f8361001e358403a402b804a017401180710052012c1ad8da1005e1e7200cc029003100960148019004a089c01d802700de00f420f802b00ce0cb41d286eb1b7100ae015804a8077012c1c38c4a804b0094018c031189e00f2014c04b007600a41ae803f0196010c09d8026808700fc0354029807e01ac014803f0196009c025836100ce030c01d806f07fe35a400187fb1b52354a014c04b19ce2d5403284e700c600a40ff803c807f00fc021804a807f00fc040404396aa018a01fc04b0b5a012c1b08156805300a4025403b8076012c25180148077012c0e180238096009401d803f00f6008c5aa807d03fe013a01fc361115500ee01281350031008e1d9801b004a017c013838b0b3e008c68a83dd00c201ec02c847b0b060c34061810f0f021e6c45f4025804a00c65cf81f90005009621c8005007a167c018845d004e017c1b0814d00760d0c6d4803f083e11f41ff86a3106e1564012403b9bda019a018c06f007a00c45cf8003004e006c6b2806a8063019c21c8ded0009009e26781f912a2015c02d40238716023200dc01b00462e7c0014023806201b401d802300360814013402380620e1c011400f801e34cc5ea8d508077006c01e40318036012a011c5ad0e4d006e0118c8d0956356c00d804d027a0f040e483731ba200c423840239ab6013400280230a82006c02683c1191a00c65f780868047013474680048037006c016823704ee00c200dc02300360f040268005084e04fc018c04d027a0f040298e18803712b409e83c1009a008c00286e10c82109c02a801b1c6201e46ad8323006208ac5a18c8d02fa1bf46f88101056e09942e4882b0a720e14229814a807316fc5d64023895a16a41c3885a803704f42568e31078201e402a80391ab6199c51e8d35191a2dcc00d8011105a0c840bd872d183204fc0118051173a010c2d78def00760472028cb73027a34d4026822c80730154047813d095a38c41e0803901221b845f086411ab60f9c03c80b70eda09ec02881c081230134002408f827a12b4026803909ca0f0403c8005084e1b846a48ceb0c82138a02ac08f00aa28f2047c4ad027a0f04238837319a201340c2800480ab12b409e83770c8e01346c68b72809b2e7c64d8055011e089c026408f870e072202aca3d00a2015409e864f0e5a12b4651405780ae0edc062408d8b461d3a043c64d028a021a045c05d0195011e1398046804b0e940124089806e154a043c2ff013501de03b80790005020e60b804a8103079c013404980b6020402d8153001a0124025407f80f20372001c00312fd01f60018a4480f7000c51c40758006286a038c003113501be0018a1480d7000c503406980062272033c003141d018e0018a0880c3000c523405f8006286202cc003144d015e001893c809f000c517400580060012026c1091199012e001806a808b02f405f40418006089c002403d8006285a014c0af004f000c505402587fe3aa462140198006284a003c1d104c500160358001804a2e7c0038001000a003474f805b1d3e006409580ff09260ef402a8cc90d5a1d0c6e081668033000400b4005800a009c00c80fd017a025a013ce9f00bd00660148cc90d563314052400591b603ca000c001004e0c6400c8131020a00ec0024019804e003401e8b730442323418c8237005a02e400c403d80823a7c01e404181f202a201ec03d02421cdc02d80bf018e14b435180a4807b031c05f852d075602a45f3870f17fe07c41f984e500fd00ee5b98a3d0442006c03340278202002e0fa800c800b00140bd4007804a007c003800a8043079c03f400b824a007c00580e50016032c00b812b004e2e7c1e080fd013e084c0a081cf00421e2a013c0170256032c025400b989e005c07f807d019604ac005804b02320f0446e402180a60bda005c0cb0f0e00260958016800f001c0048e3b00190026004801f040a039a004c0070212021c0064007800e007c07382030201001e0038ba1001a0404100801e800f001c5cf800c800f0404103807e8007009c0058009000e000c5aa80408007002c01e85a7000637cc5c9803b0042009e01e800b182e009a01ec009000e2b1c01e80370012000c003800b10ba05fa01ec007001200f45634041952a07f454240218012001c5618021155d00f60fc8026807700ec00180090016013c1ec846b1b520d8c0038ac30012001c3e48aae80770024046402780120132005c00b0013089c59f80e7167e00240018e3b024d00260018009000212ac00ac3870b29003e2de8e5880132cfc0738015004e00241028a90801300ec0138015001e08140048b550a2d00261d6809101b20384004400f804e00541028003167e003c047403b804e005402b83571bbe00ac102820b011500ae27f8068802b2cfc013800303d208dc01680590029009e59f800c804300f46dc86f30d4a1aec33c8c8f1875005602d80c9016a031c05283ad001336e437986a50d76097a001c003167e0022001c003000e29d2004c01700070084004800b182e000a004c0090042005400180070112046408b862b0076032c013800b00560ecc21388ab18da051c19a874d187a010465c402b802a))) (q (ReplayFast.packedGroup 3 0x52014c04902a6022c3c24027800a00960928000803f0d94013401d8066009a007c01f001d002602e800880270014000400f801e0074009400380fe000a011c2f10005007e70780028003000400f401980020c9a00ac001065100461e08002801f0ef40014005800201cc00284e716aa1c12002c003076e0e1c1b084a907b616a40ef801107c22cfc007800300020bf40d38004801f000c000804710a9001628f82fd0bfd0006001825d0002003c1138005002a18ac0834015801e1684220400f800207e400780e68003003c001800d002a08dc01680370d121b940004015802a006400180450149006604e8002802b) (q (ReplayFast.packedGroup 2 0x340458009072a005c05d830d093e00a43c88019097e004400180150a8a001c010400d803a0224006800b044e00d42bc801b0026167c2ce80bf018e02ec00780a51b720ffc06886f100720db4398823917a500761ca801d09ce007c19e400d800a0032005c005000200840b080050202022400540158046) (ReplayFast.packedGroup 0 0x2800100820092000c027000a002c2ce801d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20139 : (runProg 6 (evenMask 217) (s20139,get4 s20139 0) p20139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5019 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1109 22),Z7034,(R u22 Z1109 22),(R u22 Z1109 22)⟩,Z2207,(R u121 Z3132 121)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z6070,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u91 Z1389 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2438,Z3300⟩,⟨⟨Z687,Z6398,Z687,Z687⟩,⟨(R u91 Z1598 91),Z7506,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2627 116),Z3690⟩,⟨⟨Z830,Z6885,Z830,Z830⟩,(R u101 Z1902 101),Z2867,Z4526⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5665 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,Z7065,Z1182,Z1182⟩,(R u37 Z2284 37),Z3199⟩,⟨⟨(R u65 Z443 65),Z6114,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),(R (R Z7245 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2455,Z3353⟩,⟨⟨Z724,Z6704,Z724,Z724⟩,⟨Z1651,Z7565,Z1651,Z1651⟩,(R u116 Z2698 116),Z3757⟩,⟨⟨(R u27 Z941 27),(R (R Z6909 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1961 37),(R u116 Z2898 116),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5834,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1216 22),Z7140,(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R Z2353 u38 38),Z3240⟩,⟨⟨(R u44 Z574 44),(R (R Z6198 u10 10) u74 74),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1506,(R (R Z7284 u10 10) u74 74),Z1506,Z1506⟩,(R Z2487 u108 108),Z3441⟩,⟨⟨Z765,(R (R Z6749 u10 10) u74 74),Z765,Z765⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7703,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u22 Z2768 22),Z3875⟩,⟨⟨Z1016,Z6944,Z1016,Z1016⟩,(R u101 Z1999 101),(R u121 Z2936 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5976,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1328 u10 10),(R (R Z7185 u10 10) u74 74),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2404,Z3271⟩,⟨⟨(R Z642 u5 5),Z6286,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1551 u86 86),Z7409,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2574,Z3591⟩,⟨⟨Z789,Z6792,Z789,Z789⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7840,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z2815,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z6983,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,(R Z2063 u72 72),(R u121 Z2978 121),(R (R Z4893 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5063 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u22 Z1113 22),(R (R Z7039 u10 10) u74 74),(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R Z2220 u108 108),(R u121 Z3142 121)⟩,⟨⟨Z300,Z6090,Z300,Z300⟩,⟨(R u91 Z1393 91),(R (R Z7227 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 Z2442 44),Z3309⟩,⟨⟨Z705,Z6463,Z705,Z705⟩,⟨Z1621,Z7519,Z1621,Z1621⟩,(R u116 Z2676 116),Z3696⟩,⟨⟨(R Z878 u85 85),Z6892,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1933 101),Z2875,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z7079,Z1194,Z1194⟩,(R u101 Z2307 101),Z3203⟩,⟨⟨(R u27 Z522 27),Z6158,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1455 21),(R (R Z7259 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2469,Z3373⟩,⟨⟨Z733,Z6716,Z733,Z733⟩,⟨Z1657,Z7652,Z1657,Z1657⟩,(R u37 Z2708 37),Z3787⟩,⟨⟨(R u91 Z971 91),(R (R Z6915 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1971 37),(R u116 Z2902 116),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5851,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1250 u72 72) u86 86),Z7164,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,Z2367,Z3251⟩,⟨⟨Z608,(R (R Z6204 u10 10) u74 74),Z608,Z608⟩,⟨(R u22 Z1511 22),(R (R Z7291 u10 10) u74 74),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u121 Z2519 121),Z3469⟩,⟨⟨Z772,(R (R Z6755 u10 10) u74 74),Z772,Z772⟩,⟨(R Z1788 u36 36),Z7782,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2800,Z3883⟩,⟨⟨Z1026,Z6953,Z1026,Z1026⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2942 121),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6024,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1357 u74 74),(R (R Z7191 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2418,Z3277⟩,⟨⟨Z668,Z6339,Z668,Z668⟩,⟨(R u27 Z1570 27),Z7431,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2580 116),Z3642⟩,⟨⟨(R Z801 u8 8),Z6803,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1879 37),Z2830,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),Z7004,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,(R u121 Z2096 121),(R u121 Z2982 121),(R (R Z4901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5189,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1151 21),(R (R Z7045 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u44 Z2230 44),Z3172⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6096,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z7233 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u44 Z2447 44),Z3314⟩,⟨⟨Z712,Z6589,Z712,Z712⟩,⟨Z1634,Z7537,Z1634,Z1634⟩,(R u116 Z2686 116),Z3743⟩,⟨⟨(R u22 Z901 22),Z6899,(R u22 Z901 22),(R u22 Z901 22)⟩,(R u101 (R u98 Z1937 98) 101),Z2889,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1198 u85 85),Z7090,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2316 101),Z3207⟩,⟨⟨(R u91 Z546 91),(R (R Z6174 u10 10) u74 74),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,(R (R Z7264 u10 10) u74 74),Z1483,Z1483⟩,Z2476,Z3382⟩,⟨⟨Z752,Z6722,Z752,Z752⟩,⟨(R u98 Z1751 98),Z7661,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u101 Z2732 101),Z3824⟩,⟨⟨(R u91 Z980 91),Z6926,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1985 101),Z2909,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5872,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7171,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2374,Z3262⟩,⟨⟨(R Z616 u108 108),(R (R Z6224 u10 10) u74 74),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1533,Z7334,Z1533,Z1533⟩,Z2541,Z3508⟩,⟨⟨Z776,(R (R Z6761 u10 10) u74 74),Z776,Z776⟩,⟨(R Z1815 u97 97),Z7794,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2804 u86 86),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),Z6958,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u57 Z2947 57),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z6034 u10 10) u74 74),Z191,Z191⟩,⟨(R u91 Z1379 91),(R (R Z7197 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2430,Z3284⟩,⟨⟨Z673,Z6370,Z673,Z673⟩,⟨(R u91 Z1584 91),Z7474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u98 Z2586 98),Z3649⟩,⟨⟨Z810,Z6853,Z810,Z810⟩,(R u101 Z1889 101),Z2855,Z4182⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),Z7013,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,(R Z2112 u97 97),(R u121 (R u91 Z3029 91) 121),(R Z4927 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1162 21),(R (R Z7051 u10 10) u74 74),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u44 (R Z2248 u36 36) 44),Z3187⟩,⟨⟨(R Z349 u72 72),Z6100,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1423 91),(R (R Z7239 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2451,Z3319⟩,⟨⟨(R Z719 u74 74),Z6666,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1646,Z7554,Z1646,Z1646⟩,(R u116 Z2694 116),Z3752⟩,⟨⟨(R Z932 u86 86),(R (R Z6903 u10 10) u74 74),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u101 Z1941 101),Z2894,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5770 u36 36),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u22 Z1202 22),Z7112,(R u22 Z1202 22),(R u22 Z1202 22)⟩,Z2329,Z3211⟩,⟨⟨(R u91 Z555 91),(R (R Z6186 u10 10) u74 74),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1498 u85 85),(R (R Z7270 u10 10) u74 74),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2483 u108 108),Z3388⟩,⟨⟨Z757,Z6729,Z757,Z757⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7675,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2748 u85 85),Z3861⟩,⟨⟨Z1003,Z6934,Z1003,Z1003⟩,(R u101 Z1995 101),(R u121 Z2931 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5956,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7177 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2379,Z3266⟩,⟨⟨Z622,(R (R Z6230 u10 10) u74 74),Z622,Z622⟩,⟨(R Z1547 u86 86),Z7389,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R (R Z2567 u34 34) u52 52),Z3572⟩,⟨⟨Z781,Z6781,Z781,Z781⟩,⟨(R u98 Z1848 98),Z7811,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2808,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u116 Z1035 116),Z6977,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z2059 u72 72),(R u121 Z2973 121),(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6054,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1384 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2434,Z3293⟩,⟨⟨Z680,Z6391,Z680,Z680⟩,⟨(R u91 Z1591 91),Z7487,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u52 52),Z3665⟩,⟨⟨Z826,Z6875,Z826,Z826⟩,(R u101 Z1895 101),Z2859,Z4226⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),Z7025,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,(R (R Z2166 u74 74) u108 108),Z3052,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5020 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1110 22),Z7035,(R u22 Z1110 22),(R u22 Z1110 22)⟩,Z2214,(R u121 Z3136 121)⟩,⟨⟨(R Z295 u72 72),Z6078,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1390 91),(R (R Z7212 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2439,Z3302⟩,⟨⟨Z691,Z6460,Z691,Z691⟩,⟨Z1606,Z7509,Z1606,Z1606⟩,(R u116 Z2630 116),Z3691⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6886,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1903 101),Z2868,Z4546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z7068,Z1183,Z1183⟩,(R u37 Z2285 37),Z3200⟩,⟨⟨(R u65 Z450 65),Z6116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),(R (R Z7246 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2463,Z3355⟩,⟨⟨Z726,Z6713,Z726,Z726⟩,⟨Z1652,Z7566,Z1652,Z1652⟩,(R u116 Z2699 116),Z3776⟩,⟨⟨(R u27 Z945 27),(R (R Z6911 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1962 37),Z2899,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1234,Z7142,Z1234,Z1234⟩,(R Z2355 u38 38),Z3245⟩,⟨⟨(R u44 Z583 44),(R (R Z6201 u10 10) u74 74),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1507,(R (R Z7285 u10 10) u74 74),Z1507,Z1507⟩,(R u57 Z2490 57),Z3443⟩,⟨⟨Z768,(R (R Z6750 u10 10) u74 74),Z768,Z768⟩,⟨Z1765,Z7718,Z1765,Z1765⟩,(R Z2774 u38 38),Z3880⟩,⟨⟨(R u116 Z1019 116),Z6945,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z2000 101),(R u121 Z2937 121),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5986,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1344,(R (R Z7186 u10 10) u74 74),Z1344,Z1344⟩,Z2406,Z3272⟩,⟨⟨Z645,Z6293,Z645,Z645⟩,⟨(R Z1552 u86 86),Z7426,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u98 Z2577 98),Z3613⟩,⟨⟨Z790,Z6795,Z790,Z790⟩,⟨(R u98 Z1857 98),Z7846,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2817,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u22 (R u21 Z1049 21) 22),Z6986,(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,(R u57 Z2076 57),(R u121 Z2979 121),(R (R Z4898 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5141,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u22 Z1114 22),(R (R Z7041 u10 10) u74 74),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R Z2221 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6092,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),(R (R Z7229 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2443,Z3310⟩,⟨⟨Z706,Z6482,Z706,Z706⟩,⟨Z1622,Z7533,Z1622,Z1622⟩,(R u116 Z2677 116),Z3727⟩,⟨⟨Z883,Z6895,Z883,Z883⟩,(R u101 Z1934 101),Z2879,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),Z7080,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z2310 101),Z3204⟩,⟨⟨(R u27 Z531 27),Z6162,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R (R Z7260 u10 10) u74 74),Z1470,Z1470⟩,Z2470,Z3375⟩,⟨⟨Z739,Z6717,Z739,Z739⟩,⟨Z1658,Z7654,Z1658,Z1658⟩,(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨⟨(R u91 Z973 91),(R (R Z6916 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1972 37),(R u116 Z2903 116),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5869,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z7165,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,Z2368,Z3258⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6210 u10 10) u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u22 Z1514 22),(R (R Z7292 u10 10) u74 74),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u121 Z2523 121),Z3470⟩,⟨⟨Z773,(R (R Z6756 u10 10) u74 74),Z773,Z773⟩,⟨(R Z1812 u97 97),Z7784,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2801 u86 86),Z3891⟩,⟨⟨Z1027,Z6954,Z1027,Z1027⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u121 Z2943 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6026,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1358 u74 74),(R (R Z7193 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2421,Z3279⟩,⟨⟨Z669,Z6354,Z669,Z669⟩,⟨(R u27 Z1571 27),Z7435,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 (R u98 Z2581 98) 116),Z3644⟩,⟨⟨(R Z803 u8 8),Z6804,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1880 37),Z2841,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),Z7006,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,(R u121 Z2100 121),(R u57 (R u27 Z3012 27) 57),(R (R Z4902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5191,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1152 21),(R (R Z7047 u10 10) u74 74),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u44 Z2233 44),Z3174⟩,⟨⟨(R Z326 u5 5),Z6097,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1403 27),(R (R Z7235 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2448 44),Z3315⟩,⟨⟨Z713,Z6591,Z713,Z713⟩,⟨Z1640,Z7543,Z1640,Z1640⟩,(R u116 Z2688 116),Z3746⟩,⟨⟨Z924,Z6900,Z924,Z924⟩,(R u101 (R u98 Z1938 98) 101),(R u116 Z2890 116),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5751,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1199,Z7092,Z1199,Z1199⟩,(R u101 Z2317 101),Z3208⟩,⟨⟨(R u91 Z548 91),(R (R Z6176 u10 10) u74 74),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),(R (R Z7266 u10 10) u74 74),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2477,Z3384⟩,⟨⟨Z753,Z6725,Z753,Z753⟩,⟨(R u98 Z1752 98),Z7662,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u101 Z2734 101),Z3833⟩,⟨⟨Z985,Z6927,Z985,Z985⟩,(R u101 Z1986 101),(R u57 Z2916 57),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5953,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7173 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2375,Z3263⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6225 u10 10) u74 74),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1539,Z7337,Z1539,Z1539⟩,(R Z2563 u52 52),Z3509⟩,⟨⟨Z777,(R (R Z6762 u10 10) u74 74),Z777,Z777⟩,⟨(R Z1817 u97 97),Z7803,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2805 u86 86),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),Z6973,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2042,(R u57 Z2948 57),(R (R Z4877 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6036 u10 10) u74 74),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1380 91),(R (R Z7199 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2431,Z3285⟩,⟨⟨Z674,Z6380,Z674,Z674⟩,⟨(R u91 Z1585 91),Z7476,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u98 Z2587 98),Z3651⟩,⟨⟨Z819,Z6861,Z819,Z819⟩,(R u101 Z1891 101),Z2856,Z4198⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),Z7014,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,Z2117,(R u121 (R u91 Z3038 91) 121),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1164 21),(R (R Z7052 u10 10) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u44 (R Z2249 u36 36) 44),Z3192⟩,⟨⟨(R Z350 u72 72),(R (R Z6102 u10 10) u74 74),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z7240 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2452 44),Z3341⟩,⟨⟨Z721,Z6678,Z721,Z721⟩,⟨Z1647,Z7556,Z1647,Z1647⟩,(R u116 Z2695 116),Z3754⟩,⟨⟨Z933,(R (R Z6905 u10 10) u74 74),Z933,Z933⟩,Z1958,Z2895,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5773 u36 36),Z88,Z88⟩,⟨(R u22 Z1205 22),Z7113,(R u22 Z1205 22),(R u22 Z1205 22)⟩,Z2339,Z3219⟩,⟨⟨(R u91 Z557 91),(R (R Z6188 u10 10) u74 74),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),(R (R Z7271 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2484 u108 108),Z3390⟩,⟨⟨Z758,Z6730,Z758,Z758⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7676,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2753,Z3866⟩,⟨⟨(R Z1011 u52 52),Z6935,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1996 101),(R u121 Z2932 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z139,Z5958,Z139,Z139⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7179 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2380,Z3268⟩,⟨⟨Z625,Z6270,Z625,Z625⟩,⟨(R Z1548 u86 86),Z7390,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u116 Z2568 116),Z3574⟩,⟨⟨Z783,Z6784,Z783,Z783⟩,⟨(R u116 Z1850 116),Z7815,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2810,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1036,Z6979,Z1036,Z1036⟩,(R Z2060 u72 72),(R u121 Z2974 121),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6056,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1385 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2435,Z3294⟩,⟨⟨Z681,Z6392,Z681,Z681⟩,⟨(R u91 Z1592 91),Z7501,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2621 116),Z3666⟩,⟨⟨(R Z827 u72 72),Z6881,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1896 101),Z2861,Z4242⟩,⟨⟨(R u22 Z1106 22),Z7026,(R u22 Z1106 22),(R u22 Z1106 22)⟩,Z2170,(R u116 Z3096 116),(R Z5013 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5036,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1111 22),(R (R Z7037 u10 10) u74 74),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R Z2217 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6080,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u91 Z1391 91),(R (R Z7213 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u44 Z2440 44),Z3303⟩,⟨⟨Z700,Z6461,Z700,Z700⟩,⟨Z1618,Z7513,Z1618,Z1618⟩,Z2646,Z3692⟩,⟨⟨(R u65 Z859 65),Z6887,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 (R Z1904 u97 97) 101),Z2869,Z4666⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5716 u36 36),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1184,Z7074,Z1184,Z1184⟩,(R u37 Z2291 37),Z3201⟩,⟨⟨(R Z455 u74 74),Z6134,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1430 91),(R (R Z7247 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2464,Z3359⟩,⟨⟨Z728,(R (R Z6714 u10 10) u74 74),Z728,Z728⟩,⟨Z1655,Z7634,Z1655,Z1655⟩,Z2700,Z3784⟩,⟨⟨(R u27 Z954 27),(R (R Z6912 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1969 37),Z2900,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1248 u72 72) u86 86),Z7160,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,Z2358,Z3246⟩,⟨⟨(R u44 Z585 44),(R (R Z6202 u10 10) u74 74),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u22 Z1508 22),(R (R Z7286 u10 10) u74 74),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u57 Z2499 57),Z3446⟩,⟨⟨Z770,(R (R Z6752 u10 10) u74 74),Z770,Z770⟩,⟨(R Z1786 u36 36),Z7722,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2780,Z3881⟩,⟨⟨(R u116 Z1022 116),Z6947,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2011,(R u121 Z2940 121),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6018,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1354 u74 74),(R (R Z7188 u10 10) u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2414,Z3273⟩,⟨⟨Z665,Z6295,Z665,Z665⟩,⟨(R u27 Z1558 27),Z7428,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2578 116),Z3614⟩,⟨⟨Z796,Z6798,Z796,Z796⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7847,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2821,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7001,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u57 Z2080 57),(R u121 Z2980 121),(R (R Z4899 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5175,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z1115 22),(R (R Z7042 u10 10) u74 74),(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u44 Z2226 44),(R u121 Z3144 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6093,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z7230 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2444,Z3311⟩,⟨⟨Z707,Z6488,Z707,Z707⟩,⟨Z1626,Z7534,Z1626,Z1626⟩,(R u116 Z2680 116),Z3729⟩,⟨⟨(R u22 Z894 22),Z6896,(R u22 Z894 22),(R u22 Z894 22)⟩,(R u101 Z1935 101),(R u116 Z2886 116),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5747,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u85 85),Z7086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2311 101),Z3205⟩,⟨⟨(R u91 Z541 91),Z6166,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R (R Z7262 u10 10) u74 74),Z1476,Z1476⟩,Z2471,Z3376⟩,⟨⟨Z747,Z6719,Z747,Z747⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7657,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 (R u21 Z2716 21) 37),Z3811⟩,⟨⟨(R u91 Z977 91),Z6918,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1973 37),(R u116 Z2904 116),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5870,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1252 u72 72),Z7166,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2369,Z3259⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z6214 u10 10) u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u22 Z1515 22),Z7311,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u121 Z2529 121),Z3472⟩,⟨⟨Z774,(R (R Z6758 u10 10) u74 74),Z774,Z774⟩,⟨(R Z1813 u97 97),Z7785,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2802 u86 86),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u116 Z1028 116),Z6956,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z2944 121),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6030,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1377 27),(R (R Z7194 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3281⟩,⟨⟨Z670,Z6358,Z670,Z670⟩,⟨(R u27 Z1572 27),Z7465,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 (R u98 Z2583 98) 116),Z3645⟩,⟨⟨Z804,Z6821,Z804,Z804⟩,(R u37 Z1885 37),Z2853,Z4114⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),Z7007,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,(R u121 Z2102 121),(R u57 (R u27 Z3014 27) 57),(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5543 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R (R Z7048 u10 10) u74 74),Z1158,Z1158⟩,(R u44 Z2239 44),Z3178⟩,⟨⟨(R Z347 u72 72),Z6098,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1421 91),(R (R Z7236 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2449,Z3316⟩,⟨⟨Z717,Z6618,Z717,Z717⟩,⟨Z1642,Z7544,Z1642,Z1642⟩,(R u116 Z2690 116),Z3749⟩,⟨⟨(R Z930 u86 86),(R (R Z6901 u10 10) u74 74),(R Z930 u86 86),(R Z930 u86 86)⟩,(R u101 Z1939 101),(R u116 Z2891 116),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5761 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1200 u85 85),Z7109,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2320 101),Z3209⟩,⟨⟨(R u91 Z550 91),(R (R Z6178 u10 10) u74 74),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1495 u85 85),(R (R Z7267 u10 10) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2481,Z3385⟩,⟨⟨Z754,Z6726,Z754,Z754⟩,⟨(R u98 Z1753 98),Z7664,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u101 Z2738 101),Z3843⟩,⟨⟨Z989,Z6929,Z989,Z989⟩,(R u101 Z1987 101),(R u57 Z2929 57),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5954,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7174 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2376,Z3264⟩,⟨⟨Z618,(R (R Z6226 u10 10) u74 74),Z618,Z618⟩,⟨Z1542,Z7338,Z1542,Z1542⟩,(R (R Z2564 u34 34) u52 52),Z3519⟩,⟨⟨Z778,(R (R Z6763 u10 10) u74 74),Z778,Z778⟩,⟨(R u98 Z1845 98),Z7807,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2806,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u116 Z1033 116),Z6974,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z2054,(R u57 Z2954 57),(R (R Z4879 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6040,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1381 91),(R (R Z7200 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2432,Z3288⟩,⟨⟨Z675,Z6389,Z675,Z675⟩,⟨(R u91 Z1586 91),Z7480,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2594,Z3661⟩,⟨⟨Z822,Z6871,Z822,Z822⟩,(R u101 Z1892 101),Z2857,Z4206⟩,⟨⟨(R u22 (R u21 Z1103 21) 22),Z7022,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,(R u98 Z2148 98),(R u121 (R u91 Z3040 91) 121),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5610 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,Z7056,Z1180,Z1180⟩,Z2276,Z3194⟩,⟨⟨Z352,(R (R Z6104 u10 10) u74 74),Z352,Z352⟩,⟨(R u91 Z1425 91),(R (R Z7242 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2453 44),Z3351⟩,⟨⟨(R Z722 u74 74),Z6680,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1648,Z7559,Z1648,Z1648⟩,(R u116 Z2696 116),Z3755⟩,⟨⟨(R Z934 u86 86),(R (R Z6906 u10 10) u74 74),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u37 Z1959 37),(R u116 Z2896 116),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5819,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1208,Z7119,Z1208,Z1208⟩,(R Z2350 u38 38),Z3233⟩,⟨⟨Z560,(R (R Z6189 u10 10) u74 74),Z560,Z560⟩,⟨Z1500,(R (R Z7280 u10 10) u74 74),Z1500,Z1500⟩,Z2485,Z3401⟩,⟨⟨Z759,(R (R Z6731 u10 10) u74 74),Z759,Z759⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7699,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2755,Z3868⟩,⟨⟨(R Z1013 u52 52),Z6940,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u101 Z1997 101),(R u121 Z2933 121),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5962 u10 10) u74 74),Z141,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7180 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2382,Z3269⟩,⟨⟨(R Z639 u5 5),Z6274,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1549,Z7399,Z1549,Z1549⟩,(R u116 (R u98 Z2570 98) 116),Z3575⟩,⟨⟨Z784,Z6788,Z784,Z784⟩,⟨Z1851,Z7834,Z1851,Z1851⟩,Z2811,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u22 (R u21 Z1043 21) 22),Z6980,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,(R Z2061 u72 72),(R u121 Z2975 121),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z6058,Z247,Z247⟩,⟨(R u91 Z1387 91),(R (R Z7207 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2436 44),Z3297⟩,⟨⟨Z685,Z6394,Z685,Z685⟩,⟨(R u91 Z1596 91),Z7503,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2623 116),Z3670⟩,⟨⟨(R Z828 u72 72),Z6882,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1897 101),Z2862,Z4246⟩,⟨⟨(R u22 Z1107 22),Z7028,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u44 Z2172 44),(R Z3101 u108 108),(R Z5014 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5051,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1112 22),(R (R Z7038 u10 10) u74 74),(R u22 Z1112 22),(R u22 Z1112 22)⟩,(R Z2219 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z6084,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u91 Z1392 91),(R (R Z7214 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 Z2441 44),Z3306⟩,⟨⟨Z701,Z6462,Z701,Z701⟩,⟨Z1620,Z7516,Z1620,Z1620⟩,(R u116 Z2674 116),Z3694⟩,⟨⟨(R u65 Z866 65),Z6889,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 (R u98 Z1932 98) 101),Z2873,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5734,Z35,Z35⟩,⟨Z1193,Z7076,Z1193,Z1193⟩,(R u101 Z2304 101),Z3202⟩,⟨⟨(R u27 Z518 27),Z6146,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z7257 u10 10) u74 74),Z1447,Z1447⟩,Z2465,Z3372⟩,⟨⟨Z729,Z6715,Z729,Z729⟩,⟨Z1656,Z7640,Z1656,Z1656⟩,(R u37 Z2703 37),Z3786⟩,⟨⟨(R u91 Z967 91),(R (R Z6914 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1970 37),Z2901,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5849,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1249 u86 86),Z7162,(R Z1249 u86 86),(R Z1249 u86 86)⟩,Z2365,Z3247⟩,⟨⟨Z596,(R (R Z6203 u10 10) u74 74),Z596,Z596⟩,⟨Z1510,(R (R Z7290 u10 10) u74 74),Z1510,Z1510⟩,(R u121 Z2516 121),Z3463⟩,⟨⟨Z771,(R (R Z6753 u10 10) u74 74),Z771,Z771⟩,⟨(R Z1787 u36 36),Z7774,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2790,Z3882⟩,⟨⟨(R u116 Z1025 116),Z6950,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z2941 121),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6020,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1356 u74 74),(R (R Z7190 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2415,Z3274⟩,⟨⟨Z666,Z6337,Z666,Z666⟩,⟨(R u27 Z1560 27),Z7429,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 (R u98 Z2579 98) 116),Z3620⟩,⟨⟨(R Z799 u8 8),Z6800,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u116 Z1863 116),Z7852,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2829,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),Z7003,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,(R u121 Z2093 121),(R u121 Z2981 121),(R (R Z4900 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5177,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,(R (R Z7044 u10 10) u74 74),Z1148,Z1148⟩,(R u44 Z2227 44),Z3158⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6095,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),(R (R Z7232 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2446 44),Z3312⟩,⟨⟨Z711,Z6578,Z711,Z711⟩,⟨Z1628,Z7536,Z1628,Z1628⟩,(R u116 Z2684 116),Z3742⟩,⟨⟨(R u22 Z896 22),Z6898,(R u22 Z896 22),(R u22 Z896 22)⟩,(R u101 (R u98 Z1936 98) 101),Z2887,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5748,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u85 85),Z7089,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2313 101),Z3206⟩,⟨⟨(R u91 Z544 91),(R (R Z6170 u10 10) u74 74),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,(R (R Z7263 u10 10) u74 74),Z1477,Z1477⟩,Z2475,Z3380⟩,⟨⟨Z751,Z6720,Z751,Z751⟩,⟨(R u98 Z1750 98),Z7658,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u101 Z2729 101),Z3823⟩,⟨⟨(R u91 Z979 91),Z6920,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1974 37),Z2905,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5871,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z7170,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,Z2371,Z3260⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6222 u10 10) u74 74),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1530,Z7318,Z1530,Z1530⟩,(R Z2537 u97 97),Z3475⟩,⟨⟨Z775,(R (R Z6759 u10 10) u74 74),Z775,Z775⟩,⟨(R Z1814 u97 97),Z7788,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2803 u86 86),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1029,Z6957,Z1029,Z1029⟩,(R (R Z2036 u8 8) u36 36),(R u121 Z2945 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6032,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1378 91),(R (R Z7196 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2429,Z3282⟩,⟨⟨Z671,Z6366,Z671,Z671⟩,⟨(R u91 Z1580 91),Z7466,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2585,Z3647⟩,⟨⟨Z807,Z6823,Z807,Z807⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2854,Z4146⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),Z7008,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,(R u121 Z2106 121),(R u57 (R u27 Z3015 27) 57),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5544 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1160 21),(R (R Z7050 u10 10) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u44 (R Z2245 u36 36) 44),Z3180⟩,⟨⟨(R Z348 u72 72),Z6099,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1422 91),(R (R Z7237 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2450,Z3317⟩,⟨⟨(R Z718 u74 74),Z6654,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1643,Z7552,Z1643,Z1643⟩,(R u116 Z2692 116),Z3750⟩,⟨⟨(R Z931 u86 86),(R (R Z6902 u10 10) u74 74),(R Z931 u86 86),(R Z931 u86 86)⟩,(R u101 Z1940 101),(R u116 Z2892 116),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5764 u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1201,Z7110,Z1201,Z1201⟩,(R u101 Z2322 101),Z3210⟩,⟨⟨(R u91 Z554 91),(R (R Z6180 u10 10) u74 74),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,(R (R Z7269 u10 10) u74 74),Z1496,Z1496⟩,(R Z2482 u108 108),Z3386⟩,⟨⟨Z755,Z6728,Z755,Z755⟩,⟨(R u98 Z1758 98),Z7673,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u101 Z2740 101),Z3854⟩,⟨⟨Z1001,Z6932,Z1001,Z1001⟩,(R u101 Z1988 101),(R u121 Z2930 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5955,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7176 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2377,Z3265⟩,⟨⟨Z621,(R (R Z6228 u10 10) u74 74),Z621,Z621⟩,⟨Z1545,Z7367,Z1545,Z1545⟩,(R (R Z2565 u34 34) u52 52),Z3564⟩,⟨⟨Z780,Z6765,Z780,Z780⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7810,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2807,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u116 Z1034 116),Z6976,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2058,Z2972,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6046,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2433,Z3292⟩,⟨⟨Z679,Z6390,Z679,Z679⟩,⟨(R u91 Z1590 91),Z7486,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2606,Z3663⟩,⟨⟨(R Z824 u72 72),Z6872,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u101 Z1893 101),Z2858,Z4210⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),Z7024,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,(R u98 Z2160 98),(R u121 (R u91 Z3041 91) 121),Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,Z7060,Z1181,Z1181⟩,(R u37 Z2278 37),Z3198⟩,⟨⟨(R Z429 u10 10),Z6106,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1426 91),(R (R Z7243 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u44 Z2454 44),Z3352⟩,⟨⟨(R Z723 u74 74),Z6684,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1649,Z7564,Z1649,Z1649⟩,(R u116 Z2697 116),Z3756⟩,⟨⟨(R Z935 u86 86),(R (R Z6908 u10 10) u74 74),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u37 Z1960 37),(R u116 Z2897 116),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5822,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1214 22),Z7139,(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R Z2351 u38 38),Z3234⟩,⟨⟨Z565,(R (R Z6190 u10 10) u74 74),Z565,Z565⟩,⟨(R u22 Z1502 22),(R (R Z7281 u10 10) u74 74),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R Z2486 u108 108),Z3403⟩,⟨⟨Z760,Z6734,Z760,Z760⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7700,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u22 Z2762 22),Z3873⟩,⟨⟨(R Z1014 u52 52),Z6943,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1998 101),(R u121 Z2934 121),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5974,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7182 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2403,Z3270⟩,⟨⟨(R Z640 u5 5),Z6282,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1550 u86 86),Z7408,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u116 Z2571 116),Z3579⟩,⟨⟨Z787,Z6791,Z787,Z787⟩,⟨(R u116 Z1854 116),Z7836,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2813,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z6981,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,(R Z2062 u72 72),(R u121 Z2976 121),(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6060,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2437,Z3298⟩,⟨⟨Z686,Z6395,Z686,Z686⟩,⟨(R u91 Z1597 91),Z7504,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2626 116),Z3689⟩,⟨⟨(R Z829 u72 72),(R (R Z6884 u10 10) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1901 101),Z2863,Z4250⟩,⟨⟨(R u22 Z1108 22),Z7030,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u44 Z2175 44),(R u57 Z3106 57),(R Z5017 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20139 ok20139)
