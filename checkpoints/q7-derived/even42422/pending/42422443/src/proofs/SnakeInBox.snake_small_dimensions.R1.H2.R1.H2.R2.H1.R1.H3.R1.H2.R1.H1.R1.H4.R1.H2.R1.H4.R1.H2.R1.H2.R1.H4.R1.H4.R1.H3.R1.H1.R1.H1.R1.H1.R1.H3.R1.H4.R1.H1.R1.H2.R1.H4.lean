import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 1044936280432255112) (lf 1080981569990737966) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5839167513) (lf 108864268763206) (lf 5839167513) (lf 5839167513)) (lf 1859795)) (node (node (lf 918820095555379332) (lf 116561655914580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953526453) (lf 1080990369439334496) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 1044931881311469600) (lf 123710025195679) (lf 123710025195679)) (lf 141304224719085)) (node (node (lf 10268893321) (lf 1116985076229275688) (lf 10268893321) (lf 10268893321)) (node (lf 106115557105825) (lf 882803943993278496) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041039229124) (lf 130857722839150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 53330676293661) (lf 1008916278163537948) (lf 53330676293661) (lf 53330676293661)) (node (lf 1925339) (lf 1152998479548645384) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 1062977070307278942) (lf 15906726115) (lf 15906726115)) (lf 3178845))) (node (node (node (lf 873787397950718084) (lf 878297595452440606) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132504104607919) (lf 1144024269400817728) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 108861047046214) (lf 14967087323) (lf 14967087323)) (lf 16980549861)) (node (node (lf 10805715081) (lf 1008923977362178134) (lf 10805715081) (lf 10805715081)) (node (lf 1126004373065261234) (lf 1135039062928752742) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 1062958374448578592) (lf 70925010329693) (lf 70925010329693)) (lf 69826438225983)) (node (node (lf 1286173) (lf 131955757809750) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 16577429584) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 120958896275536) (lf 131407143297191) (lf 131407143297191)) (lf 3490079)) (node (node (lf 123705863938193) (lf 9371954881531346681884) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 129754989658120) (lf 16040714439) (lf 16040714439)) (lf 1135037413930598604) (lf 3309929))) (node (node (node (lf 10134560903) (lf 1144021519011135528) (lf 10134560903) (lf 10134560903)) (node (lf 1482931) (lf 131956429357152) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 1071977666989375580) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 113643749955258445950943288)) (node (node (lf 14295441555) (lf 131956697751652) (lf 14295441555) (lf 14295441555)) (node (lf 1135012671898681500) (lf 16577331340) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 8657838113) (lf 12617908304) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)) (node (node (lf 12684894365) (lf 8264952076524132401176) (lf 12684894365) (lf 12684894365)) (node (lf 127008023060679) (lf 990900781685899334) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 8781541999571487998020) (lf 136904835916005) (lf 136904835916005)) (lf 3506487)) (node (node (lf 6778429481) (lf 1144046257351671838) (lf 6778429481) (lf 6778429481)) (node (lf 14698569875) (lf 103364428922906) (lf 14698569875) (lf 14698569875)) (lf 9372026984762366017742) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 878307492936286266) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466535) (lf 8412724220483030745172) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 129754184499226) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 2080579607) (lf 783712106733486108) (lf 2080579607) (lf 2080579607)) (node (lf 12819325103) (lf 122057804316766) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 122057602613328) (lf 15369789603) (lf 15369789603)) (lf 141304224751841)) (node (node (lf 10805829787) (lf 1144046256949018648) (lf 10805829787) (lf 10805829787)) (node (lf 127556839325832) (lf 129757942800488) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803241) (lf 999920069864292432) (lf 136905372803241) (lf 136905372803241)) (lf 3211591)) (node (node (lf 1384489) (lf 8486511172588747358248) (lf 1384489) (lf 1384489)) (node (lf 1098999269653364932) (lf 999887087602483232) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1085498367919587504) (lf 107214464483380)))) (node (node (node (node (lf 548883) (lf 131954482806808) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 1117024660661141550) (lf 7449600047) (lf 7449600047)) (node (lf 8120967253) (lf 127555966435432) (lf 8120967253) (lf 8120967253)) (lf 8389599349)) (node (node (lf 10671497351) (lf 125357748936804) (lf 10671497351) (lf 10671497351)) (node (lf 12953526425) (lf 1144046261780856928) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 891816091050360864) (lf 122610245099679) (lf 122610245099679)) (lf 141304224522429)) (node (node (lf 12416393353) (lf 131954281414720) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695665) (lf 129754385874976) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 107764756643908) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211529)) (node (node (lf 10625756967207516209176) (lf 1135017067730141212) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13758931085) (lf 8191075019440519381000) (lf 13758931085) (lf 13758931085)) (lf 1126030764565946594) (lf 3342685))) (node (node (node (lf 565253) (lf 963877533244899358) (lf 565253) (lf 565253)) (node (lf 132503030800529) (lf 9371954901322555981888) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967070931) (lf 129755660779590) (lf 14967070931) (lf 14967070931)) (lf 16443547829)) (node (node (lf 97316510998665) (lf 1117010368419266646) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115557187741) (lf 1144052859924365436) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338081) (lf 129753110151200) (lf 6510338081) (lf 6510338081)) (lf 141304358985919)) (node (node (lf 156136825421853) (lf 1135030261064368224) (lf 156136825421853) (lf 156136825421853)) (node (lf 1459221259480481796) (lf 16577822908) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 999920076172542044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326241)) (node (node (lf 123708011454617) (lf 1135039057962696732) (lf 123708011454617) (lf 123708011454617)) (node (lf 1958095) (lf 1062957273326321672) (lf 1958095) (lf 1958095)) (lf 69826438324271) (lf 3285391))) (node (node (node (lf 1368199) (lf 1008913530592428078) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 1035953272043389028) (lf 1482805) (lf 1482805)) (node (lf 123709890978005) (lf 1071978766501003358) (lf 123709890978005) (lf 123709890978005)) (lf 9445854497302812360888)) (node (node (lf 14295474329) (lf 1135033563021803622) (lf 14295474329) (lf 14295474329)) (node (lf 4362592287) (lf 107764153155652) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 15839232176) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590881)) (node (node (lf 121508719763613) (lf 131954818351128) (lf 121508719763613) (lf 121508719763613)) (node (lf 7896134315035445444742) (lf 1071965574978715718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 1062977068562448452) (lf 132506789404873) (lf 132506789404873)) (lf 3506491)) (node (node (lf 6912548903) (lf 1026930677478359080) (lf 6912548903) (lf 6912548903)) (node (lf 5704933445) (lf 990876589812842522) (lf 5704933445) (lf 5704933445)) (lf 9372026984762097385646) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 1135014320964337722) (lf 110512261111941) (lf 110512261111941)) (node (lf 2023615) (lf 1080990368634028116) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 1153024869035671578) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 10671562903) (lf 1008892088102420508) (lf 10671562903) (lf 10671562903)) (node (lf 17114325167) (lf 135805256433768) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 999920075367235676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)) (node (node (lf 14966595743) (lf 9371657643955939688476) (lf 14966595743) (lf 14966595743)) (node (lf 745539) (lf 693631317556019208) (lf 745539) (lf 745539)) (node (lf 9150666052579048063144) (lf 129757271015504) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663)) (node (node (lf 97318121824393) (lf 1080989266169593896) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839052823) (lf 1153009474933358624) (lf 5839052823) (lf 5839052823)) (lf 111830139851395718072385586) (lf 116561319952468)))) (node (node (node (node (lf 1335429) (lf 878294296783290396) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 1080980471284400186) (lf 16040468655) (lf 16040468655)) (node (lf 1549291054145634328) (lf 891820487754694724) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389566565)) (node (node (lf 95668115996806) (lf 136352865214584) (lf 95668115996806) (lf 95668115996806)) (node (lf 16711622809) (lf 1080990369707769956) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 1071960076145508384) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 126457260146790) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445602264933595545760) (lf 12013928528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798886) (lf 1071964476071067716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490067)) (node (node (lf 106113677910169) (lf 9298113862040845713436) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695823) (lf 882802293115224072) (lf 1695823) (lf 1695823)) (lf 139104396091621) (lf 3277151))) (node (node (node (lf 1155205) (lf 878300894658461736) (lf 1155205) (lf 1155205)) (node (lf 1080961229026295952) (lf 1008922878186094676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16846119067) (lf 122055186694224) (lf 16846119067) (lf 16846119067)) (lf 974951)) (node (node (lf 10109185075051814371347) (lf 1035951066443415619) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 139101174472885) (lf 806232303356608520) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 8781641058972081029152) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106334)) (node (node (lf 121506840682651) (lf 1117019161089736806) (lf 121506840682651) (lf 121506840682651)) (node (lf 7822338331541218279556) (lf 1112511166905303108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 1044957171957956702) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 8265006124671624773784) (lf 9150341752166807830558) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 184724396580942) (lf 1071931485487497224) (lf 184724396580942) (lf 184724396580942)) (lf 13503584176538449985582) (lf 3506547))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925874) (lf 131956832010342) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890928845) (lf 1153049057351958632) (lf 123709890928845) (lf 123709890928845)) (lf 2056315)) (node (node (lf 14295670941) (lf 139654084452478) (lf 14295670941) (lf 14295670941)) (node (lf 8523341883) (lf 135802974732358) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 129755526856772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002361)) (node (node (lf 121508719730829) (lf 8265096191712208519192) (lf 121508719730829) (lf 121508719730829)) (node (lf 128106595147973) (lf 16577822800) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1071965570347958342) (lf 128108608430249) (lf 128108608430249)) (lf 3547567)) (node (node (lf 11342766215) (lf 1135017068535447592) (lf 11342766215) (lf 11342766215)) (node (lf 7852433477) (lf 1071941383105658906) (lf 7852433477) (lf 7852433477)) (lf 132507192107185) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 963877535526600768) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543157) (lf 8412724221582542372950) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 1062977065743876122) (lf 53332690001951) (lf 53332690001951)) (lf 1711438235534573684)) (node (node (lf 14429642899) (lf 1144000076923781148) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 16577822860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1153042462698111068) (lf 7852564549) (lf 7852564549)) (lf 141303419248833)) (node (node (lf 14966579351) (lf 8264898035527627112476) (lf 14966579351) (lf 14966579351)) (node (lf 1679555) (lf 882782501905924104) (lf 1679555) (lf 1679555)) (node (lf 9150666052578913616040) (lf 1071984262045827152) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260747)) (node (node (lf 128105521225897) (lf 1117024660258488360) (lf 128105521225897) (lf 128105521225897)) (node (lf 122609976533143) (lf 11812307024) (lf 122609976533143) (lf 122609976533143)) (lf 2007251) (lf 126456924602470)))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 1135039059975962682) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 1044942875085570116) (lf 6241869851) (lf 6241869851)) (lf 16980582645)) (node (node (lf 113261375897734) (lf 1008922877850550356) (lf 113261375897734) (lf 113261375897734)) (node (lf 11585104751532957909018) (lf 1117024664285020260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371950412022486253726) (lf 8560172043696106668064) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2089087)) (node (node (lf 981871590655615122) (lf 131955623592020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 565315) (lf 140754065686656) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 1044943977818423366) (lf 131407277777095) (lf 131407277777095)) (lf 3490077)) (node (node (lf 123708011454623) (lf 8412724189696705167388) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989319) (lf 1153018270757945352) (lf 6375989319) (lf 6375989319)) (lf 9298240007368016167116) (lf 3359079))) (node (node (node (lf 1543577607) (lf 1026927928699289640) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 1144030867007455316) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 140746884644944) (lf 68725987057749) (lf 68725987057749)) (lf 2023655)) (node (node (lf 10403111059) (lf 1117015865977405536) (lf 10403111059) (lf 10403111059)) (node (lf 1135012671898730676) (lf 135800021942298) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332555735073) (lf 1062977066146529312) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 103914386186381) (lf 8264843990133075312664) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 135805525327940) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760168) (lf 129757942874216) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3359031)) (node (node (lf 15235080355) (lf 1080987066475216926) (lf 15235080355) (lf 15235080355)) (node (lf 14430150867) (lf 1071986462813962248) (lf 14430150867) (lf 14430150867)) (lf 140203907735727) (lf 3408249))) (node (node (node (lf 1188972293469052934) (lf 131954483036212) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1515687) (lf 139654084493438) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 792721505682456602) (lf 139103322218653) (lf 139103322218653)) (lf 17114833147)) (node (node (lf 954862087250788484) (lf 109961364504600) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953575611) (lf 16577036368) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 999907980739330118) (lf 6913040483) (lf 6913040483)) (lf 141304358904033)) (node (node (lf 52231030448159) (lf 9150548914451132366872) (lf 52231030448159) (lf 52231030448159)) (node (lf 127556839325892) (lf 1112516666208354398) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899593) (lf 1062971571138445382) (lf 136904835899593) (lf 136904835899593)) (lf 3260741)) (node (node (lf 11745419399) (lf 9150539916047970631720) (lf 11745419399) (lf 11745419399)) (node (lf 134705007206597) (lf 882793497290637344) (lf 134705007206597) (lf 134705007206597)) (lf 132507057856689) (lf 107212853870620))) (node (node (node (lf 7379454317793297612932) (lf 131954483134528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 1080990368768245846) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 891809493980594208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768189)) (node (node (lf 7895918115861830975622) (lf 1134993977180651550) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115691323553) (lf 140754065391744) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081112293) (lf 1153043562209738846) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944)) (node (node (lf 18144022470681) (lf 8264925057125391384604) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794255) (lf 999876092217769992) (lf 1794255) (lf 1794255)) (node (lf 909419) (lf 1062971572614840412) (lf 909419) (lf 909419)) (lf 3260753)) (node (node (lf 1044936280432255142) (lf 9372080988917983051816) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1108007568553853078) (lf 15839133836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023603) (lf 138551552508028))))) (node (node (node (node (node (lf 155653) (lf 963877532842246168) (lf 155653) (lf 155653)) (node (lf 483375) (lf 8486511175887282241582) (lf 483375) (lf 483375)) (node (lf 8120967255) (lf 12617613392) (lf 8120967255) (lf 8120967255)) (lf 1859763)) (node (node (lf 112159850864772) (lf 117661167542358) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416622745) (lf 9150621011627589025888) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 129754184548384) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719037)) (node (node (lf 88520954929289) (lf 1008908580776837178) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197728433) (lf 1112497970349654048) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008067021611234) (lf 140753327489152) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3547567)) (node (node (lf 53330676293657) (lf 1026930676673052700) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053962173398220994) (lf 8191047997842755108872) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846266603) (lf 1071986468585324638) (lf 16846266603) (lf 16846266603)) (lf 3195229))) (node (node (node (lf 1089541) (lf 878304192522305566) (lf 1089541) (lf 1089541)) (node (lf 132503030849681) (lf 1080987068756918336) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853203) (lf 990900779068653638) (lf 14832853203) (lf 14832853203)) (lf 16980549845)) (node (node (lf 11879456905) (lf 1035945575126450262) (lf 11879456905) (lf 11879456905)) (node (lf 9224227824150620029082) (lf 9298276032309361573990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 8781541979780278698016) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634747966)) (node (node (lf 51129505521691) (lf 1144031962760986710) (lf 51129505521691) (lf 51129505521691)) (node (lf 1859779) (lf 15839232051) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 122058407919696) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 123708011454621) (lf 9298185919634883772444) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695943) (lf 1071960074534895624) (lf 1695943) (lf 1695943)) (lf 1135039063399366860) (lf 3211631))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 1532083) (lf 1117015866312949856) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 1153042460282191964) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303956283625)) (node (node (lf 14295474323) (lf 1135032463510175844) (lf 14295474323) (lf 14295474323)) (node (lf 1564735) (lf 12617932940) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 120958896963676) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808609)) (node (node (lf 14832378013) (lf 9150395792063801491480) (lf 14832378013) (lf 14832378013)) (node (lf 127007083520135) (lf 999907980940656710) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608659657) (lf 129755526070340) (lf 128108608659657) (lf 128108608659657)) (lf 3522871)) (node (node (lf 827445) (lf 900822191330246696) (lf 827445) (lf 827445)) (node (lf 8043744303020015894674) (lf 882790198755754010) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017710) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 109964250529850) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466519) (lf 1080987070099095636) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 1153018271965904922) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 5838675991) (lf 837755302262030364) (lf 5838675991) (lf 5838675991)) (node (lf 12819325087) (lf 122055186899038) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 15839133776) (lf 15772475619) (lf 15772475619)) (lf 141304224751809)) (node (node (lf 122606352326811) (lf 7895918118056491204636) (lf 122606352326811) (lf 122606352326811)) (node (lf 127556839309448) (lf 135805525622888) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789159081) (lf 129757136781392) (lf 132506789159081) (lf 132506789159081)) (lf 3227975)) (node (node (lf 3825541129) (lf 1080987067146305576) (lf 3825541129) (lf 3825541129)) (node (lf 1761367) (lf 1044923083876270112) (lf 1761367) (lf 1761367)) (lf 1153054011731837104) (lf 107214867136570)))) (node (node (node (node (lf 1161964988953313284) (lf 1116999920173121560) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1360147564766552102) (lf 1144024268595511348) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6510256153) (lf 15839232140) (lf 6510256153) (lf 6510256153)) (lf 8121131109)) (node (node (lf 11745353873) (lf 126457260564582) (lf 11745353873) (lf 11745353873)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 103364831084576) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527069)) (node (node (lf 101715631349897) (lf 117661167124566) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197630113) (lf 135805525032992) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008067021611204) (lf 999906882033008708) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227913)) (node (node (lf 88521357631641) (lf 1144024266984898588) (lf 88521357631641) (lf 88521357631641)) (node (lf 15906611405) (lf 1062937482116726792) (lf 15906611405) (lf 15906611405)) (lf 132507057873125) (lf 3162463))) (node (node (node (lf 9463472261) (lf 1008913529518686238) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607889) (lf 1117024661869101120) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846151899) (lf 1071965572361470022) (lf 16846151899) (lf 16846151899)) (lf 16443416757)) (node (node (lf 97317584773261) (lf 1135024766928781398) (lf 97317584773261) (lf 97317584773261)) (node (lf 139101174472891) (lf 12013633655) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 1153009474127659040) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)) (node (node (lf 10805813403) (lf 1144037460319125600) (lf 10805813403) (lf 10805813403)) (node (lf 117111747322053) (lf 1112497972765573188) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 129757137567836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861)) (node (node (lf 123708011454609) (lf 1144046257217454108) (lf 123708011454609) (lf 123708011454609)) (node (lf 184724396580942) (lf 8781532959386884407304) (lf 184724396580942) (lf 184724396580942)) (lf 69826438291503) (lf 3309935))) (node (node (node (lf 1630343) (lf 131954482987054) (lf 1630343) (lf 1630343)) (node (lf 1387172460663054386) (lf 131956697792612) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 139103322218715) (lf 1153043559793819742) (lf 139103322218715) (lf 139103322218715)) (lf 1153058410315284664)) (node (node (lf 12147957893) (lf 1144040762276560998) (lf 12147957893) (lf 12147957893)) (node (lf 8523358271) (lf 107761535737924) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 130854501613678) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590849)) (node (node (lf 12684861581) (lf 1117002668952191000) (lf 12684861581) (lf 12684861581)) (node (lf 8486430125394151096454) (lf 135804584968272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 1071986466840494148) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 6912598055) (lf 1035937876733116456) (lf 6912598055) (lf 6912598055)) (node (lf 51132995625029) (lf 999883789067599898) (lf 51132995625029) (lf 51132995625029)) (lf 9372022478413690945710) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 1144021520219095098) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368215) (lf 1117024663211278420) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 8560172040397571784730) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 10268893319) (lf 1026906486611935260) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 15838838835) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1044956071641022556) (lf 1876069) (lf 1876069)) (lf 141303956250849)) (node (node (lf 10671579287) (lf 900812294920142876) (lf 10671579287) (lf 10671579287)) (node (lf 876635) (lf 720652915320291336) (lf 876635) (lf 876635)) (node (lf 8855486620552901755048) (lf 1071978764487606352) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162443)) (node (node (lf 128104984289447) (lf 1080990365681238056) (lf 128104984289447) (lf 128104984289447)) (node (lf 52232641372183) (lf 12617908364) (lf 52232641372183) (lf 52232641372183)) (lf 2023669) (lf 117660831580246)))) (node (node (node (node (lf 1597573) (lf 878307490923020316) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1080987068354265146) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 107761535418436) (lf 1794139) (lf 1794139)) (lf 8389566549)) (node (node (lf 113260302041222) (lf 138551888470140) (lf 113260302041222) (lf 113260302041222)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 1153024869438324768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 10404368998033204142098) (lf 16107765904) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9445602264933595480224) (lf 15839158448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118569510) (lf 1153029269363884100) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162395)) (node (node (lf 123705863954585) (lf 8265105201110486532124) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436465223) (lf 96766150705160) (lf 5436465223) (lf 5436465223)) (lf 132507057823949) (lf 3293535))) (node (node (node (lf 13221601413) (lf 878307491728326696) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880016) (lf 1026937276695609428) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9224371956933029675162) (lf 127552744915024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974935)) (node (node (lf 1237139) (lf 1035951072684589152) (lf 1237139) (lf 1237139)) (node (lf 139101174472861) (lf 135798813491208) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 9445723845626832846880) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302)) (node (node (lf 10537361549) (lf 136355549151352) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 1044942877702815812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 129757271785566) (lf 66527500754985) (lf 66527500754985)) (lf 3375413)) (node (node (lf 8265006124671624773776) (lf 1080959578684112926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 184724396580942) (lf 1062970467466051592) (lf 184724396580942) (lf 184724396580942)) (lf 13503584176538181550126) (lf 3539315))) (node (node (node (lf 1188963496369373188) (lf 109964250480692) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93696104730989123072213014) (lf 1117019164847833190) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 130857722544238) (lf 139103322218709) (lf 139103322218709)) (lf 8523849851)) (node (node (lf 810733705035399300) (lf 1135043458626453624) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4228243487) (lf 9395896371) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564941984) (lf 1071964475265761348) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002305)) (node (node (lf 8117414157133615939724) (lf 1080980469002698776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 135805658841168) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 1153030364848586822) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 15503532199) (lf 7896161319033439420456) (lf 15503532199) (lf 15503532199)) (node (lf 121510330785989) (lf 1153006176398475290) (lf 121510330785989) (lf 121510330785989)) (lf 132507192074417) (lf 3408255))) (node (node (node (lf 6198790635083801870468) (lf 1008913531800387648) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639449) (lf 8486511197877514797142) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 1071986464021921818) (lf 69825498701855) (lf 69825498701855)) (lf 14020102025499227619420)) (node (node (lf 10671546503) (lf 963857191340261406) (lf 10671546503) (lf 10671546503)) (node (lf 106115691421873) (lf 130853897338990) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132963) (lf 1044957171152650334) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171700960)) (node (node (lf 14966841503) (lf 1080956280014962716) (lf 14966841503) (lf 14966841503)) (node (lf 1794253) (lf 891789701160681480) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 130857722298448) (lf 1925227) (lf 1925227)) (lf 3178833)) (node (node (lf 128104984289417) (lf 1135039058768003112) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108007568553951430) (lf 120958091362396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007219) (lf 16107307075)))) (node (node (node (node (lf 1335443) (lf 1116999920441557020) (lf 1335443) (lf 1335443)) (node (lf 97318524493969) (lf 1144046259230720058) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255168603) (lf 129755526561860) (lf 8255168603) (lf 8255168603)) (lf 16712114405)) (node (node (lf 9731940489) (lf 131955624009812) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559963) (lf 9298276031209849946212) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1062957274936934432) (lf 1843297) (lf 1843297)) (lf 70927023824991)) (node (node (lf 981886983952629915) (lf 1135023663994601556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 581699) (lf 107764757454916) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 129755661172806) (lf 131407277777063) (lf 131407277777063)) (lf 3522845)) (node (node (lf 106113677893785) (lf 8486511165991677591580) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449731143) (lf 882808890184990728) (lf 7449731143) (lf 7449731143)) (lf 1135039063399416036) (lf 3408231))) (node (node (node (lf 2617319431) (lf 131954482937896) (lf 2617319431) (lf 2617319431)) (node (lf 434227) (lf 1008923977697722454) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 999920072951316572) (lf 53332555767837) (lf 53332555767837)) (lf 2023639)) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 9298023808194401697948) (lf 98417029251104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 1071986464424575008) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 121506572230797) (lf 8264898033328603856920) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 1071964475467087940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311464) (lf 1153049060573184104) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3408183)) (node (node (lf 124256760676515) (lf 1080990365010149406) (lf 124256760676515) (lf 124256760676515)) (node (lf 14698586323) (lf 1153051256106778632) (lf 14698586323) (lf 14698586323)) (lf 131407411994799) (lf 3424633))) (node (node (node (lf 1188972293469052932) (lf 1116999922052169780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1515671) (lf 1144050658216755320) (lf 1515671) (lf 1515671)) (node (lf 139103053717709) (lf 1062937483324686362) (lf 139103053717709) (lf 139103053717709)) (lf 16980599019)) (node (node (lf 954862087519223940) (lf 1008889889079164952) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953575599) (lf 120958292688988) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 129755661074502) (lf 7181492323) (lf 7181492323)) (lf 141304358904001)) (node (node (lf 52228882915351) (lf 1080987066072563736) (lf 52228882915351) (lf 52228882915351)) (node (lf 110514207752328) (lf 1071978769118249054) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899561) (lf 8781650087062056714310) (lf 136904835899561) (lf 136904835899561)) (lf 3293509)) (node (node (lf 15503581351) (lf 9298113868637915480104) (lf 15503581351) (lf 15503581351)) (node (lf 14832804037) (lf 891800696545394720) (lf 14832804037) (lf 14832804037)) (lf 141303419347121) (lf 107212988088350))) (node (node (node (lf 7379454317793767399558) (lf 1116999922857476160) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120705081) (lf 9150621006130030886998) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 96767761317920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180253)) (node (node (lf 1253401) (lf 1144001176435408926) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 891811142845382682) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 129757942775912) (lf 130307766132933) (lf 130307766132933)) (lf 9482770504547611443392)) (node (node (lf 35736342749213) (lf 1080959578549895196) (lf 35736342749213) (lf 35736342749213)) (node (lf 1925327) (lf 1044912088491556872) (lf 1925327) (lf 1925327)) (node (lf 876643) (lf 9445732885811436437596) (lf 876643) (lf 876643)) (lf 3293521)) (node (node (lf 1044931881915957384) (lf 9150422825756193669166) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9076798001593970114710) (lf 130853696012398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056419) (lf 139651064135806))))) (node (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 163834346553390) (lf 1080987067548958766) (lf 163834346553390) (lf 163834346553390)) (node (lf 6510272537) (lf 120958896668764) (lf 6510272537) (lf 6510272537)) (lf 1728691)) (node (node (lf 112160656195725) (lf 123158724870211) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622837) (lf 1117024664016584800) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 1153018272368558112) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 10805780617) (lf 1116994971833925690) (lf 10805780617) (lf 10805780617)) (node (lf 141300197728417) (lf 135800424103968) (lf 141300197728417) (lf 141300197728417)) (node (lf 1062977070778040516) (lf 1153052358302761070) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 131954818383900) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14832738501) (lf 792721504474497032) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 1071986469256413288) (lf 16040943843) (lf 16040943843)) (lf 3244381))) (node (node (node (lf 73733) (lf 878307491057238046) (lf 73733) (lf 73733)) (node (lf 106114751733905) (lf 9150593972437638709312) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846135515) (lf 999907978323411014) (lf 16846135515) (lf 16846135515)) (lf 16980549813)) (node (node (lf 11879587985) (lf 131955757334595) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078618) (lf 1135043461646352504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338129) (lf 990879885126402080) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634616894)) (node (node (lf 1279072873855819802) (lf 131956428898400) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1613893) (lf 15839232179) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 15839232080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244321)) (node (node (lf 106113677861009) (lf 1080990364875931676) (lf 106113677861009) (lf 106113677861009)) (node (lf 16040845519) (lf 1153024867827712008) (lf 16040845519) (lf 16040845519)) (lf 1957999) (lf 3244399))) (node (node (node (lf 13355786375) (lf 109964250431534) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 1135030264822464608) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 1044957168736731230) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956185273)) (node (node (lf 10537345157) (lf 131956831969382) (lf 10537345157) (lf 10537345157)) (node (lf 4362592315) (lf 16577429644) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 122058408591454) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)) (node (node (lf 103914654638221) (lf 963880281621315608) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023044231) (lf 1112511167039520838) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659625) (lf 8560280149878373056580) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)) (node (node (lf 1315106070263562244) (lf 963880282695057448) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1744981) (lf 891797398010511386) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 1008913531397734458) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564839) (lf 9150593983432754987092) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 103364428431386) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 5838725143) (lf 109961632940060) (lf 5838725143) (lf 5838725143)) (node (lf 17114325179) (lf 135804585345118) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 130853695766608) (lf 15504007331) (lf 15504007331)) (lf 141304224686305)) (node (node (lf 10805829783) (lf 8264852999531353325596) (lf 10805829783) (lf 10805829783)) (node (lf 745551) (lf 1071984262045827123) (lf 745551) (lf 745551)) (node (lf 136904835670185) (lf 1071977664975962192) (lf 136904835670185) (lf 136904835670185)) (lf 3260743)) (node (node (lf 7046897705) (lf 9150593959243499175976) (lf 7046897705) (lf 7046897705)) (node (lf 5839151175) (lf 129753110642720) (lf 5839151175) (lf 5839151175)) (lf 1153054011731804336) (lf 107215269789760)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 8265105214304626065460) (lf 11879702695) (lf 11879702695)) (node (lf 8120868889) (lf 130854501318766) (lf 8120868889) (lf 8120868889)) (lf 8121131093)) (node (node (lf 13892837521) (lf 16107765827) (lf 13892837521) (lf 13892837521)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 999902482107449376) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 828750302635278472) (lf 123158725263456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7121298999747529801888) (lf 1071955128343183392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1044942878306795588) (lf 1892455) (lf 1892455)) (lf 3260681)) (node (node (lf 123705863954589) (lf 8412670146501176623132) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832738445) (lf 8781370829800298774536) (lf 14832738445) (lf 14832738445)) (lf 139104396091627) (lf 3211615))) (node (node (node (lf 1122437) (lf 1116999920575774750) (lf 1122437) (lf 1122437)) (node (lf 864788446912512144) (lf 1135039060378615872) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967070875) (lf 1153030365654286406) (lf 14967070875) (lf 14967070875)) (lf 991351)) (node (node (lf 792721505079361672) (lf 1144031966183538774) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 139100906021021) (lf 98415687041032) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 8191345248612301635616) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824383)) (node (node (lf 88521223397517) (lf 1035953268285292644) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 107764152664132) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 1071977670210601052) (lf 1908841) (lf 1908841)) (lf 3195179)) (node (node (lf 7084274890716363292816) (lf 9298275991627431346204) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 184724396580942) (lf 8117459179931387346952) (lf 184724396580942) (lf 184724396580942)) (lf 13503584176538450182222) (lf 3482023))) (node (node (node (lf 13355901063) (lf 1116999921649516590) (lf 13355901063) (lf 13355901063)) (node (lf 12685090997) (lf 1117018065336205412) (lf 12685090997) (lf 12685090997)) (node (lf 139103053766869) (lf 129757942481000) (lf 139103053766869) (lf 139103053766869)) (lf 1121531563521933496)) (node (node (lf 14295441541) (lf 136355549569144) (lf 14295441541) (lf 14295441541)) (node (lf 4228341807) (lf 135802840514628) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668572) (lf 140750106263680) (lf 140752589668572) (lf 140752589668572)) (lf 70926889394241)) (node (node (lf 14832345229) (lf 1144024266716463128) (lf 14832345229) (lf 14832345229)) (node (lf 8486466154191170060422) (lf 135805256138832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 999907975236288582) (lf 136904835915977) (lf 136904835915977)) (lf 3408193)) (node (node (lf 11342766243) (lf 131954818482216) (lf 11342766243) (lf 11342766243)) (node (lf 6241820741) (lf 1044919785341386778) (lf 6241820741) (lf 6241820741)) (lf 132507192107241) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 109964250579008) (lf 110511187435657) (lf 110511187435657)) (node (lf 2023591) (lf 1135039061720793172) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 999883785980477466) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 14429659287) (lf 1116978479159509020) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 15839158412) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 129757137469532) (lf 6778806341) (lf 6778806341)) (lf 141303956250817)) (node (node (lf 12819095707) (lf 7822176177757792567324) (lf 12819095707) (lf 12819095707)) (node (lf 1486246157188972610) (lf 96766419599368) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150634525732254580904) (lf 1153043558988234832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195211)) (node (node (lf 128104447402121) (lf 9298194933431208296488) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609976631495) (lf 107763951829060) (lf 122609976631495) (lf 122609976631495)) (lf 2056437) (lf 123158389719136)))) (node (node (node (node (lf 1204359) (lf 109964250284060) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 1080990366889197626) (lf 16040583343) (lf 16040583343)) (node (lf 6376104027) (lf 990899679557025860) (lf 6376104027) (lf 6376104027)) (lf 8389566517)) (node (node (lf 113261375783046) (lf 139651400097918) (lf 113261375783046) (lf 113261375783046)) (node (lf 4228341787) (lf 9298194966416557129828) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161129118) (lf 7305793446681575456800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 10404369013426366930962) (lf 139651399680126) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9445602264933327044768) (lf 16577822896) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777123) (lf 108864268271686) (lf 131407277777123) (lf 131407277777123)) (lf 3195163)) (node (node (lf 106113677910161) (lf 1080981568782778396) (lf 106113677910161) (lf 106113677910161)) (node (lf 6376005711) (lf 990888684172312584) (lf 6376005711) (lf 6376005711)) (lf 139104396091597) (lf 3318163))) (node (node (node (lf 1613957) (lf 109964250382376) (lf 1613957) (lf 1613957)) (node (lf 8855301943827497287824) (lf 131955624050772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810525) (lf 15838838864) (lf 1810525) (lf 1810525)) (lf 2040055)) (node (node (lf 1269907) (lf 131956428505155) (lf 1269907) (lf 1269907)) (node (lf 139100905971869) (lf 129754385678344) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510321697) (lf 1062971568588308512) (lf 6510321697) (lf 6510321697)) (lf 9445881521099733975230)) (node (node (lf 12684861595) (lf 138554572406908) (lf 12684861595) (lf 12684861595)) (node (lf 8412670170696942895236) (lf 1112516664463523908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 1071978769722228830) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 8265006124671624741008) (lf 1144024267119116318) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 22549364817) (lf 1062971566977695752) (lf 22549364817) (lf 22549364817)) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 1188972292462395396) (lf 1008913530995081268) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515699) (lf 136355549610104) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 140753327194240) (lf 123709890928797) (lf 123709890928797)) (lf 8389615675)) (node (node (lf 954848893111255172) (lf 1144050657881211000) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8523341871) (lf 12013633616) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668512) (lf 1153029268558577732) (lf 140752589668512) (lf 140752589668512)) (lf 141304358969585)) (node (node (lf 1302559) (lf 9150539907251877609496) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 135805525524572) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1062970471626801222) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 11745419427) (lf 8265096200508301541416) (lf 11745419427) (lf 11745419427)) (node (lf 14832804051) (lf 96767761809440) (lf 14832804051) (lf 14832804051)) (lf 141303419363505) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 1026927930309902400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639541) (lf 1080987070233313366) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 103365905481760) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 14429708439) (lf 1008893187614048286) (lf 14429708439) (lf 14429708439)) (node (lf 106115691421857) (lf 135805659086958) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425541) (lf 129757271687262) (lf 128108474425541) (lf 128108474425541)) (lf 9482770506747171700928)) (node (node (lf 8191210140627843104918) (lf 9297915703657241051164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1925325) (lf 76974941405192) (lf 1925325) (lf 1925325)) (node (lf 7449960547) (lf 140753327095888) (lf 7449960547) (lf 7449960547)) (lf 3211601)) (node (node (lf 128105521160329) (lf 9298275998224501112872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951382) (lf 122057602990174) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056439) (lf 16107724944)))) (node (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 1008916280579457088) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087579) (lf 1071964472849842244) (lf 6376087579) (lf 6376087579)) (lf 16712114389)) (node (node (lf 10805715085) (lf 1117009268907638868) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393243) (lf 9372063007504822370404) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 8781532972581023940640) (lf 6510338141) (lf 6510338141)) (lf 70927023726687)) (node (node (lf 981886983818403986) (lf 1008923973939626070) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1614019) (lf 135802840907844) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 1071965575582695494) (lf 128108608413863) (lf 128108608413863)) (lf 3359007)) (node (node (lf 123705863938201) (lf 1080987066340999196) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449862223) (lf 103363220471816) (lf 7449862223) (lf 7449862223)) (lf 1080994218402152652) (lf 3457383))) (node (node (node (lf 4764803079) (lf 1116999921246863400) (lf 4764803079) (lf 4764803079)) (node (lf 483379) (lf 1117010368754810966) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 1044956069225103452) (lf 68725987057693) (lf 68725987057693)) (lf 2039929)) (node (node (lf 10537345171) (lf 1144037463741677664) (lf 10537345171) (lf 10537345171)) (node (lf 1135012671898730652) (lf 135800424595488) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8657838161) (lf 107764757430340) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 121508719730843) (lf 9150341748868272947224) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027664488512300269574) (lf 1112519962998456388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598295080) (lf 130857722937454) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3424567)) (node (node (lf 434217) (lf 1117024659587399710) (lf 434217) (lf 434217)) (node (lf 14698602707) (lf 720660612170121242) (lf 14698602707) (lf 14698602707)) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 1135014320561684532) (lf 84122371432583) (lf 84122371432583)) (node (lf 2023609) (lf 8265105231896812109908) (lf 2023609) (lf 2023609)) (node (lf 121510330736797) (lf 103365905432602) (lf 121510330736797) (lf 121510330736797)) (lf 16980599003)) (node (node (lf 954862087519273092) (lf 131951597060120) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953575583) (lf 135804451127388) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 1071965574777389126) (lf 15504023779) (lf 15504023779)) (lf 141304358772929)) (node (node (lf 86441664369572614550798358) (lf 9150593950447406153752) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1044945627757707400) (lf 1112519964743286878) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 9445732873716808532038) (lf 128108474212521) (lf 128108474212521)) (lf 3342661)) (node (node (lf 15503515783) (lf 8265105207707556298792) (lf 15503515783) (lf 15503515783)) (node (lf 16443482325) (lf 87970326118432) (lf 16443482325) (lf 16443482325)) (lf 141303419314353) (lf 107213659177000))) (node (node (node (lf 7379454317793767399556) (lf 1135014321366990912) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639529) (lf 9150612004428334268512) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 990888685782925344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067180221)) (node (node (lf 2214797321) (lf 1008898685172187176) (lf 2214797321) (lf 2214797321)) (node (lf 106115557171377) (lf 135800021450778) (lf 106115557171377) (lf 106115557171377)) (node (lf 134705812644037) (lf 1071984266475061352) (lf 134705812644037) (lf 134705812644037)) (lf 9482761497348356702400)) (node (node (lf 35736342749209) (lf 1080966175619760156) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794243) (lf 129751768432648) (lf 1794243) (lf 1794243)) (node (lf 1007723) (lf 1062977070173061212) (lf 1007723) (lf 1007723)) (lf 3342673)) (node (node (lf 1044936279962468488) (lf 131954818531374) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272597) (lf 140749300662400) (lf 6510272597) (lf 6510272597)) (lf 2056403) (lf 878307490654584856))))) (node (node (node (node (node (lf 548871) (lf 1035935126880305176) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1080990366083891246) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 122058408296542) (lf 8120885273) (lf 8120885273)) (lf 9224480056518695862450)) (node (node (lf 112160656171140) (lf 123158725681248) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953526441) (lf 1135039062526099552) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 882808891795603488) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501)) (node (node (lf 12416458905) (lf 1135009370343440442) (lf 12416458905) (lf 12416458905)) (node (lf 106115288670369) (lf 990890335050367008) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004484) (lf 891820490975920196) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3178761)) (node (node (lf 10625756967207516225560) (lf 1117002669220626460) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15906480325) (lf 7305631303900850290696) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 1153051262549229672) (lf 16846282987) (lf 16846282987)) (lf 3277149))) (node (node (node (lf 4630585349) (lf 109964250300446) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 9298167925027583557696) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 1044943974597197894) (lf 14832853147) (lf 14832853147)) (lf 16443547861)) (node (node (lf 88520417976457) (lf 131955758227542) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115557187765) (lf 1144050660901109880) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 999887084515360800) (lf 8657838175) (lf 8657838175)) (lf 141304358985951)) (node (node (lf 156136825397274) (lf 1117015862554853472) (lf 156136825397274) (lf 156136825397274)) (node (lf 1459212463387459588) (lf 15839232119) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076843046387410583718) (lf 140750105870416) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277089)) (node (node (lf 123705863905425) (lf 1117024659453181980) (lf 123705863905425) (lf 123705863905425)) (node (lf 1827023) (lf 8117450172732132589576) (lf 1827023) (lf 1827023)) (lf 69826438324327) (lf 3260783))) (node (node (node (lf 1237127) (lf 1008901980485607470) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 1144037464077221984) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 129757271392350) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410315284712)) (node (node (lf 12147990681) (lf 1117019164512288870) (lf 12147990681) (lf 12147990681)) (node (lf 4362592303) (lf 107761535320115) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 127555966730344) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 121506840682637) (lf 1008916277895102488) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489772093634) (lf 129755661099078) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 1062970471492583492) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 1368103) (lf 1008916278968844328) (lf 1368103) (lf 1368103)) (node (lf 6241820755) (lf 84671791235098) (lf 6241820755) (lf 6241820755)) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 110511187370117) (lf 1116999922454822970) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564823) (lf 9298185950421209350228) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 129754989805594) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 10268893331) (lf 954848892573876252) (lf 10268893331) (lf 10268893331)) (node (lf 12819226783) (lf 127555362455656) (lf 12819226783) (lf 12819226783)) (node (lf 15772442787) (lf 140749300564048) (lf 15772442787) (lf 15772442787)) (lf 141304224686273)) (node (node (lf 12819112095) (lf 1080950782456741916) (lf 12819112095) (lf 12819112095)) (node (lf 876623) (lf 130857722863726) (lf 876623) (lf 876623)) (node (lf 9150666052579048063176) (lf 1153042459476590672) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293511)) (node (node (lf 7046766601) (lf 9298167911833444024360) (lf 7046766601) (lf 7046766601)) (node (lf 6376054855) (lf 1071944681640542240) (lf 6376054855) (lf 6376054855)) (lf 1153054011597586608) (lf 13423370384)))) (node (node (node (node (lf 1204357) (lf 1144021517937393688) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 1080987067951611956) (lf 12819243183) (lf 12819243183)) (node (lf 8120967193) (lf 140750105968768) (lf 8120967193) (lf 8120967193)) (lf 8121131061)) (node (node (lf 13892968607) (lf 16107765955) (lf 13892968607) (lf 13892968607)) (node (lf 16711622825) (lf 9372081019704308629600) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 129754989854752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965)) (node (node (lf 1269787) (lf 125357748519012) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545776) (lf 12617932976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 129755526955076) (lf 61029942616135) (lf 61029942616135)) (lf 3326217)) (node (node (lf 88521357598865) (lf 1080980469271134236) (lf 88521357598865) (lf 88521357598865)) (node (lf 15906480269) (lf 103365905285128) (lf 15906480269) (lf 15906480269)) (lf 139104127639781) (lf 3244383))) (node (node (node (lf 13221568645) (lf 1144021518340046878) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564880040) (lf 1144046259633373248) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569883) (lf 120955675050064) (lf 14698569883) (lf 14698569883)) (lf 1040503)) (node (node (lf 1204243) (lf 1026943873429831776) (lf 1204243) (lf 1204243)) (node (lf 106115557138589) (lf 135799082385416) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329633) (lf 1062970469076664352) (lf 70925010329633) (lf 70925010329633)) (lf 140203773386943)) (node (node (lf 103914654638235) (lf 1117018061578109028) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172896167502018) (lf 135802840023108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 1153042463503417436) (lf 66527500755045) (lf 66527500755045)) (lf 3326251)) (node (node (lf 8264866511433774596240) (lf 900812295054360606) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 22549241934) (lf 1062958372837965832) (lf 22549241934) (lf 22549241934)) (lf 13503516619794991923246) (lf 3391859))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 16443220149) (lf 1135032463845720164) (lf 16443220149) (lf 16443220149)) (node (lf 121510733455517) (lf 1071984264059142248) (lf 121510733455517) (lf 121510733455517)) (lf 1153058410315186360)) (node (node (lf 14295670937) (lf 138554572824700) (lf 14295670937) (lf 14295670937)) (node (lf 4228341791) (lf 108863664783430) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095008) (lf 990899681972944964) (lf 123709958095008) (lf 123709958095008)) (lf 70926620958785)) (node (node (lf 14832607389) (lf 7896161310237346398232) (lf 14832607389) (lf 14832607389)) (node (lf 8486466157489704943750) (lf 15839158352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 129755660288070) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)) (node (node (lf 11745435815) (lf 1117002670025932840) (lf 11745435815) (lf 11745435815)) (node (lf 7852499029) (lf 129752707989530) (lf 7852499029) (lf 7852499029)) (lf 141303419363565) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 954870336271843392) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361316282518) (lf 1144046260975550548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 1071941381092147226) (lf 69825498701911) (lf 69825498701911)) (lf 14020102025499227619420)) (node (node (lf 10671546515) (lf 1134992877669023772) (lf 10671546515) (lf 10671546515)) (node (lf 1441222253865320504) (lf 15838838903) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258181) (lf 1071977669405294684) (lf 7047258181) (lf 7047258181)) (lf 141303956119745)) (node (node (lf 14966579355) (lf 7895963154052764991516) (lf 14966579355) (lf 14966579355)) (node (lf 1695949) (lf 103363489366024) (lf 1695949) (lf 1695949)) (node (lf 9150666052579047833768) (lf 129757942186064) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244363)) (node (node (lf 101716705222793) (lf 9371981909726180720680) (lf 101716705222793) (lf 101716705222793)) (node (lf 118211661586583) (lf 108863463456838) (lf 118211661586583) (lf 118211661586583)) (lf 2007267) (lf 125357412974692)))) (node (node (node (node (lf 1335431) (lf 1008892084880957468) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410598) (lf 1117024661466447930) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255152219) (lf 999906878811783236) (lf 8255152219) (lf 8255152219)) (lf 7852564565)) (node (node (lf 113261375897744) (lf 963886881576763476) (lf 113261375897744) (lf 113261375897744)) (node (lf 8254873627) (lf 9371981942711529554020) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918370892693662) (lf 8117450185926272122912) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 837756402579759250) (lf 1008922874427998292) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9445602263833815416992) (lf 140749502283904) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643271) (lf 999907981544636486) (lf 128108608643271) (lf 128108608643271)) (lf 3375389)) (node (node (lf 123705863954577) (lf 9371909845535072895004) (lf 123705863954577) (lf 123705863954577)) (node (lf 7449747535) (lf 129754184351752) (lf 7449747535) (lf 7449747535)) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 1105927) (lf 1008913530189774888) (lf 1105927) (lf 1105927)) (node (lf 1080969475564830864) (lf 1135023667752697940) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 68725718605853) (lf 130851279847504) (lf 68725718605853) (lf 68725718605853)) (lf 2089207)) (node (node (lf 1728659) (lf 131956429316192) (lf 1728659) (lf 1728659)) (node (lf 864795044787683484) (lf 98416626597914) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 70925010313297) (lf 9445732852826087604256) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 14832345243) (lf 139654084034686) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172895966150788) (lf 129755526881348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598311524) (lf 1153043563015045214) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424565)) (node (node (lf 8265006124671490523280) (lf 1080980469405351966) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5839167571) (lf 9445777875628221857800) (lf 5839167571) (lf 5839167571)) (lf 132507192058031) (lf 3375481))) (node (node (node (lf 9740061028098481635332) (lf 1026927929504596020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 138554572865660) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 1153052355886841966) (lf 139103322218701) (lf 139103322218701)) (lf 8523833403)) (node (node (lf 954862087519273106) (lf 1144052856904466556) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8523341855) (lf 9396215888) (lf 8523341855) (lf 8523341855)) (node (lf 140752589652128) (lf 990900781484572742) (lf 140752589652128) (lf 140752589652128)) (lf 141304358969537)) (node (node (lf 52229017165851) (lf 8265105198911463276568) (lf 52229017165851) (lf 52229017165851)) (node (lf 128106595131529) (lf 1071977669606621276) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 8781641079862801956934) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)) (node (node (lf 15503515811) (lf 1080980470076440616) (lf 15503515811) (lf 15503515811)) (node (lf 14295916741) (lf 103364831576096) (lf 14295916741) (lf 14295916741)) (lf 141303419347177) (lf 107212585435160))) (node (node (node (lf 7379454313395251101828) (lf 1035935129564659776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543145) (lf 9150593984532266614870) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 882802294725836832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768221)) (node (node (lf 14429642887) (lf 1116979578671136798) (lf 14429642887) (lf 14429642887)) (node (lf 141300197744829) (lf 140749501988992) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 1071978768916922462) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 900815593455075356) (lf 1318945) (lf 1318945)) (node (lf 1695939) (lf 990868892963012616) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 1153052355081388112) (lf 8255299691) (lf 8255299691)) (lf 3244369)) (node (node (lf 828759099802173576) (lf 9372062974519473537064) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108003719927611542) (lf 127555161129064) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023651) (lf 136352529252472)))) (node (node (node (node (lf 1597603) (lf 1144021518205829148) (lf 1597603) (lf 1597603)) (node (lf 106114751783057) (lf 131954818678848) (lf 106114751783057) (lf 106114751783057)) (node (lf 6107586587) (lf 1153029266142658628) (lf 6107586587) (lf 6107586587)) (lf 16712114357)) (node (node (lf 11879456909) (lf 1135023667417153620) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844221082) (lf 1117024664419237990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 8560181050895361425440) (lf 53332690051153) (lf 53332690051153)) (lf 70927023595583)) (node (node (lf 981886983952621714) (lf 1035945571703898198) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630403) (lf 12617932880) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 1153030368875511878) (lf 131407143526599) (lf 131407143526599)) (lf 3440927)) (node (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972615) (lf 999902480496836616) (lf 14966972615) (lf 14966972615)) (lf 1135039063399416012) (lf 3228009))) (node (node (node (lf 1122439) (lf 1135014319756378152) (lf 1122439) (lf 1122439)) (node (lf 417811) (lf 1035951073020133472) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 129757137174620) (lf 68725718556701) (lf 68725718556701)) (lf 8658034793)) (node (node (lf 12147957907) (lf 1035953271707844708) (lf 12147957907) (lf 12147957907)) (node (lf 1135011022429913244) (lf 12013928588) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6510223393) (lf 108864269058118) (lf 6510223393) (lf 6510223393)) (lf 70927023841377)) (node (node (lf 10805813389) (lf 6862999526919656341528) (lf 10805813389) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 135802974240838) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404901) (lf 140753327587456) (lf 132506789404901) (lf 132506789404901)) (lf 3473719)) (node (node (lf 827433) (lf 1135039058096914462) (lf 827433) (lf 827433)) (node (lf 14430134419) (lf 96767359156250) (lf 14430134419) (lf 14430134419)) (lf 140203773452463) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 1144021519816441908) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564851) (lf 9150548947436481200212) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 96767358664730) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971)) (node (node (lf 1237015) (lf 711654512695427100) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 122055186694195) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 1153030368070205510) (lf 15772459235) (lf 15772459235)) (lf 141304224751857)) (node (node (lf 10551960982613844549654) (lf 1117024659184746520) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1044945627757707400) (lf 1153057309192093790) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 1062977068696666182) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 9150548923247225389096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443416773) (lf 990879888347725856) (lf 16443416773) (lf 16443416773)) (lf 1153054011731837160) (lf 107214061830190))) (node (node (node (lf 85771571798148) (lf 1144021520621748288) (lf 85771571798148) (lf 85771571798148)) (node (lf 8120639513) (lf 9298185957018279116896) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 999895885037682720) (lf 123710025195735) (lf 123710025195735)) (lf 139105067049149)) (node (node (lf 10805780631) (lf 1026913083681701928) (lf 10805780631) (lf 10805780631)) (node (lf 106115557171361) (lf 1112511164086730778) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079493) (lf 1153049059767877736) (lf 134706081079493) (lf 134706081079493)) (lf 3195139)) (node (node (lf 35736342732825) (lf 954873082634993692) (lf 35736342732825) (lf 35736342732825)) (node (lf 1925315) (lf 1071933686255829000) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 9445777921807710224476) (lf 16040960235) (lf 16040960235)) (lf 3211609)) (node (node (lf 8560118009301034123400) (lf 1144024268192858158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120885333) (lf 107764757135428) (lf 8120885333) (lf 8120885333)) (lf 2056371) (lf 109964250251288))))))
set_option maxRecDepth 524288 in
private def p25266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc0f48e1505f206b23d5c36f06f2118a3cac20d04dd13f63ca87aa89eb13d427e86069d570c741b083329d531a742d84e17863a385a710c3a70842131c7104ea7875208442e242f99c2a029417c821904de011c04840438082010a70bc3611c2d3a96286856a9d47029c7514043808609ba751c38d028e3a8601580809d3f1004029470f863a385a03ec74b0e1d01ee03d800d00f9062607e84b50311368e01e8e868e77094c2f48da30e753a76024821301293a6e14480d29d3305ac1374e638846181a3a1ce6307320e6c6b541f583ea09ba393c2530ea21d0a38ac7c30e291c3638687269d2f15c42b784dd0a553a3e216816f1d1d3a565eb8bc102463012749c32107050a8e12182a29d2321cc43f86c310f51e1e3c387a90eb13a3e08c8e8d802a024a745c1611c8d27e633186b493eb27d44f386c313f13a2601f802d00e53a1e07e80529d0b12ec2224e83871a3a06018814d010d1ebe3d785e89cff00c409980b501b539f600a811e8e431e5c3904e7b863a0d5c70b470d8f521c3273cc4b5088539de0ab84a901fa0612738c4431c871e0c3ba405b82de390a02cc3851ce1000602d800100b139d6133830c9ce30c7473884608b0b0f641e985849ce70c7401a83369ce30f641e98e669cdf073c10b43f79c76124404983b907ed0a8612182a09cdb00fc04d80949c1b10847064e6b8136371a734c03f0056026c03b47298e961ca2733c585070537ee31d8dfa9ccb0a7c33545858b0e16143034e639ab635441ce8d4c9ab70e5c1ca8d5a9cc303ec06a4e5f898e37561c28dd48cbf197c1504e5d8646181a72cc12d1cb2020272dc289061939661b981189caf041403a4e558f521c9a3c1c7c30f050fde02383f69ca718ec1fb4e51813a38f400680929c9f12fc1da4e4d88421252725c4c30769392601f809b0125391e05a8dd89c8b00fc05080929c8702d4720c42d023138fe3c387a90ef20ed271ec38d013a051c0404e3b8c7618dc24c4e398c7618dc247460384c2180c2924e3786ea0dbc28c85d30b8938d601384ef03ce1e863d083289c6712fc5ec4e31896212fc64b4e2f805e01e2341c6790d06181a716c04506a60d2a715c3711c53091c12280209c4f12c425f8cac9c4b12c461d4e238a320d441a54e2182d212423c4c77d0f12387e1d683650885387670e8e1f094a12c46bd4e1f9c3a359c24e8d6c9c3b129c25e84b31ac1386e1c780869c3307d408480789c2f00d41c283db066138560b2816704dd384e0e485109c2312e41da44978712021a146c28d0219124e24b83790925383e07883f48e7318dc17287388d6b18dc35a4e0d898e119a705c7550ee91d1614280d28c9718d43254299847a1954167811105321c5e3a287d10e2e04926e0c6351b811c2e3da870a8c9f18d4145855f0c9d382631a864e9b5718d46d54e07852236aa6ffc5611bfd381616f86db0629380e11e81110531380611e82988f9f1f443e74dff8c6a0a3c3244dfd84ce0c523aac7c30ea937062b28dc09bf70ee41fb47cd8f161f043b9474f8e9e1d443e647378f7a1cda6fcc7d10e8937de2a581d383a6149a3d6c7ad0495378631a828f1bc137d631a855b0c9137ce31a8de09be318d414786190ac219226f7c5fd0d2d37b614382df044e0c3a125c23b049537ae31b86590d6137a6121866505491eee3de87ba8f5b1cd43dc47038e061d3a3cec7ad0f39379e31a861b1bc609643244de58c6a187c14286489bc7137429347358f921cd239cc6650d691c16382873904a51e663e887989bc318643244ddf8bfe09ba6ccc2431b31377612186370cca181a128c24104a136663328d989bb719643594dd9884e04624e9c63b01da0ee41fa49558c6a186c4aa429f84860a7a285c63513a5141631c81d709ca149218bc5050bde142a189c31704ae0c4a6ebca2b154a1b045534dd582860f6c2314dd3816a04626e8c0330101373e36e82df0d69373609f83089b970324184c03101010bee18482fb04dd1e863ad85390e031c043d047578f6a1d5a0ffc28703fe3726132830e9b8f0e34018814d01013656145864e9277279431a893a8eff1d543e1877e927724ec4ec89e48e6300cc6ca420b8416094c39887bd0e790d2e18f834a9b8b18d46e04dc380660e240414dc1851e193a294c52904ce1ada4efc5ed0bfa0f824acc0ed021914a631b83f50bfa1ac2100c1d30a5107ee0fd825904012556147864c92a325444aa895907fa25724ecc2910c9d274e148864c92af255c4ef89e507fa27624abc95713ba0ffc4ea4957880610244e94951929e255c1ff8950929f100c204894e9b7f076c26e85249b7b186c3234dbb81ea123417583f50bfa1ad26dcc093012a01dc03a80f505ce0a346cd4db78f521e1a6dac6210c0d36ce01281e700a936c62bf83828e571e54395472d8f861cb26d7c42d070536b601e80549b5718643254da9802e00446d3c1f300ed369614483149b471f243d7475f8f821d7a6d0c2530e661f4439c4103820609ba389c7c10e25367e21c86130ce5031605e80c5004136761d285c89b3718e40e9826e9b330b9415242a385ca19941514d97875202626cac3890665364e14481a5021936460ed852a9b1f2a7c29889f09b1b074c2924d8b81da0fd26c4c1f103d609ba53dc6310c6629ea4fdc2c5058e27ea288c4d90a21250e13882791285) (q (ReplayFast.packedGroup 6 0x3c5a7d0c07d00a93e7e3ca8f9d82e2024a7cccc031f323e6e04f8cc09f33370c6014f9783ce00027cac42b08523df27c9c1d503753b061e6810b00063b027c8c7630e813986013832700a60f1473047859cf21e043c287130eae044c00183269f1f1e0c73c4f8d89ba075c0dd4f3586ae3cd27c5c3a702e63922085c10b064d1f061d1804506961f041a4410b8f0e042a7c4c2750c813e1e13582169f0b119c23186230cb6181a7c1c00500a53e0633282e50d653b1e01f835307463b1a054c0a901051c3638681849eff10c42178f7d89ee13fc3034e13813e384a73cc3cd1cf13dee0eb84e503753de61a9870e9ee700fc05187950f923dca7bbc16b02da1f247bac26f1ee704247444f7181ea0fe23bfc3e708230c9c3bf841083eb07b40fa4ec188323d4425187131d813dbe31085029edb10747b5c39d0e793da623c878d0f1e1c543b181131ecf001419e479581261e5404a4f6585c20a827b1c8350a6a22427b0c213042a09ba7afc3d51e493d7620081849eb705c40b9826e8f2b0b9c3ca4f59877e394a085c4a302153d5e09b80b502393b0e6d1803d07320f9c7614f558706047433382a09ea702dc1f683c29ea3055c20e81129e9f011c024826e9d3b0e6c74e4e9982da3a627a0c0b51e82374a7a6cf2507053d2e6ad84989e9304240214f478d56135a757c31f1d5d3d16027826e9e870e2c34583dd08d136be2bf8dae9e8311a408e82e30cbd3cfe06e86069e7b079c6d64f3b86a600d41ed80d501b603a479cc2830219253e1d0894e852f300c79b8d24852b0a5414b873a9e6f0e3c7654eaf8afe3aba042c38f01560212786c61f1e193cd61c384fb1bed3cce1f38f269e630a1c0fc4f2f81a618ac06a4f2d82d20e9c7224f2b81420ea43018e151c893ca626584669c470ea47114f278736143c19d4f258b063c8e2c086069e430f9c19e4f1f9cc6181c2c183829e3b13ec7454f1b8e7e1e3278cc31d070e0e0a78bc5790e7d3c562928f138c020fd2771c39b1dc53c466e785c49e1f078402a4f0d850a192a06ec0b70785035e06e800f01ad3c2e0b080989e130e1c27b84ff065a398c234858f07053c1e0528e0f0422180c0b381651c2a362418382349e0b0e2c2cc8e938d1619ec7318e930c0d3af60b08ebc9e070b8432f4f018af21cf2485c3e71215062e050803f0316059c0b287c900e53bfe1c586850b313bf60558dc29df71bf437d86590d713be617286650d713bde26e85249deb0dbc1bd859c9de71e743884ef19c2a024c04b8047041e09ba777c093008e09ba776c3b907e93bae2bf85d10b393ba62bf85cd0b393b9e20c81148217105422141038216040a771c4ef1dc53b9627783289dc70ca428787530ebe0cfa770c4791dbf1e443b24edd870e13fc2d08623066d14de29d81bf0a6d3b6e31186969db31d7c3834ed7870e176427d859c892f00cc24b4ed58062036a769c09d1b8d3b461c48dcc9d9f029c6e64ecd87123b2e04e8dcc9b5f0e946d74ec98c4e140a763c33100ea274c1a44ec585060942761c7070ebe0cf2760c781088537461c48dd09d7f04fc03f4ebd8256374a75dc5fd1ca53ae61e683269d6f0f5c3034eb58c36150426e85029d671aac37c40098e26106408980090e793a76287833e9d1f16bc27e87669d170e1401a83db066d388e0528211012938661a8870e9c27084404b40ff81fe041c1374e0f814a08441d480969c0f0e8c02580989b73146c0ef4d5b8cca0b94150494f8a320d2a3e8c04b0e951f260f481ef04dd1f1e1d1804b01251f0e1c28df687ef0e9c1fb47a186321e823e0c03f1b711ef61c983ae8f6b00b470c47b38c62384a294c6370a511ec6207894e8a2318c428845138c62144a193c319064d0ca618c83288c8318b432046a58c5e1a92351c62f0d450cee18d833a867f0c6c19f47af8a5e295219ec31b06791e7e0958e8a8cbf090c32f47438ea21d0a3cbc3a71d1d1d461c98d5a8e970e84711471b8ea21c6a37fc7bd0dfd1cbe3a5872e8e7f1f0c39f400b8f86002a058c79701611c663cb87188f171f243d747718f921f1a38ec7d10e391dbe3da879e8ec71ed43b1473d8f821cf23b6c7c10f1517a63d985e88ed71ec42f4436d8ee20db23a0c76f06d91cfe3b6836c8e7b1dac1b642538e82094a388c73f04a51bfe39e825281631c44058400b8dfe002a6fbc02f066537d631a8e068c9f1bb432741d38c72074a6f8c6391bed37b61df8e0e9bb718dc6ed4de7851e37d26f1c5411bcd373e31c8de29b7f1b6c6f64dbd8c6e373a6ddc6371b75276631a89d89b2b18d46de4d918c6a36526c6c6391b7d080631c8200869f0c7c1a74347863e0d1a358c6370d61250e13d8942854b090c15246b98c6e1ae2359c6370d650f0e19083c28c9b18d432646498c6a1922323c6350c8d0cc618e83308d6f18dc35b45278c72149a6c5c6391b2114ae31c852a8a4718e42914a7b8c723632292c6390a490d3618f834c86930c7c1a444e9864613a2197c31d065d0cde18e8336866b0c7419a4333863a0cca0ddc2450375255631d8d8a87e718ec1f943fb8c760fea1fac63b07e90fe631d83f88c070ea474e45f98bf2180a3d4c6df1be1156e2ad89548f4f18b453d4731863a1cc22d8c5b108f61e9c3c8c7a90f213ac63aa87089d5f0e841c14e63884a398a756c63f12650be605281051d12) (ReplayFast.packedGroup 6 0x822d9c04b0ef616cc27e836b0b5942160228076a107084404f8a52a0ff41fc68750819c86111283fd07b183541f62aa8316a0f7052c018809f00fd41e61bf8020a0ef08445294fe584223f9283ac317121d41ce006807ea0e3005c282834a9e7b009479e506f8736414a747c39b1d1e414a76cc69d1519015e76c80569d873b0c02a506d826a016a835c141060a0b02834c0b302020362820c579208116c6049809502aa081c2d85067874e024a2d9c3a30ef61dcc27e876d08f611dc0aa83e301320d3c103850d0b65419604c81970129403624f900ca0c70c1418085e497830dcc5e05061805e0cd282fc23d059e1c9a68ac0270eea1dcc3bb87550ebe1c2c68a8328a0bb0e5c1d84ee1807a0f9c770833ca0b710640918112a0b3009c193505786ae37da82ac38b070216342345053807a0cfa828c4f709fe398c230504f81ea0fd205dc0bb078540ce07e9032a09b0274825c1690f8d412617e822ea08f1a1c2cd4ec1884213147604f458f8e12144864947890a251a026c04d1e8941161c48330a08705bc08f50418d3a16b21d9c4bd076540fe0198336a07b136439d503b80960e8c1a4503985120c4281bc0ed1ca540d61338257021940ce000870b0eee0ed2643cc8700a540c61c28336a05f0e4c816c4bf075940ae25683aca0530e14813c02f066d40960a780d6a047121c17586b6a0430e340a880869807394c60183f4819b18b413f80e10dfd030606680c10041407e038856306c140261fa834e81d740245f740e786fa03ac0738020a03b050c1ed803501b5406e70583aca033009c0294ed58482091c76a5017829240563448464a027173c7e7501189e6398a71ac51f069d28f618c8e3481df03bc010494b8ee21f4a4a2c945147a251c201894a947b101c2028a42928b28ec4a2840f1479403e252900d872a0eca7c4c60f1f11269629989a4942b14cc50a4a659bf21f1252fc6390c6e17024a8c9510f62297652e84050802299252eca5f081629da3d8c40d0f62101c52e500b939a292c29a8a54a0130f9c5fa447d82aa0f8c23e4f839f060ec2803c77907613e3e7c78774a00b0e5480287751ffd401620a83950e7d400e20c846b824639e2232c46506e611aa800c2e7042d3ffe25883ac9ffb03cc0748074815300ac0544ffb860208ca7fcc02f06a61f027fbc3a91c893fd61d38e489fe7041c18381b69fe30f343c3c3270f0e110a7f7c38f06113fb601e833c9fd712c47f4c3cd075a3f9e70583269fcb0ea404a4fe39c860ec2054c38f0151168e35b86b104ae17b4325459b8b360dd42d14fe183b614926dec4831b7a17f44aa465d804238a40ea826e8cb7196c32e83829fbf0a4408642d585aa1a8a7eec52f0a213f6e10a8167012d253e1aa8045129d3f6618e838507053f5e32b8e009fab184c21f86729fa7068c157831094a7012c1d18094949b1b0416582f0949317b42f8848307ea099c35a49cf8b6a1ada4e5c2c905e1272652489cf139614bc4e44a49949a14d42998a48949b294c2988a4c9fa30e541d587cd08ed3f3e2bf859e9f9b196435a4fcb88420e941c14fc98ba20ea42e24d9d872e0eba355c6ab1b393f1e7e28e9c8a7314e438087669f8b36b43de4b9b97360c941ad4fc385d61ae27e0c4b707553efe2b9866d0b3d3ef61e18f24836b02940b481b49e0f174c7834fb9884212425e0c3810b392e6e5e08b9b171e37545b74bc197820d6a75bc3df1d6d2f067dc8bc11f7a375465f4fbd9f6e05c27ddc4bf190e3a1a7dcc171178230047dbc393097e0eb43bb80251f6b1c2c6d14f69872612fc6d18c879d860eb20a3c14701092f065e08fb5190e3da465e4fb59d9631d46eac09f1b85322604f8dc697832dbc600803d02e232241b08bff17ae37545e083ac86db0db46db8440978300d43b9875f067a0f9c6038bc11f6e0f1460584fb066d2f062098fb51782058e09581631ba53ede3ba87830ee60c6c39e8fa30ae6303460585cd09f61664745866d088230127dac4130832397c6024dd5893612c42528c05180e10846ea4fb39e463ec631a85689e47168c2ce865b1e453ebe27d8ee89f5b0e9c0b480929f5705a40d94fa98d0a132c23383810b313e9e30085889f37160c2c083d907a6181a7ccc30b046d3e0e39e87729ed302ac6e64f1189720eb2763c0251e7a1ef4761c07d0ef9345668a833e9d831a142304eb98cbe047a6d6c7630eed34962bf85d104220ea43018f110b39111e721844689230e9c2484d2388321cfa644c393072a0e5c6448d1d197e345c690c1691c1d34562988dac9a130c7c27084dd00420d341a5839f1bd9322e28e826e98070e7c1a54171980605c41c78d2498cb009c75c4b9d8afe171a0b8cc0302e204847cd8308964318a41284723813e37420b8c1711806349414bc0311c3505c66018297191605340998d2118ca05c469187231d823422392cf1b08f11c8e5908171180600c41c48723173a026c7634723980604cc6328297191605c46918157029a3484251841901fa061439187250e2a1c2c08980031f053306014810b879a042a590c1711a4634541cc8c030266319414b8c8b02ae053469084a308320f9c7b44b1f804a3b0a0b8cb21163e3e646018f8b074e39240b88f7319813e66601814d1a4204cc6328419052e322c5ce8f991a123e9601383cd1cf21e1c1934fa38736))) (q (ReplayFast.packedGroup 6 0x3d5a8a9c20f012e08ce16e8232a20300fc8805151a1aa054a7cec0471f3939f673e8d96a29f18dc31d81690931453618082c0a2970dcc1c0859e9de33bc4135914980921e52778c0a51de1451e052804b0f8e05943ca51458c7218ec025834ea0ab0e2c2cd90550b41450e1cb83b2a2830294107816701212e0e20c8415170544fe18381f1046d44f60828e8881e7029410891151fb615fc1d485d10b8e03cc11985ff06161ad265bc6910b3503be24f84b7196d01a603480a314a6083c10687c707460c7c01f802d220e3a2471481091ee6444431c834e80d3028c529820f0f8e0e8c2e4803f03e607bc077806906960d242fc80f51b3503be0f781f30146294c107820d0f8e0e8c18f85c9007e38a43e09111069e18e428280eea27700fc016913986b201da78fc38b1e3d44de1c5859907021182879c36f21e534561c9803d1a29438e871902aa26b0e54899c41d0e793dae20a85791ed544c601e8e9ca25f106420a8c6c9f3f0e9c01f80a31f3d369e01f80a3005a369a15fc24104860afa896c247048604726bdc4ad098635ea895c09302d61e52894c03f224f028463451258eee40aa891c16f1bed4486193911f9c160ed288ec3951fd5446e1b9911987021682848cdf7026e4242397c72f0ef9445e1b1834aa22b0e9c0b480969d1f143c7474fc986de0dec2d04eef9c2a3bba079c211075215fc7e48fe50b8e08c4119809701e60bac1438d9aa2271a7454451118c7603d4137510f8d0e3f327d8c6391f6144360a080ff0359442e28c8fc89c1b0e2c34881491c193aa61ce8ea881df00fc3e4806901dd44263108506a20f04047445105899a06ca881ce0b20193fd62778ff4a203028c04a4d098bee342279dcf3b0e1d0fde3e383f6a19737ac8654ee187323b82820c39d208143fe1c98f109f530e2c7d44fc1872e3f02771c0291dc543f60138e868f6303ec3d84fd385023f4a7e4c2111f9143ee0148ee4847f009477240b1847e02c287cc38f010541a601690689cb3027472c50b3859642ca855c2d1215538d61d08e34a02f132c80b4fd785a23f5a7edc3a91fb5384e1d48e128f6714c43d950f7874e05cc1748098a1830ac486046e18dc237d2822c033208940fe1c4903ea1eb03b46fd4ded8c7637b26f3c61b1bcd43ce1bd859ea1e3126c23350efa1c60eba851c38b2145438e7058328a03712ac1d850038d22347a7fac3291c163672751c41508f13a861a4802d063e02d42138dd9023a008407a82e320e2075c3da826e9d3f13742a28a7a9caf108426384629c8f12e42214df7826e391a69fc3531bed34de2128f7c9a5f00f480c4d278726414a68fc427027a11a2689c39720363b92666c14b1d41324e25483e7073211e2634c02d1cad303e148864a974b143c3d048db805e0d5c6d3446b88d6303a3c4c4eb1dd511ae6938ccd1d4634fc6348789174a236c1b28395072634dc68f8f2d06a6324c68984bf076a1dd43c18dc708d634ba46dcccd11b6371c69748dba1c61dd474f81770efa1ca43c18ccd1d4634fc6348789174a00ac21a8123083212e422183c52006344c1c4835706a60cdc26b8d95124e0ffc206891d030a236c07681551fea0fe2801cd3f200631a2871c789174a00ac1d6902d21c612c46974ea38f122e9404d8789174a43bc7518d2f02e212c44868f2d099943be6498171097e24346e384d69a7f04cc3c48ba501363a841c78d3ea1db04641bc80928f13303c3c48e9f99263cdc69f433d9d3e0cf2875c0bf0041436e2258382a0570e5481547898f12303a72ec3831c3f0c8472e47899a4e1e247418d2e8f1312e470f8121024631a43c4839521b51e263c48d1321d3009c7f54e1f8f12344c1e68e1e9cc300dc73050e7813e3f9270fd0590eb21d5c6db87771c3d333604f8ccca1cb04cc02d50e39c7a324a733c61d0c8d0f4e18e83d30892399a3c4c7891a7d43862e285c305d6161c86fc4870d693aae01a8eaa82c710b40b150dd870e39ca740c70b0eee3ffa69dc03d1e41250622183951fc51e2660789410f12324a4a0c3871d951e263c48387181e40fc27d8d3b03ce3a046978171096240ca3c4cc0f1d0234bc0b884b1078a437c3c4807d21ba0324068813f1926135c07e8001037a250286fc12121bb303c1c38033010d436e02d8d36a1b302948254e81870e3a0460750d7805e0d4c19850d5816a047a7d0cfa10eb9434e1dc83f2a1a310547b545c9807e028c7f245c38b920dec2e150cf816a045a790c3991e41433628383870a05432e35b873905be0af2339c6550ce543263058535218f09f432050c58c2a092a3a7c74f0ce1430e2b08dc4a1830a043128250a17f1b8c1458daaa17b116426b50bb8c32191a85cc737049542de32a8e00a16b0ba435b50b38d8242c632986a4a15f0b8415250ad898e06c2855c6570d490a1630f8284a1530b741884285850a1932853c2850c3e0942852c5db0d0e167a851c6910b3d42863ab8740a13f0c7c1909036a13b1fb401046d18da236aa72cc161025a3964040801506de024a84dc2e700ea01dc7fe8109039e09ba84cc61d0a15425e03a856300e51a3e3478606a12b012c010509382660c22848c16d016a3d52847c70b1c9f1ddc727508d804a368a761c03d1d85422e1d1804b0f8e0d240aa908987c611e2761cec30f7924062978900a0ff41fc66850878376) (q (ReplayFast.packedGroup 6 0x40411b8ac515860bea119c325232244ec0f481ef03c200fc1bb802d1c5202a41d383a30722028c2e482330bb6087404880291dea30dc6198c2109de2e9277ac15524421dd43b987550eda43ec5f18ae9189e311462884ad1d321a748ce921e846744ec0f481ef007e0ddc0168e2901463bd410782330121464605181f30bb246441184ae7807e028c5738ae90f2948be880820f0b922bd45798f72a45b44041078ad915aa3dca915ce29016a3a6401085f70375464601f802d06ee38a41d38379072201a4054832501461724106820f011e48ac7448f750bee46440dd80b5018a0462915c02d06ee38a40f781f3043a3bd28c8c31915a22af456c8af515ca464455c47258af20f9c392522997c210545ef5191895a15e41f39190a44f12e424f8be0a44b12e46895125a1f61d5c8925223872e0e5462452218756488481584c3189548865f4901b17c1487e0148bcd177a2f445e58bc7095a344a11ac03f0146083c04882dd046948762cf859b0b02141a804d213227937be2f88dee8bf318142fc9008a4370c2c26581b69eeb441c7ba5219877a0fd28d6c5830d653bd61bb8ef521e6188428385f709c246b4137521786f2023c08f521589fa16b2909c1f306b147be07481749bbf13bc65d8ba51941361608f8119025e0a82080c5db23dd01d608080749af71a448e5468f890a0fd233fc67f0d1d15b631a86390bd617dc2b64d61897235ea25dc4bb1ac117d62fa8dde9afb36146c08f6b1af948461ea80b701a9273652a8a510a662732907c2a9023d4156194832709d60f1482a520d8cba0764137520b8d0a132c89b51d5a3aa0ca2904d0a701b1481e2ec859b0b3a3bac11b82310b0242fc6c585689e7f0e2c7a184690cf63cfa902c59b0d1a3c8a32fc141060206da171c38b1eae37dc1718cb70542197c2c18598a4071a1426586f8a4030e042344ea589d63a928ffc4eb21c547f61aa8348a23f447c19451fb8bb23bd28fcc5d9196d3d26348905480f700b403b8f4900f547de16f85c6a32f053c8cb51f59f3e0e9c12d82571ee547ce09a8dd2a3e318e431a856ea3df0c0c11b513b814601a489d51ed874e05bc04951eb9b1208c28f4cdab0c96187423451e785f608d28f2c12100b534061208d00a3c70c0c78651e1860608ba8efc4330705345668a87bca3bb34bc6ce456d8a1215b21f8c5fd0d25013602683f1069d476e31b85c2a3b31054220401b8036004406d51d787260eaa8eac7570eee450a8e9c6350c6e1bea7f3cfe7075d42161aa9084a3a315c42b784dd0a11473e0ec865ca39b012c1a451cb884e04f42334f41826e109c7a0433d807a0cf28acc13722b1382e87d8e0b20b9398600a8e60a39303e4834c3f30be20ee48bd9069028209428e3c4a922dd465e1b78379074e1eac8cb84689ebb0ff47ae51c5826e11928cbc68909a940560a79014a2db02cc8cb516985b20aac32f50ed828611927edc39922653c0674c8e06883715dc20d873c9cb318842844d01850209ba2a5c54b0bc1318652981db20012c5612680d6801f003c72c42ff85fe338a3acc3a702d2026217fd16d17f245a40188b13162a027419283191cb238f46308ced0962106463283cd0ea61d646db8443088204843368dcd19920dbc17f8d01072e3c0217fcfdb0c063bbc07f824d05fe035c15d89df054904b61cb8fea801f0034007809d02c204b487651c3812600540698281035945a68b6916917f1470672984989e2f3c5c3ba51bf8af23e0a8b4c09d22d22e5a8ded00f1b5a3c828ddc4191f0546e601f8359224d07d61d1834b0f8e14740b3816503ea040c03d51b78e7e1e8a8dacfeb17e546ce17f81b0a3631ddc80751afa01e311a8b6d16d19c542e685c8746a35b02cc01051ab877225540694f518e2a3d428d4c543069d469e09184191f4946967b58752a3370b7c35b516da2da466c5fc51a38a1a28f28d0c0fd0821466e5cb8027233634041cb8feb1d0633b28cfc157233b107423d519b972e009c6418325075203f425f8f6919b6012c8cc83e308223a0c1e68ceca3330d241a7851906c544861e684b1224134be3ba875520b21ddc38587730ebe0e4c7f684011a5d465e05a817492b337b406d80d5050625628c5c0fd231546561f18410a32712c41da4b89893e2e223d9c519069d0e361c6814d08d11e6e24284d48f171e2c3cd87b29f6b3ed46ce4f69804e3da27dacfb50eed464620e8f1b22ad463e001871320b5463620388a69f0f099c7c3518b879a10428c4c4ad20560f9c8c3c7730eda455a66cc393072a33628c2c247048203628c1c4b919d146060148feaa2ff34f48bec14b00fd45ee016810101660352812c109049a40928bcc7bd22ef382c87d5175a0561dcc3b68c92a2e740ac5fa5171826a04728b7c3e722ad03e608080b301f145b65fc916b813645a6015807f029633228b3ce991bed393e01484ef1c9e0ca23c2c3cd0832048c3c2516581ea05d28b1c4ad1c4d322e1aa87b519160d2a727c7571c9d0b861708216a2c305cc10a8e06a28b0e8c8a24e8d874e05bc746811ea2bf37b4010515d8832048c221413b802a0e3409d8dd9011202028adcf1100121dca05cc0b9023d45662138468a2af055c20e84788e4b10542518724a1ab10b486a4f859f0a0e0a800c7c72002294a8aac13d08c9442e2bf910aa123109c8484f57884e) (ReplayFast.packedGroup 6 0x7841768236831705bc86a4109816a45c205ec31b082a028e7c88d3a811f14e48374057807a079c02b8e9c80eb1a2468f4009817a17240048075167a023c57a40758012451401f80a300ea236c04781091e5a062c5688ae9141a2b920c5c6390c762cfc5a6891f1695042603a808f005e028c01f88db063a00248a285f704da04241cb8abd15a22ba4287818b15ca0e9c8f6910101262ae40dd820702aa00842bc80af0b5e14dc3d187a515e21c543b184bf0c7e416c19d8af915ba0ffc2ed84c507b6298a0c5d14515a2028c01f88db141a2ba2047c02f014600fc46d831d001217dc2f5826d011d042603a802f014600fc46d831d001217dc2f5826d15b2023e0548dd10a0606ec81f80c3004101d600480bd159a02a459c4009817a00fc2e4800900ea01a459d40758012028c2e4808f00ea3fe46e18c2a811f00242e491f503ca1724051800900ea00bc8fa818b04120ce43a18109011e370c5f3408fa312172404741098b92028c0048075007e00bc8fa818b04120ce43a1831d016a2d8c7449107021244ac4ab8d13012205541168c4117ce0f9c2568ea30f22401a116c1331ba1082661b81efa2fa05c20f2cc490152360a047cbd1015231ca03ac009017a172460e80a91a95002600480bd007e01a4051802d1c56020c5644069863a00bc71440098012028c6e18009014600b401f8075012a0dbc0414009831607948fa8069184a062c0f28069017a028c1ce8bdb158a08b45e28157011e308c091900d0ee615e4004408f8316079403480bd182208b48fa808f03de0824600422d814602f40c581e500d23044562803f11b62f6c254831d073a47d401685c9016a00842828b631d12441c2bc81090f2a255c68980911846133c0aa8415201a1dd43b9873f0eda211c45f88b0831747d40168069007e028c8a0913d05f21f240f7818b239107960f2831b23ea08b46188be1179612fc3928c3b083241747d187748e4b08b466681e523ea023c0f78209180d08b60f28ccd073608b45068bc717ba055c3bf422d814600fc46d8be318662f3425683e702ae455c604878d0f1e1c543b18f21000a416c61e83db204a0822047c03f01463a2488381090f2a023c048820d041e3dd2047c0a302ea0b74047822c841300fc05183db029e08248bd879484130f6c8cb41e5999a028c01f88db063a0e6c18d802d00d2172405a91ed004214145b18e89220e04243ca89570122055463481c70216344c2678725186231145f08ae315be30ec8b1850f0af229cc4f08a0320ba0fa40f282090eea1dec393873f09fa1f5420b85ad0d4a1aec31f89d915051c963928b61141a2f72392c39b06362f8c3928c3c96c3143c2548b609a270dbc1ed91971e81333666680bd1786304c5ec803f014601d404a8091074e055460b841d22e9333605e80a3007e47b460b8c1300ea02440b6816b141a1f2460c82310bb2306a634c0a31eed2d8e0f481ef005a00fc05180b51d3244ac048837706f2485c10780211ba606ec09a85fb05412d861f38a7280eb00b4034803f014608341078f7503e61f241ac8074923f143c1f3891e96a3176c9014b0b8d0e13323b7c50503763c4c1a7458989be16242f685028a6f16bc29b876f0f492b166098ff918411dfe20e877e941b1cbc79948bf8b5611ea3bfc3e719263b7c793472f8ec646c211ac5fd0d2908ce39783aa821703b41fc40bd958a042c05e802d0466028c2e4917e821700b40518ebe817b02f403485c9064a44ec10081ef04660c5c56280a31b8e00b418c803f0efe042c5a88d631ade3e7c87d91a51ad1042e01f823300d200b405e8325062e172489d82010efe00a40f080a3158a371c085823516c648945aa477f96c22d1c71484ef0a1e22fa11ac1ef1f3e00a40518dc7046636040f78f9f0052028c6e38233063200fc2e484ad1a2635f43a98327078a08d43ca836f199a34e211ad17b029634e2085cddf197102f605181f31d12042407d8ac51b8e01a41198029017a353c5a78b511952358c7cf83cd096a1dfc6b440bd8052028c5628dc7046600fc1cb810b017a2c2c5aa84b91fd1042e0168e2b199a2c9205ec029014607cc7448109220e371c0168069046600fc7cf8795099e0dbc1bb80811b96333409080bd018e04cc4ab8091046a3564650810b1aa9255e107865c846b028c0f9910700d20fe46d38dc7046605d411a855f1a6600a4634902b095a1dd43aa832907ce255c0e08a0c98d332bc24f84151fe12b1656280a3227a01a401f8c69064a484a562c233186a0c947fe913b03de08cc5768af11f3e2b127fec233186a00a405181f31d12042407d9107046601a401f8aed15e22f946148f9f0f2a12fc62383e708220f141e68c3f232e302a7cec3a71f393dce0148ff49b0336049128d78974b12fc7054ac597ca311c8928c4c846700fc1198325014601a48048c688f432ae455b826e846701a4119910101520c9456281e103de07cc10e83590f412b9e191837106fe167c884859c8f4300a401680692202083401f80a301260c647fe922d245e2b9c2bc839709de43ec3d08753111e143c39e922b178a2e9420e8c24958b02a401482332202083419280a32276441c2ec922d245e2b147b98fb115f213ac8ea4f73814608dc883802d2202083c106803f1ee63404714883b1deb06f442c4ba595a22b3c7cf4ac58bb6)))) (q (q (ReplayFast.packedGroup 6 0x2afe1d19146957b18743254abb9f8a349a555c04b07460d2a042caab010a2aea49fca5306b90216011824304822af449f808515852af6042802302822b0a042c023027e021255dcaab157e3cdc0114ab7828a3fba122c245048e0c7c84a4ab58afe0e2c7e54ab1814e0e3c6e64aad80120bfa555caed00462c4c09f8b250486090449f49c1870e13ec1a88332927f0c0415b47a180ca017c010478f870e13ec2cc436586ca1e1a2ffc42108d117e60a580868613052c24b42bf829e0afa011cabd004617e455d800915620c245808027013e3f9458683971fd6371c58345f980462aec0118abd001a027c87c8b0887a30eb46d68d3a8613375455d4023957a091412383090bf2008c18e83d10096107e01a802087a300d4004826104be095413182430482091c567839315c2062c3d0810d230a034c25f83c507b6048456d8f11083239c214ac59b0cda1112011c5f906122af4564800900462d2c556423987163aba011c2430bfe3d5c130825f04aa098c57087a115da10840048aad15560c7c12282470096008401183a30632095411c8263048609041c58eaf07062bcc2b98397021a12fc07e83ad0eea1ddc3aa873f0e164164194841f21fa00041e884ed038200ec01c81e3052a24fa2ffc00904c2097c12a826304862b6c5708aad1592062c8d387a08bf30c2455e809f0bf23f9400690f922fa2c922fcc09f048a090c12385f915c62d6c02b85ff168517e61228247166e05542fc85ff863e012c01880208bf3027c2fc805715f615e41cb8dc70f1e2d022fccb490062027c87c8ab486132af412f826308da0c240ba8b390bf2027c70987c71b8e2d5c02b8b408bf32ce412f826308da05d40048ab7155a10740ab84ad15b617e47708ace8bf311b42ff825f0c0a098c1d1804b0f8e16bc7038211043e1ae45798aed13822bdc34283f50bf2166c37a85592075270634e89c09673097c131846d02ea2cdc59c8b3b159d2ce612f826308da05d459b8009155a0ce480687730ebe2e9259bc09f0062384c3e390f9168e2ad602b8b6686132af40048309156a0be45564309957a2ce4184900d0ee61d7c59d8b4d174a027c099822d1fde2cda5d2cacf15da015c6938af316c714345b0c211075215fc2e885c4969b2ce41848b3b201a1dd43aa824120b20f1473f8b4b9ed22b3a59dc395048a091c18f804b0042008c01a80311fd62b2259cc2431ead0c2655e8adb013e04cc184837322592c3e1c78b0581360c22571c42d1d192b7e01f8068957b2afc5878abd02963fbc5894abd961e2af455f8adf04aa098c1208247029600c408680d295bf17cc3028241048e00ac0a58ed501a6017403483e0957b2afc5878abd16252b16213912c957b054415fc691057d2ae61c58f230d16166a4a3c04b07460c7c8e6834b1bda147484344f989f23c7a2c4ce8b084216247ec48bf80960e8c18f88be91b703f47cb48bfa39a41c48af478f8246456a386c70d000117261ed8e8b070a053c2108f531fb211a426f867e853b02d414e91708b5f16bc3e344e389c63f622d7c2231c0d14e61d189472399138e1fa85fd1f4d0db6271852483df359c2518d6c811f023c018809f21f245f402b8c8e811f015c0048b6b00ae023c5f191310ec61ddc3de8bdc811f015c5ee808f073615e45f28abd157600d418d83870bb213ec19b8e8b078a0f5c1ef8bdf09623c942cc80bd0cda2f8455c836c811f015c0f78be3011e2f620f7c1ef00ae16bc29c8be517b22f7c2ec80270b922f7c914841920da2ef22e4c57907360c6c7d1873d0eea1d4c7e0832911b62fa22d7c0570a722aec55e85af17c914e602b8bd683df015c58281ee80af14e402b8031013e43e48be8009174114e645f80570b922b140048b7b0a1e14e43c78b76958b00245578aad16fa298c5b74ab988260e9c78c4a73829e11a22e4c0570b911e3e25c878e917f015c0048b7100ae29cc45f800916ee00a41cd8fea94e7015c0048a7315722dc45d28b7a9573015c5418009155e2ab42d78b6e956713e48084a8380122df2539c8bf00af015c018809f22fa05c40128fb480af3edc02b4767a42a1d9a29cc3390012385a29bc14f0d220afc5014057986a14e429b8ad915aa00940b8805714c70e1c01a84fb0bb20cdc1eb920494070e1c18e814f0d221c3c1ed8e8b1e12247e1bc84688a73247c83d853893c300c48be45399ed214e24abc027029e0e2c34890550ea61d5c39e8777082643c41d64539864a2b6429c491f9ed205c246dc4eb208d22fe0048ab303dd22c60b78098892310b40b784908f47176c3d14847871635ea3d2c4231a6d1cbe3978d3a8f471a142cd47958bba13ec823421b8132086c049478fa0ba1dd43bd877309fa1d7c79383e307360c6c2bc8fa31ed616b4209841916f21a645b483a702de12623bfc5db09ad1c961cd83e71a761a743b2879108ed07be29c809f006207ba29cc5370e4a172461a8171007a3b8c61985d9185e2f74014839b063615e43bf841902461cf43a98781065213ac823859b0a7230e23bfc579185e0e6c5e3813500b602f461847258a6e17240b8814f186a1a4415f85af1866023e277850f03ce023a02bcc3301fa015a2e4c00916e916be348814f071617648fc90a3229643cc27984f906fe11a41ea8f1e8a7319b474245379a86304c17cc09f04130e3c018808283cb) (q (ReplayFast.packedGroup 6 0x33fc6d98d050ae6001c1cb873e8b1b2ff40c38dc319a9061e0c38cdf17fa081467c90e518c616346788419168e32140918f8f21fd061e5fe820519f24394631858d19e210645a38c850246061c7d28b988b1b3a0c5fe43d18cf616343458e5c874b15fc1d28f18840b339c1ca820519e20f4466f8bfd168e32140c38b991ffe1df4394872d18c6048c73b472d97fa04cc14b8d0289b700940038fba830f2d1c64283a30136392459c878702aa04840998cd5030e318a119c0351efa0cca102cbfd1692339c1198c63095a0e540bb83d119be11b481587730eee1db4385915707c6081466a870f07b63a2c7bc83511b2a2e6426a8cff0f623e5a102c395095a08cc631902b0ee61db48ab83e30eee1c2c3ba875507a2337c1028d0507422ff4018814d224a33fc4a78519173239841a7423387a2337c1028d0502ee02d46fb8427026e3cec11c82ff19a908161e88cdf073a2e84631820512ae2e62102c72d1742318c1e88cdf02ee11b47ab873919ce12b41ce84d5148e08cc0228f57052604dc2d28b190af208142d58a3f0746136a396c46d1742318c7ab8739052602d467384ad073a16940bb83d119be0c7c4ab8b99005a01141aa802109aa1794282905d15021dd454485ab0e5a169c1024957826e05dc05a8df71e76335418c842719ce0c7c17f83a307160e0c848857312ad2e8667384ad0b4a05dc1e88cdf08da043c0ab8ba1181633547bc8351173213542f280fd12b626e481a91ee98171074673839d06323c5c8154ba182ae107467384ad19ce0e741e88cdf075a1dcc81d876d21112d3e3cb877496932d1c64243d197fa0e645a38c851692026c6738b99095a0f425a4cbfd1672052c2354b399fde2ce25a3c13f1e6e027459cc2ff1ba23352594c03d190d299632a867114ca38022dfc5bf1b192c9e2a18ef68f5b183c3d68f88958b2b146eb8b47145d2c9612c826b02192c060178b00964703f43864ae78096294c3ac80ac95bf00bc1a9804500f12b1634c8b48944f1b145134abf87162ce202bc17700ad297618e8ae6927f0c6c7ed40ef897203ba3e0d145157d1ec63d88a5c8f2f0c6c7d14245848a1f02214c4291ea51e1e56f8ff881f3176c8234041808203e209dc00d02751e06050913c8e770e9c8a745b381ea31a2078c0f11eb116c60428b4e89b72b147504451873a16c21e9c45107a50fa618e8f0887cb0e742d943af8cc20e0a0c3c4b5079a106473c8787231e1e02001c171030e343c0018ba11816062604d8dc28007062464784bf076a061c68780030312323c07e87770e16000466484bf181600cc0f38d3906a240ec555809f0e6213747a289468313061c6878ecd181504560b080a50f8d044e1a98045224d000e0c38d0f181600cc0018d2b022638f464741139a360e4c25f83ad022a044c5d041158eee1c2c8468d1a8227000c6958e6b1815000e0c38d0f18160e240018ecb191d000e68d839309620eb43be87290eee1c2c3b9876d0ebe1dd438a878318160c6c0c38d0f164e2c8c1d78ba1007a03f47438d271fda34ec000800307d20f940a381c921ca319c20c8123022a044c221873f088a06241678655079e136c13b873a875f1e0c1c4831b063a026c01f8dd102420ebc633841908861cfc2b9916f028e419c1d3815507063d74244848112390ebe04d822c830f302c0c38397075d061e55682ff030e323c055832516522c9469e8f07127e342c83a43af875e061c64782ff01561dd43aa8796927f3c1c108893e8f2f2ab45d08c651a25061e5568ba10f2e319c0c38dc7234e34aa3cbc13305fe027c0078c8f1a2e40ac3cb81469a2f2ab45d082ff16522c943ba87770eaa1c2c82c83c5006202d473f90931cc203541b782832255344e6e38d2a9a1713bc69c4c8b808a322a684cfe3088533161d883c51ce1051e0a380091989301e8bb83ae89f300a4277911e89e713cc27c4147828e301c04f8cc4973f00cc4e04187813e0bfa0a3c187028d07967f280470422174c8a991ea830f34cc1c78c06828f051c0c38d0a828f051c5cf8cc51a6634c40f28c06991b3f940258d2483cb009c0b890f9001a3f947fa8d34828f2e7c6628d33030e342c0a38d351dd217645b082110a8a08c20c3cdc3180d051e0b883970bb2051c646808f097e03f468b83ad0f8e1ddc3be81550e161ca40c381e50001051e0b88397004e3fac6948147180d1d2e3a5800d1381321e1c98c86999b18042814c93806a27021bdc37b0b3131ce6ca8e671ce531a62428eec974b2af406c4b67820a05040d64b5b9e1a034a5abc69908ed2d362dc82e90d65005e00b801100ed2d2e10e8e6e9693375c5a48b478d8a2d1a5a4c6bd14592d1e3658aa8944f1af43618a26968713bc6264463884e04dc23145bb8b76076c1b6429d88620a72580cd3f06a601146848b009683398c79f4b3b9e423b7c6494b398d0a3ca24a0c49f082a250259bd14b08cd2c4e052808e961b108472f4b0989923aca583c31f063a0d643f345858b0a2b22580cd3f1d92435a57dc3971ffd2bce1c58ec089cb075c272852695db04fc0538dd095c341a41fc478b8516186c377864a8a8f151c3238e090bde096429244d98c6213643c54605a1e6171a2f9c6050be60f8256dc9ab134e1b0c4ce4acf9c3a247449383ff122d2b2618e83851f950b9e04a82e701252b0e1c586852025) (ReplayFast.packedGroup 6 0x386c0e8806d0bae1bb488d8a95054e25a408489c91276245e61e8bcd02462f8a483c957015924160fe82b1152a3f2414180cb017e12ce02484b291f32db40f38bf691cf245c47348f791ee23e408888e90d9223ba47cc9070d92240a47bc8f50d9223e232ec8ed120a044447b44b384ca09b432e449d896612746254a9586e20dfc2d0465d8cba0252549c387066d2666024809291e73f2447991190929124e2498ace83a307f4158859b1f9209940e781d1013202540c8806b1331268e0d486f1062926661138283062a175c0fd498d9346263421c899894ff0dc43c34a7d86b6244a533c2cf1c050b5e23982d72161205640a8020812300fc04841fd83fa04fa530c06b0219292e2ac8284935b183430989ac948b128c24f8c7a946f14b429389c89463109c23049d591d2237c23988f0923f0dbc48f492f894a389a491c923087610fc5224923946210f451b491b923610ec21e8a669237298421f8a7e922f048448b891a91f7275421f89e691e70dbc1b9849488e324bc23888fb08de23ca238c47108e6248a4fac19105ba05d20ecc2db03b234024f7c9a90d7a26aa118c9690a61073605f80cb05b60a0c68081cd239e08c24f6c0cb00fd27a618e835a932f1bb46f24987811e2e1a4c0cbe712d7023c5ed41fd92d6032c11580c700fe07f4604896b0bb2000a4bfc375240125ae76286290c4a166c001493b92d606fc4c1493193161af44c3492f9256247423a88f4925b25fc4c48439130124464d389a512e524062cf914b1f7923fe1b783790f9311a426b47af878619ac30345318c6e0b7c680434385b618e40ed8d0085f706a4086425180da364a0fec28304a217bc2f590c1214e2c8429682410f92340417d82df03fa14c42938525063e3dec3c68343201617440014531932608ac29887af15262a5454b86bd08d51ebe47f892e8a6311ac3d7853112011ebe498853513da1af44f741fd850609442f790a7164214b4113822503fa24b40388a4b0f5e2442496c28303fa017c293831f1ef61e323e4c0cb05062c8485380bf0482430412885eb0bde1f243c38969132609942f6892d0006174449d85db207124ee07d81a9061611ac359893b13ea14d42988aa2927711ac29681bf0c7e24ec35f89f6925b264c115899703520c2c4c9846b0006174435989e911fe24b24f4ca9d15361afc53e48ff8a6623fa4cbc009021925a60eb89688f9309944cb82271b361f2418e831f0a5a0d7c44487af1115265e00f8019132e077c1108992932f0c7400f8019063e14b40ed8523132e08ac576835d1ec622224cbc37f06e21664001499393d2363c54c496983ba1e3248bc43f087a245a4b2c3ff0fd5258e4b18965132611d44d0496588e611c44cb496392ca258c237896896930ff43f548e7923623a421c88e6923723bc48d843b12512bb60ef8db90a4244e20e6c283048209bc0e881cd0f1b032c875478783a2318a1c8c7710c121954338422d81361e1a09fc391045a31d409f878d197923667f0834e827f23640a3813f171e009c6478cc3223a05c246cc13f11b232f41168c75072232148258cbe91b308b463a83910f1b3b445f544a9a2ee403a09fcbeb045a31d409f8aed197904fe1168c75027e2d22116cbeb045a330c1c88dc6845b08b40b844438b72085a208c587070508b61168cbd05fe12e41c88411171e009c5f58fef02420d92208cbeb045a32f417f84b9072200ac1c78081024200a41b2422d89720e445f58dd10242339c1168c5d08221e1c01f8cbf072612a478881470eea1dcc3be90670f061c543af872902aa110c82d8f5d1ecd10461c88beb1ba204841c484b9171e03f42088b9b0f8e05540c28e550ef23842208c8d907121e321c8cc9917d6331c65e8c85197e2e3c1c88c8f198602742088c74998f0e445c78c8f19861cc40b88cdf197e0e4c00184fb198e3a0479e4cdf8066337c67cc9c10005337e66f8b8e99e340343bb870b1b650e465c78391197a027463a817119e23edc65f4cf186a2337e66f8cc699cf105420c814721ca317266fcc8f198605c404e8c7501fa12e466ac3b519971ddc3858f9687232e3c6478cc3064a009c63283cd0eae1ddc0b8835b1ffe12c41c8839719960274025919918ea0f8c8d04cc9884a108c7be8e8a9933026c5f54c8f9d062faa643c68509a9104601380fd096a0f3420883e320752a7e31f8a9e990b05c43de8b8f1a5e05c2634c6471b2a18642cc4c678056026c0414c63839a0082605c6610d610d961e683651fd52ff618c8f6a97430ea46d84b99813e082400144478972111c7884b49961e0bfa59dc28b23d11e366e59044895312a420e8157073245bc59d878d000a3d421a2c34519312d1e1ef903e967313840dd4b198c0217ec2194b17864a0d1465c40bd873202f2273c01f037618042fd84e723bd2a4630085ef07c128fe07489eb890e05d24f4ca3f13d214bc4f54a3f8a6a14cc548434589de326a07bcded00420d1407b83f892af052c14b47b1853e0a8405a84311ea91cb6132825703ed081618e8f951e99061e6738bfd030e33541028cf10cf7053424b4205830e33545fe8497027e321425c8205076916367ca8bc0840b2ff42c6813318c604fc642809b1732081467c83a7097210640908d03030e33541c4831d162e2c643ba87770f061c2c22183c5207e3e5427d83a50706))) (q (ReplayFast.packedGroup 6 0x29e43c681d52221042e3d788e50caa1aec2b386130ce61f146fc820314ce1f2c3dd81f70de207b447790c70a660ffc4fe8a011366281c1a08485021523be1018a088f5f159c47281f70dba1bc40fe82f70d7607b415388ef0c7234040ee87ae91df286c30986531faa1f2c3dd8a17142a431a472c6f103fa0a9c1588a190de21aec4728df90f9e23ac0fe82b10dba1bc455448eb83fa0ac432b8a671fae42ac087846d13ea26fa472c56703ee1b7437881fd05ee1aec0d481ed05621edc552865d83fa0ac4141860d218e14cc52b8aa1021a15c603087ae8acf1bc40fe80cf056229b437880cf03fa0a9c50881f70de2033c0f68a6b0caa1bc436e86bb019e018c30486730f961f143dd87cf218e29bc44d853305a21a8c51a8a690b4a25a459341f783721bc4067856713ad06e60fe8303055e0a0c06580bf037207dc035857083ef07dc53f808717e5181603882fa8acf07f418181a9055e0a0c08681b90ace09442b8c8f717e5159e0fe82b1054e07b40dc89d113861b7435d86130caa19cc3e28df90f9e299c2b389f7136215b67eb90ab021e11b44fa456783520ffc4d789c5090a133a0dcc1fd0dba1bc417b81a9019e018c31482af05620a0c4bf84c5021a428c0dc85f70a0639ec28441b983fa0ac4157891f12fe02fc06580630c520a0c12081b91cc6197428144b38a0e43341984335a13e0cd20f6c1ed0dde3c320f6c1fd017e033c0658063149618a431a82af05620a0c23281ed1e1a0c0c17b81b9087210ee4728bf28873255c24b8508868b0b7c35a4335863a0c8c1b889010a110bd62bf860480cf0e9c4cc4063819e0bd40fe82af05620a0c1208067019602fc47d84b3034a10ec0438571068a018c47584390ace23bc18a4063868a07f415780cb0876021c1b884b300ce0cd403182250ada240a1a2c43b0966027c0fe82af11f6019c158834511c923ae0358a7f03ed2396491892c868b12cc0d28283021a0a0c25981a503fa0bd415780cb0876021c1b98567062a1bbc03188f30ae20a9c08488fb00ce0cd4035900b12760d1458b812318e10d161a2812318d515c60fe82af11f6019c15888e48acf0bdc26b447186e60dbc16e82df093110ee25988fb00ce07f417a8063055e0ac4141824111e215c421d88eb0876069418182f70dde11c42b38bf68ae3032c033833500c615c460d48ef8dde159a475c1a509ad15c60318571168510e60df84388ae30a0c25988f1034a019c03188ef045623ac2b848e5930628cc21f8a4e8967032c0fe82af00fe23ec03182b109662f940d488e689670a0c0fe82a7055e018c03380cb11f601fc5788241017e12cc472891b82462f3a259d0cf02123a641bc837d096523ee03380cb03fa0bd403182af050630fc03f81a511f60432481c06703fa0bcc112822b1a0225a42b548fb80d639a247bc02b00fd23ce37885e691e3069453044718a5a402c378847091df2ab405645679346159a0f6cd9303d923ae8f181fc83db187c31a81fd05060904142864b060a0bdc0868d0103da01ea46fc2ff19a1019e475825105ea018c0fe82af11de237c478806700fe30fa478c2f500c607f4141810d060233b2477c2f50352135a46fc25103fa0abc15888e68877246c4c644398876237c21e843912d910ee4ed89e7087625d2475c25100c607f418180cb055e01fc5fc48df91f625c23d7c1fd049e02fc06582a70562090431c8d0103ae1a9483c866b1c3e25a2352c37d0041159e2b88d9b0acd19760fe824f017e032c15382b1050609040dc8c8b02161eba247c2dd0c210bd60fe82f500c61974247467193263132247c48f17f1197600482f48c23002418a448f80564082238c3150bce09940fc900a83730c8c1208d01008606e401042f584da0b0e0d48f3884db07f415782b1019e1192031c1fd055e018c0678f4880c707f4157865d161e018c0fe82b1054e446c084406385ea090414181fd05620a9c15780630a621974136911b1f92123c161847111be275447788e311d623c44748655059e184435f867112961a92238c2c303fa0ac4031853105ea09041418fc922360a9c157865d04da123c479859b045601ac02e806d120a0b6c1a18d01062a0d2c31d85f70c6a175c4b18a3716b10b0e120828303fa0ac47e4911b00c614c415382af0cba09b417a848f0b360b0c4cb891708e201ac03689c906862412238c1fd0562018c29882f504820a0c7e4911b054e0abc32e826d091e11c247ac1bb0f19123e16e9111091e05d2238c24103fa0ac415382af00c614c432e826d05ea0b0c2cd899711e623d42388d0105ee3872238c63b08e22b9247ac8f711ea0b3c48142c39f92166c14185d90bae0c5416182dd05b623cc4828f0d1c3a23da482c05d013123de47a8929124e240c49581110c121af453242f5848207f415882a7055e018c298865d04da166c37884d684db446c0d481a503220bd40818305023623cc136465d80c614c40fe82b122360abc1538f39035206940c882f5060a046c4798d0104db18d431d847115fe2d7c47b865c80c7032c03141d184da4522031c0cf152607f41578f490562166c031822b1fde1764180830303a2135c4738c3c83a3018c0fe82af019e3d24158859b04563fbc2e883010606135c4738c2f182a3dcc6204063819e241414181fd034a0ac42cd8265062a241c03182af1e92) (q (ReplayFast.packedGroup 6 0xe4c1f384a508f1016622a844f08be01621b3c36718b507961d481e487230e5c874436785f22ef21a1c57f0ba2428a1a0c3d907a50cd684d809285f70e1c01a8a930852017217bc36320750bd61eb80d485a30004203853a8587115c86d426d85161922128c28b0dde2af2123c2df13f1046e18890a905b2046a121c61d181d08c66058deb0b3d08160a88691166d07f61f3836b06ce12940fb879108ee169c8078dad067507de3bc900e83e7129c39241ed810a2cb20e6c45307c106e61218247085a410a0a2c361128904360428dd515a9042e0428b108213255c09f40cb8332024a05fc5b1010a2b5403dc95702e101c602583a3222d01ae1d384c702d23932032c2750f59018e0a28dd080c312f40c3405f891a0bac07a86b50bfa0fea02ec4ff0409005e00b8d93002e0a0c08681fd055e27b40fe830100ba01ec15782b1019e01aa02ec07b04d9005e0828016808731fc5228c7c802f010c0fe8017060601ec0318629055e0ac4067901500be0174030843a80bf0c74191837f0a0e14242eb825080bb0174067807b03fa005c80a804306060abc158806a80bb018c14180bf0196008427080cf008607f400b862911e201b4259805d0bae0c0c5fc405d80f607b40fe82b10de608c42b7404380c618a40fe82af11ee00ac043805d06e20e4421c401780c618a414180cf0196005c021850709660c74030861104ca23d2021c1fd00c60a0c032815b002e0abc0e680bf0196033c02f807b056217dc19184dd09c2010c179802100ba119403540438482340402181de802f0a0c032806300be1554038801704560c541328b3880e30a0c0fe82a7055e018c05f806501960ac403d8009062a09a47028629019e0904038805d0d4a41e4010807f8cd6387a038c46500fe01ae4738bf280cb07f415382af0506018c05f8241056218a40f6807b00be033c065800908ca0c54134826505ba0b7c16d8335219e01940e6806b00c201740228dcf139a245c56d88e71afd01ae13282f680cb0994134806500c20b42032c56f09ba0194284833106de0dd448285c7210a3a5a032d0f305ea3a5c482908480bf018c31481fd05620a0c120806500d601c402f81e9019e042405f810b066206e42a281f3062a07dc284859f167241e20fbc2dd03fa0abc158807b019e119429881ed0c02300c24941b9a43a0c5a085c10903d2017c032837100420bdc270831503e6433203dc0630c5207f415782b1050609040d480cf021601ec30280cb017e04240dc81f7058601ac02f81e90f920bdc1b88021062a13846d4850285ef09a419a82d1967200820f4c26503d20c520fbc1b900c601ec05f80cb05061814067862903fa0df41b98787066214242fb84e11a021e84179872c837307f415882af0352033c1418063021601ec08481cf09ad04261138557062a09940fc407b821606a4067806303fa0abc15882fb05a201ec14181a902160bec0ad81b9019e07f415782a70562032c0fb807f09a20bdc216810880f70a0c0d4810b05f6056c06780630c5207f415782b10482032c0fb810d123e25fc0d4848f068210847ec84691c7641f4284831700f618048428e5308e10d060d484d485f7042c0d480cf00c618a40fe82af05620a0c1a082fb00c20d0c26b84d512fe247c2108fd90a120c8c1c8c4e10f190d0e8a587c90716135a1a0c1fd05620abc031862903da06a406783410216135a1a0c97f0e1e428c8e8831685ef30fc48d8be485a3135c26a85930bfd094618e83710b3e14220fbc1a904560c5416e82fb00ba23fc04c41cf92fe428a0e6c49712ae0c5a0dcc1cf039a07f415781ed050606a408581b911d907360fe82af050606a408581cf02b60b6c18a81b9019e07dc408896d07fe25bc31d81cc83ef07f415882af03da06a4141810b039e056c1a18911135207f415882af03da06a406782830216056c15381f71b7a263c1ff899483ef07dc4f790c712fa0e443dc41cf83fa0abc0e7897704a223820e7c10b03da07f415782a705620a0c0e741f7935a18244c841cf839e080c47141cf835209440e7831505be061c4988988839f0944115898483730b6c10f831482b70b6c1108314821f121c269410b82b6042c36e86f10d76033c0f681fd054e0ac40e781b90f6e37e43e7810f087e2aa44758a18821f29bc50886571fae42ac533810f08da27d44db41cf954a10fc53541b982b6042c37881fd019e0ac414181b9039e10fc4eb86051469073e37889f30c0a295a0dcc1fd056206a406786f10372056c08586dd05ee1aec141810d218e14cc0e7843f146a15c453441cf8dba1bc40fe82f70d7606a406782b10cba29b20dcc60d0c1229b20adc6f103fa0abc153897d02b6080c4bd415b83fa0abc35d830305ee1bc414182b1054e07b436e897d134e26ac4d4865502b61edc3048343037225cc302898483732694863415b85a218b411e8df90f9e080c7eb90ab0d4625ec087846d0b4a27d410b8967038e073c0ad897304fa1c12085c6f103fa0abc153810b12fa042c0dc86f10d76033c0f681fd055e0ac44d3898f135225cc306867304061f2c4bd87bb06862444863410b83721aec0fb856711ca184c3d786550ce61f2c3e287bb1bf21f3c533810b0dba1bc435d81ed068226f42b68aa686830d0c0fe86f105ee1aec0f682830482431c29989cd07fe26ec46282fb00c2) (ReplayFast.packedGroup 6 0xb1c318812111da25344b989c305da24443658323064210d41ee8ddd10ce08f416289d1019e202c13c817f0e2e044441689710b6616e4454821d01c6072c1298719025127460908013003a216c0698271218a1ccc6fc844f105a1c161758193147d0b1e31888ed12e6253417689110d960c7419083e113be18ac5248b4d10b622a410e823b04e2431416381cb0e661c14072882d13970bac86f49c98802220a4dac9b510f1271646786cd116d22f645e8e9085470c8c19082a3049e37724e1c37d003a04744c8811892e725cc36586c511ad26fe0d387e4937b18dc32c80bf1c3d26ee311831d06420f824dbc8b70d9e233245ec9b7117a1b1445c49b78d9e1b1c46a49b591a21b1c45b492b9112215e18e831f0abe0d6241cc8c110b2070441d8dc1111d20c6190831f1255070e42b8831038620e24d9c2e90b722d2a4d8c6290a1126be30e83e0903b23b41be83710026007440e84690d96206c1218b5a935b100445349ab919a234435e88ce935323b4009801d01a6036c0d482431209269e1bf837705b647da4d2c013003a2e924d1c24301b5265e41b81bd10a92656088817906cd260e1b88013130526462438738815302a44c7c31d20fd263618e83169317262c4c688bd0d7a22ea4c6c6c30d92235a4c5c8d311aa1afc45c40cb80320ddc0d580ca931310f45f9467590562064432867510092616404840d1135260e043819f010516de191831f0b6e362a42bc1bd037e215a054c31d0152031e65e895717d901e600980190aaa01e415c80c7057925f64be88d70d8e22ea4bec6cd0d8222f24a6c94d11a61b3c45d497b8026007406c49778382230a4bac3ff1141073631181cc92e7235436088d292e323b44a686cb0d82408c46a496f91da21f443d86bd0d9221fc811887292d300644b4496d833e034a4b4c3770131259e039835a92c70ffc437494d8d961b3445c494b90161b2c3fe494587fe21c249dc095032a0262498c2591b9124b646181c1107d24ae24183f2925318dc32c8e1e8b970dfc1bb87a1050e056c2e5492780da036248fc20310cd210e18e831f00de0d7239ac89111261af444a4511863a0c7c595850f1679087639a88428153247c0548511043a0c744938d0c906720cc41f4927863a0c7c683850f1a21247e18f80a906461444291891e8a0f0c8c18e861b0a0d247e18e831f06b2222a43bc8890a5e2242288c0a90ba20c7418f8359111d087605488ed06fe0c741bb821d166a144459e85d114bd144618e831f165618dc31a86390a1e231c46586c510ee0c04047421d815200641bb8511124e08a410e80949193247c464492786fe0dc405f84b30b420c7419185070c520c7c1ac8835124706f4429483390661b2c41e491f918e1b2c43b491b90da22443658892815323b42ec80a91236144605f851092370dfc1b8859f0c6a18dc48d88d1119a1b1443c491b86e20c7400982b3010e2b3248ac1c110b102a62ec8371063a0c7c5ff80a91736223a488c8cf119a1b2c43c4905916e233c36488cc91e7234436088ce91db0c744798c1f11e60dfc1b88af715f23154476859f096611aa476c90511da23cc5c0802718aa24442e68c5718720e6c87781bf1d85244647688f3170231444828d1518712416479831f1859240e44889018806220a47fc7ff081e224247dc321063e1fdc20784030fae40dc3f548f7803e004c00c801d213923ce479818691eb031c3f048f386e2004c04f808291e3101c43848ef86e2004c04148ed8012061a288c37f06e21442475c5550fcd239e18e831f06b61f9a472c31f063a0d62471c883213e1ffa470c899113a2046190831f081e100c4009037112d1f2e200880a88230e9c215841080bb0e1c02e47c584b637f23ddc04523f908e62138238846b17c411a47af8eae1ddc8eb47ada2623092371c6e304d90cce1d2838706651e9631f84c114851e8614382271c091e3635e86531fa91e1e0d28e5a8e9b31f42588c7a8e6b213c365884c81d303a4175848702ea1ce47ab84d281db03b407484988d1f03d434742f19e3611ea125ca5b0496282c5238787148e10240678a388497296c523824b081228e2125ca5b1442291c207894d0c1e09ec12587350e9a0bc40c080c913150bc651086cf04f6272c17889b5058e27fc04589148f0f103c4a647679bce166a38bc717216d1cb630e826c82bb04440ae47259e9e02620afc46d02bd1c8613990c48ceb044433a46a59b424312351c28b15791a060d28da48ceb03840ae46738aaa0d6232ec5c103b6171a119c3870465139627285270646008232bc57f0b9a1702308c54517410fde0b483f6839f1a440e7460d884a196c23441cfa14610ec0e741b182d206c2302c395203517fe5428a870d96288a2cbcabf0bae165a2fbcd951cce40c22d8c3051611165e5598fa88b27143c3b391308b1f398c7c243478c7618e41a345718f4a446a2b7ca8d151e1b2c514456d8ba23f3a2b3c58f0b2e0e0a2a2c42306f213ca1d2cf95074914ee18e907c8a2312cc2cf44e18aae01da268c02721dd12f633a86811c3d12ce33e868d1c3d124e04e8ab689131224827448f839616ac288415d859e38040ae87210e9111c63c1873f1f7e1112232cf9b1dfd113e32a8a6688770e047a18f5e86cf0d9c62c443985ce05d2027c04f0a420d2a1ecc4b11a1101661d4805887a7))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc088896f032e3f92088c07901da23b43648873024a1ff4088801700f221fc39c848311e1049647680ed0d9201e4439801710fe05dc0c9819d13863664066411991da03b4364801700f2046443f8873024a1ce42418871080e26fc3fe412591da03b43648079023221cc09281970fc9049603c811911da03b43648873022305dc06681a10fc9033603c882510c219544098a6702221d1c3a487370e32049421f886f019a1ff4067885104ea4312066c2cf047a005c03c887f11da24440be80cc823323b407686c902ee005c1be801f0026006400e8293024205744c58905213a0b7c0ca868110560464402817b10ca08f432a82cf089e19d43a3846d019a466c4e785b91166072c424415d91da1b24149812102ee0df400e8199035606a408c87db0ff61f5c0ae817b0fc5057607082df0fea08f432a82cf14ce05743a3846d019a466c4e785b90fe2072c3ef42938526068c0d587d88527007c0098019003a20640cf909c81db005c03c887b11aa0b7c076828105260c3c4c187f7055e206c1be8371035622e42338988852701e443d88ed058e0b2448240ed80f221ec42d82c901da0a4c390880a852722e403c887b002e23540bb837d003a06440cd882d0232206c21e817b0532219a0bdc2df1bd103b603c887b002e235416f837d003a1ccc6fc80ed101606440cd882d0232206c2278de910cd03b607d807910f6004c00e896d0fed005e03c88ed0d3205ec4c589ab01da1af443d801705260b260d587f6852723b435e82c705260b64009801d06260c541548e9a853f42e4533429391da1af442d829f109a0a4c0ad429f91da1af448f4293850e06f441e401782f601e447680ed0d7a21ec34c89ab017e262c00b82af1fa601fc3148a950005005e140829f054623b435e886710360b1c18a87c505ba005c416880b01c205e414942c784561fda151c28105b20a9c188429f91da1af41be801d02ee06640d481a3105a0464405881b01c20a4c43382d9054e0a7a149c65306420c7c0ae846d08ea0fcc45440ed91da05ec34c898b00f221f446982930546227c07682c5881a2032076c37d06ee06a400b80ed09a90a8e0bd807910fa23b434c89ab054608ac3fc42a38d3223b40bd80bf00f221f4149862b00fe262c14082a3062901fe1bf837d04d20b6403f42a383561fe2149c17b11da1a644d582930546158c39a42a391da05ec34c82a2852705ec476869905260a8e4728734852720fc42e897702f623b434c89ab0aaa1cd2138c26504b208ac129c1ab062905ee78688ed02f6094c094878b1071094e46786bf116d05ee0c6892b0252193c0bd4243910e057c440417b825236442b088351e1a0704429412980f221e442b886c80f323b403c86990d8225cc4798857112501e603c88d711da04a44a682ed11a605ec461891b106222ac488831d063e101c1ff8359101a227c2b180cf1066071e0e0885c82f723b41768129123604a447682ed12220c7418f8672825301e409488930ab22392094c0790252233a0afc013003a090c55e815f0e8904a603c81290abe224a094c0791bca224c6e0892d10b9038e2af8e6680f323b4366812900f209c4071897d138a2d342f68dff04a5038e138812900f2071c149817b10ae16dc44a8831169a17b43288665181e37fc41a888111121ffc4418863111609dc0e4861301c618cc1db823d058a40f20bdc29302f62302149c8ed0c36303c0c688f31136202441889ac84e304a403c88ed12d209c40e38293054623cc42b889485470dfc1bb831f1062264481189cb0ca20b1c1518de3031a1712163c37711ca215c2a690e08547169444788351102222444188630b6a184c1db823d09b2222a149cdc1112a272c2f68dff111d09c647686cd0525094e138825285272714861829304a7094c0c688ae852723b44e282718abe221a129c8371bca088e0e08854838f0c74190861d02be20741f0418d8aa6141a0bdc88f1b8220ec786891482bf0c741908455135d03a6191831f111637c441a407991da1b2c176801906ee206c488897301d201e44338665169a026203cc8ed05da1b2c0af894b11da06344a6819d052605ec476897305da2444054837f06e226cc3fb822305fe04fc2f285a100f2241a0bdc2ed02f506364b982ed122216e40bdc2030439057e11e82ed11da1b2c4a6897302f603a441682c9122209e4070815f0dfe05f60be85b50b7223240e5821c82fb071c476891106460c7c29588c90396072410e883305d22d2a0bdc8ed12220c8c18f86310c66232445485b50a56120c13286b682bf23b436580e9105a03840be82c912e60bb4488871f12d216e40af90b481d323b44b9894d05da24441758971090e273c2dc88c9043a072c175848711da1b2c4c88867047a25c42dc89fb063e017c4e787a7115206340bd80e911da1b2c3e5889c82f70324068880b1286216c07186a4825323b436582ed002600740908253122225344b989c302f6034c4058f2f01aa0a8c0bf8867058a09c441682eb090e273c0944271863a0c840888717086a0f820bdc12111da094c4a6897313861b2c18f8705105a05ec16382c9019e43d442d89d1115209c4862886701ca1ccc39c871d02bd0b1e0bd81210026007406d889d054610fc43382c502221c5a129c1210026007412982431e1a036a129c121002600745ad41299192) (q (ReplayFast.packedGroup 6 0x1de03b82230fca08643f64271936e21e2111c05f0c32088c3f6423d82be238484f840912e908ee311861902bd089e305852f0c81088e03b87e500be1b1c4de87fa84331b3c3fb41e984ba09a418641df8c3224a20e9c05f039b0c7419081cc8383188c49440778fea017c191831d00ee18842c888eb0a0101de03b81bf0fdd032e42b87e680ef1f7403b87f500be089c37387e70ac6179203bc7dd00be0c8c18f81c1017e37c437387a90b9623b43fb80cb00ee24a2065c7fb0d86032c3f641c18fba0dfc1bb81d303be07042e041d3934e074c143805f00321b4c7e68fad0629074e1bf832306ee0c7c11382190b8a074c0e0c5510fcd05ee46885ab118901de02f85eb044e02fc6df88ef09662fe202fc05f02f6004c00c88e700e601dc3fa909f03821bac0f4855f050a08ec5a48837044622ba11dc17b00260064473807300ee1fd40e0855f21321fa20e0c1c10fed082e18e831f0bae0d620e0c1c102f6239c00f801d0026006484e8073213e100c3f541c182f6004c00c88e700e6427c03b87f5063a0c7c33983590a5a082c02f87f904fa05ec009801911ce01cc3fa87eb0fde08ec0e088f50fb108ee35d86090c821ee43b886d90ff61e3420387e90fae019406787e0843b0c74190862b07c1082e0bd87dc83d3186c009801900ee01cc2ac850a83bf0dfc009801906ee007418f865d09ca17020e5c323063a26c208cc119114d06be17f8d4282f705ec3fa415f91c2057c206840b1171057e402815f101506460d78803032220020d7c1af0322101444c41af9142102c44b41a38dda1b6c0cec19b032706740c988a1081e22a20cec8051016100c401419b86fa0c841bb831f07e6394c07a849483330c8418f80f507f5064e20384051171064620083fd100905ee0bd8b06831b0cd404a417d8b560b520bcc01f0026006400e817882f7158c3f3417991f6427203cc079008221f200bc041002e235a026c263009901fe16f807e82bf1024408415d84b207a20adc399238d04a63788270824b1afc16b4111870e3eba087c6190dc503b61de8488809f0e8402740418cda0102072c39f0b91037e08391c2809b096c02640cda3e23a5a04cc39d0835017e3fc804180be23b40668041120a037c115809881bf017c07688ed019a0104482898b0f42381414080df107a06f442d40df8d92265a04cc01f0026006400e87f70d924272020c11100be03b404c828902b6037c18f901f0032007c18e83590a92077c1ad806d09aa0c8481b80bf002e1fec31b82df090e010413740998222017c07680170026007404c815d0626039415182a901a5039600b80ed00be043c04c880f022205740aa837d003a21ac08f8995103e25a416d815e81330064087815506ee03b402f811101be04940728098824b1e8418e801300320c7c094410f81be044402f80ed063a004c00c831f024a05e43d0810f025308ac4b3410f93860c4c07282a9027a043c0944179824a03b400b882f02de1352092c111019a017c0768017024a2354407882f05ba05743e28175090a101c456415f802e017c0768315050e21047e981bd10bd057611587fa824b037c088805f01da0c740098019063e1e8409282df02f61f1407289eb025320841018822824b08ac039835d0fb6174c811411181be0c7418f835b0222202406f806d0fe90446088801711a220c48c64119880e2022088c0cd1199037e44780cd00be03b447680df0f421cd206fc05f01da037c41a87e704563814140892281cb381412c82df0885037e066873511d9033602f80ed002e0a2c0668857112a381411587e6819b223c4728dc10ab23c340e1405f825223b403c80ed10f61b2443984d500f223b443d86c910e6017c42882750476005c43f8483090e21c441280df10c2195406684070ff9037e072807910f618b44768911002e21fc19183210cca37747c08b4d0b4a16d410e88c905a6072c388879d1fba0ffc43a862710dd033603c801710fe23b443d86c910e6120c4388487019a03244b140cd80f2209443d805f10a209d430a829f1025017e00b807910fe23b419183211e1a21ec36488730222204c08c8ddd00be21c406f8487104a03340bc87fd019e258a06fc07906420c8c00b887f02323774430823d01da3c3443d88ed0d9221cc08889c30c5a2444092882512de0bac38285a50b7216d40ba87fd043a232406f827f059a072c105412586420c8c00b807910fe04646ee80ed1e1a21ec47686c910e60444409837d06e2055406681790ffa033c23484d280bf0c84191801700f221fc08c8ddd1e1a21ec47686c910e60444409831f0906017c4aa8825019a05e43fe411980f203b4786887b11da1b24439811106fa0dc431587c8822301e400b887f01a221bc43d8831128903b603c80ed022204644398879024a0a44436855f1c11049643c87fd024a102c437412581c621b208cc11100f203b40af801710fe20c443889bf10de10043fe411181da04440d1815f003a004c0d480d4822304640768111031a2a544c18bf8823304444c1837f06e2167c5fc4111860203b414590a70222066c4d241118602044407690a71351044618080ed0516004c00e90a7174a03b418090a7045606440cd80ed002600744d181ae81db23b408c8111024a03b4364801702ba23da092c22b03562412088c11911da03b436480790032) (ReplayFast.packedGroup 6 0x167a00fc06d003e072c77a401f803e0104036c53b0031010600c805f10761574421401f803e006400980a906fe0dc418e80410b3e20ec2ae8b33166a12f2032c01301521a1c18e8b1b163a12f2020c0190026082c054401f8032004c054801f041614b452e401f8a5a263200ec17b1095005e3538e5304c6387a009c01f06e20dfc00b80130b320064556821880270c7418f801906b2007c00980790bae034a00bc183002e155400c40178306005c036801f002601e400c86fd119a077c4188118802f060c00f801300f201b437a4013802603440208019002e077c0d14013803e005c00c80cb0026007403281c106e20dfc00f80cb01aa189c2cc801701a2010403f86f305be017c0718225043e478400140e380be067c071814b17f1038e02f831f0f0e038c6fd819281ab007c065801701a2010403f86f30c6e0df41b8831d06420c7c1f08467019202fc70f86a707e6064a03fc0d10082005c065801f06fe0df41b8831d064218d430e86d700fe0f84233814f026e02fc7328e1e81a3007c06888d3119e032c14586ed1579034600f801711760c8418f80d5115640dc06840d5802e007c20188ba81a3103c406406586fa0dc406884670439005e065801f06420c7c128801903be019410e80d511a6203420388ab10620fcc262801681ab032c1288019003e0c7418f805f06b20d6c03780d5119a032c00c8321063e019410e8041098a0fcc00f831d00be0d641ad806f01aa077c08c4065803e006418e831f00be0d641ad806f01aa216400f80cb04a2006418e831f00be0d641ad806f01aa03a446680410d760c7418f83590a5a0192074c31d063e017c1ac835b00de233c06ac05f035608ac37881290aaa1f140208017118614c40e3883e8197032c06a801f01d205e40af804081d3077c00c40cb81aa007c02f8013003a1b5c02080e9043e213c0658f0d01b60aa410188688197032c0c840e98dae010444f828b05be017c074868102f905e60bc88d283230b7c14586d70621057e36e815e82fb203420588ba81ab035400f80170dde00640ef86f1130a23320bcc2c5113d035600c805f03a603540af40e384b639d206ac01f0026007406c863506fe0df4120861f1c3e19ac1538013003a4822065c05f002600740d2819f01a901de190831f047a23840af88b907fa40dc454406d8ab2006200fc05f063a004c00e831f0032064400f80cb00da23b445e89b50abe038c1ae8de5124d01b600f81910032017c10c806d02f21a1403b4179803e0644065817d02f2006402f821900de066411390a703850666065801f02fa474c1918321017e1a0a0bec019063a0c7c1ad8019003e017c03686df0339032e0cc80cb0566017c0cf8225050e0bfc189817d0619066606582b300be067c05f8199062607a425e82272182070a0ccc31f00320c7411d40d38bba0bfa065c019002600740cc81df039a18d406980cb0cee3c320e6c01f0032077c0cec1910339066600c805f063a0c7c0cc801f032201da00fc01d003e00640ef8013039a035200fc01f0dca088c15a8019063a0c7c1218aad06b5090e120837f06e212f42ce825d1641088e11184590032077c009801d1376036211dc00906b5007e00f805e844f0c8c18e8e5884470064009801d0383077c069419180320c7418f81910382098c12a8dfb03be1b442f984530325086618f89e883bf017c0e9c31d063e06620c8c01900be0c7418f8191033301b41ad41918c6e1964065897a8307239400c41818272386a0bec26904be12f203fc25f00fd05e613886fb11d90496092882b08de20a2092c47308ea2282074c05f04a601e2065c323064205e200fc1a12179006644780bf01d2032c00c801f0daa077c03c401f8196007c443401990da221c44a8019003f224447f8887063e102444090f51201006636388ed0dbe224c09287d50e061f4c3b88653003e004c00c801d1b3e22040be8a4d0302060c40a80c90ffd05f613b8279106a1ffc2b09098824b42cc092846d08de209c0cc888281d3032c02f80e902fa064416f86d30d0202fc11d8928832303a40658887112a223c37388ed0d8642fc448417d81d2017c10f884522d2080c43140e99126010407486db111d03a644980410196221c0cd89030dda223a065c88f019620d407482431122074c35d86f10dca1b644368893112a194c113819102fa088c42241d3819620d41218891017e23b40208893043221b436288951252188c0e942438dd6430a0c8c0410d76182418e83210fa61dc40c888810c4e0f8421a866e8447017c190831f044642ca113c27b00821aec31e805f06420c7c4448877044e1edc3cc87cf091e42cc422822388da0fcc045888308ea209a10cc6e506460c7c6f8805f045206ac18984d70b961a442f140cb8196224413e82230432224c02086f10db221b444a82cb0ca6010435d86090e9e0bba10cc6210431088e06588911112088c12181cd1125090e13e80410d761bc436c90c910da22543df82cb0e060bba111c0cb1122074e440819187fe103447140cb89360c8418f86eb0486010444986e11b561ffc12d8e531391017e3fa80cb00be06443f3405f83a6017a0c8c7f5063a0c7c1ac801300320d6c84b909f044505e612086250c0d01de0cd89bb0321017e3fa807711da017c36f817884471fdc4b287e884330c8c18e85910a11))) (q (ReplayFast.packedGroup 6 0x31140ad8bcc84a33da4011825107522ab408cc57f0b9a297c08c425196fa2abc08c4227833a2ab210ec19d16f907a611180c700a607a410e8227189a306c121cc47163e39ec5be4227844e023c5f68bf517ee2c7c79a8b6c84770e2c11d4227844e312458f8b7e843b014c0638223005207a41c9821d071612fc81787750ee61d543b68327078a090c04780eb17ea455c11d8bbe84870e2c624815b04762f42120c4c3095a312a11dd159190e118a0f4c1e90476314c0478bf8847b00bc1ab8330847708ec0478bed1e3a2fda11dcc4f1e3a3072113cc4f1e6a30720f4cf69205e00a43ba8755064e0f1421081e90716089c004813f0d2229ca113cb7f011e2db210ec21d18a504ee09d90e684473a0c063421d811e0bfa0f4caad03d20bfa10cc70f1e3a0d820c6c421074e060a069c6c1126d031e06380d300a63edc5be800917f1034e0698189031a034c1c9918104170024668418d81a6063404d8aad1b8635120c6c0530056008c5aa809b007e2ab46a3838906ae415c0c68e69074e155c2678d79095a2492104cfb700a507b6108808281a7014c0698fb7175237545cb40d381a6014a0f4c08f1771077e2be873e81a7034c7b48bb2818f031c004805303be031c0f481ed16f643fc3b9875f1a4e14340478b61189d07b606381df03d2014c0f682091f6e04445b842099f6e023c5bf41ed81a6077a0f4c02303ae014c069808f1baa3edc5d541e58eee1c2c01e80271e1e07920efc0c70012077a0f2c7750ee61d543af83291d4a0cfa0efc0c700a60be47db8b7683af0e3c04f807d1919031e029810903be031c79a8bf6818f075c06341df9f6e2db20eec38f18cd075e1c9813f2302255c5f9417d977e10643cb40cb865a1192029c0cb00a605f2009c0130821074e0098566839b004c30641cb8026163a0e3c0130585070e009920c8383004c5d040f7802603da0d1c0130f61067e0098dae833b004c55a419b802613ca0ccc0131e3d030600980c08327004c32d419180263f2a0c1c0130705031600980c48043004c010417d81962f520bdc42d241e39020bcc0ef1965057e1e2804106cd046600985cd07162e842a28bc080a7014c0048b6a811b004c848808d1bed034e1c991808197014c0698009013e032c873800d21f22e2a071cf7d1d55035620a849f0889034e06982091905034e029809b170903462eb8efe810718e48ed407da1ce00341d4809f0ba60794041837514bd014e06a8be500a6035403e405381aa2f940298119004603442bf85d907522d8452f851501c5034608c80d51301014e06a805317ca01f6068811901a600f45b0850d1a4e1da403e8db317c5014e06a8be501aa014c08880d08257489c5ef40d193020462029c11901aa034c06880250afe176401e839304220ea45b08b9d14be143428d8d270ec21da43b1875500fa1ddc02a8053075a078407d822f0256166c27583291c6104ae16f83a90422008c369865921821ad409282fd0cb23b6c06b81531ab6062a068c0250232034c1c980d119623fac64e40d581aa322408c40d582323754095802501a6057c64d8cb9162e0354194415f85f20462095c0d30232009455d87bd0eea1d5409585d302be04446578abb0a1a1cbc2588cb5013e08447098925090e170a0afc3930a1a057c6328b611935057e64b8caf21de0e3c3c4412b9d86078455d850d0256008c0af808f1975057e1c485d909f640fc5a383d71f6504ae3de87750eaa04ac0478c65193904ae0478cb082533d1c24c41259eb61c9208ccc8302122f52074d0fb01ab3ac479e401980260e1c775856d04220ea45b08ba1074a196c6e78f7d04d60964132842f0031034e5ed80d3192a375463c40d381a6327c06a8c79047e1d74873807d006e36ca069c0d317b5038e009857f07520e2c3088f0481a7035463c8b030046034a06acca301a231e2069c09f03c903464b5808f013e082465040cb8012261c5c640a9802602d420f407f8256433a03cd1b71d5101de2c08f19152101be04e806280db0ec4032ce430881017e35d84d480830e2c8018f40803f004c0eb81dd0041007600989f9075e1ad200cc1750e49005e1a9903a8027004c054801d002e1bac1bf8019063a0c7c1ac8371008215642cc821900f2306a00bc05f003a006400980a90306157c3218017003e229c45b840507fa2024067889a802f007431a801301520c8418f83f3002e066a02fc01d0032017c18e831f00de15941af401f803a00642ac81c2803b00641bf8371063a0c7c0368041003a007c2cc854306b1007e00e806d002602a4191831f0b9e175c291401d808200740368019002602a400f820b0df9007e0368019002602a4105801f0032077c40388c7003a010400980a90dea20c420388a280830194036401d80da004c054807f0dd21a1400e863901a1007600980a900fe1b4c03686850dd21b9c02f80cb043e007403b80410979032e00980a900fe1b4c00f88cb00da1a1c34286e90196034603b84bc8197004c02f837d063a0ddc31d8e3903d22cc40ca812480ff01b400980a900fe175c0c1407f86fe0dc42cf40798136017a03bc31d0be601da020c01306fe0c741bb8a5f1679007e00f804100db004c4c74041802602a41bf8371063a16842ce81ed0b9e175c25e85111669007e00c801301520dfc1b8801f0082019400f40418416) (q (ReplayFast.packedGroup 6 0x79602c820905262fea0dac05100b20e4c25883ad0ee61d7c0c880cd010a14b41048339155e2dc41c381b503ca2dfc10e825f16f108761c983e716c60cea0f2c05104120a4c7e38b79006e023c5898fac836b08245b641ad80b20144104849f032200245f641039e5a305a02cc059067201442968361041203345bb838b155e021408181c1043a10942118b7907e612941f38a3b089206445b88f7d065d06463d790fa8207016419c80510a5a0d8410480cd16ee0e2c557808516fe143c7b98a0d16e22de41d384211e3216047cd8523065e162c5284059819a00240288209067245e402c8053097e0ed43b9876d020615fc1d481911e322fcc564842717ea056c5df41918afe30541c581910382305c213815b1785040e0289179010a14b4104833917e62b045fd8bed0a1e28340178bf5074e108478c85811f36148c57981870bca17dc54f4059835a15fc0428209067200fc1d48f2d01423914173860302aa3dc40da802f1e32104c0f28c3b15ca10942118f2b02063df40399029050e01641a081b683cb12941e987cd076906d6028852d04120ce41ac890b182d06b6028820917f63cb45068bf482fb00245bf40cd84122a0c15740c782c23fda02ac4ff09ee2d02028c20907260ce40be80c700a201540668c3d1ffe058c5e68419169e06d2066c05500a2033419c80c702fa08240d681b59a42313a0d6c42104122c340a18c191a5e450c6268abf18a1015602880cd04121cbc622405182fa0ce406380cd036a01540d685d9064a01441c9833906b607943de41ada3ba06b20f8c0a51f5501560da817d0672031c05f820900aa089c0d684fb070e029469091151f3a2bd41078d89240d06b61048d2118a5019e21080a51a4244541d3806b1e32083c8d64055836a0334028817d0672031c14b80670bb207c41c384fb0bb2009401e820907260ce405291151f3a083c0d687770e1601540f09206835b02fc7ff914315ba310c6c48f9880cf009405f820915e230fc0528169222a0e9c03384b1041e2ca477780fb060e06b40a08002852f06d419c80c704120a5c78e8e0d17fd0a5e5868c1a81a3132c0684289884a060a0dac0cd036a0a24012820907261cbc1544289836a033419c80c7017e08241c98299052e2b9469783b3051106d60668339018e05f4104839306360ad43978c3b036a15e47ff87750f2e348c2098ebd1795089e05f8226856b0a6406682090e5e3c7460b42998412311c14bc72f0199089e5668f07183906d605f8ae51e0e3122066c17d019a08240048b7a819b089c19c80c702fa0a641048339072600a414b8b7d0bb22abc19280bf014a3c1c0b49115074e019c7ce835b041e3bbc6c48feb019a0c1c1488b77098e06d214bc20916fa08245bc8aaf017e3c1c5bf829705262dda14bc209017e2abc78380a50bb20e2c14b4299801205f2113c17d0672031c05f8209001202945b88b7d155e2dec2ec84fb1e0e2dfc14c8b770526089c0b49115074e019c107913f1ddd0a661c38339052e38847d68f9d1bf60034818429784122dfc19c8b7907ce129414b8299170107c60528a7c83d70e9c0f581f1024909f62e9827c81a313ec2ec80bf0616482c06891d31f3509f610880831e0d05f60be820900522fdc19c80c7072646d410482af04fa2fec3de82b51a5e2db215ac7bd0ee608247968bf503fa24fc3cf8bbe855f08245fc42a99fd630ea144cc4b0503050c2cb427b8d322e7213acfeb188105f61048393067209ec13a80c717f62fdc1408bf305263ffc5fa877502c605f2140c20905022db401e820905110a8e0a18abe85331a744908529126d0a5e2658685123a434c1f9842308c10a4e0fe839309620eb43b9831b21a10a06017803f06ae02843e184e1122509ee13a8339018e08245fb827b16da00f4012828117e60a268de8b0d17e90a0601e820907260c6c2588fff237a1dd43b9877717ea1e0c3af870b067a058c5df84191a4611042b9866d17f217343c7427d810a046213dc357225109e61f18b5684ef15cc0c1427584122fb2131c415093e4204806415182a22c12128c15507a50826128826306720822128c27504a2371c735809f172d09d61288269829a0a5a131ced304a3094c12840318062027c87c8d4684a7027c4f08b9884a3094c1c48c6704c609447638b9484a7098c1298cce84a3094c1288339018e3b346a2426384d2094c08482630712319c1c983391d9a014c78887770e163cf45cb42638416098a134c25304a20ce40638f371d9a3522131cec71721097e1d28eaa84a7094c556833904a60e3c767826284a7097c19c8253018e09a468a8bb284bf094c19c825e84e313bc487425384d209c4055825284e30bfc134cf370672098e8bc80c684bf031c029839322ee3c4212eca5f1e0d0956215818284a3094419c852d018e0274129c9e10005094619c852d1e6e031a121c3a7116108f62ea86aa847741b40c5842d02de3d2a113cc45188e3cd45bc4223804e438a0f4c5791a45031e02980c7044607a411380230476313460c838b15d233240e0423b844e008c08c8c1b0486306c1c28af10b0a08ec11e821c84772bc460d8585070a004c1c9831b007a00946d187090e0e002c3af8fed07c602bc2108af1078613d4745411987520462113d02f0eea1d543b9876d1ed209446268b7b00520c9c1e282270476) (ReplayFast.packedGroup 6 0xe842bf85d10422388c7038b9d17be0bac10e8c15070e00748528c04806f004c0498037007b30f48858bf2806f004c0278b7701262fcc61d83a10afe17441088b611c0e2e74286848b1e3228f460a4013806e105424f83950026024c02583a1201a1dcc3b6803d17ee14641238656807b012c2e882111fca06d470340378962013c0498013006e451402583a1010a15fc01e80c70e963c64622842b1f2a45845738169042600d407f90dd019a3adc0a0851f1c6a013423f91b31ec1031e0498013018e013c012803722422fb201ec3a1009e15fc01e874b1e3223e40fd8226807b013c05687c702aa012c5fa8bd517da47b43c28bbe806f0e842bf85d10422442c2e38e07188a122c2468f1905ed004e0638093009e079c01b8013072a127c806877b0ee61ddc380876d0e163e5c01e804f0a5a07ec2bf83a11e32089c1c380fb08da0494109821501ee061c2668c7304a903de01a857f07423c641c3841508da012c2e781031ef603dc0548021207606bc05981930bea04fc0fb859882070e84081824784f20d3a104c3e308ed04961d08246807b031c0098025024a013c049803717d9004e258857f01260e8402780c703ce00dc29681fb04122fb478c822717ea0e1c0098085228a0e94025857f07423c64296803521ba03341ef8eb7007a191c71a818708fe095631f89e4848f012c703906501da0d3c4ee850d05a1089e05687c711fa12042674209896213e201bc02500960e842bf85d10422388c01b8e070b8e0824296836320760f8c2468be1244e462c60b420985d60e1c78c848b13f242940a341f7865a050458a40c78126013c0638b7b22162db2063c093009e031c5bc8b6d00960e842bf85d10422388c70385c716d6122c25c8f1909f22dc2063c093009e2db420a849f072a012c2e882111fca381c0da879103ed024e027800b16e6024c06341df9c7e1102049c0250016308c0428093184a348402981df182212e41b2829902462f120efc00b15a20e1c1d28eea812700941ca8037184e024c7f58c10812715fc76b4037882a127c1ca82110ba233c401b900d1fca365c0ef8772809f0774027800917e1013e0ee804e80d310e4049404f84e2253c0348209009e091c0ce82271c9e30f2113c02902ee089a123c04f04120a5c13842278972097448b8364809f09c40428009009e089c5f6404f84e2253c00483a90afe013c5f6420984e202141048f2d033a2f7c113824717b1089e0178254841309c41048227129e00245fb8bf517e643ec3ab87770c0a2b0c0c34227929e00245fb822717e9013e1c390d706a63c6400b804f077603aa13dc68d057508260048bd502262fb2063c00b17dd01a600480c700d209ec1048bf300520a6625c91e506c909ee03480c704f60a5e14b894f00122fda14bc0291dca1d5c3bb800922e509ee1048069001600240148cd719b23faa034c009075215fc138806917d909c6005825f80122fba063c0c700122f52128cc330c7e30e2034c045070e01a41288f1884bb12e427c425587420d4c1a3833284a334fc1a983471efd091e0149120844f00a4092421d987a449461d41018202156c37a4125a2063b92088c4c3095a3572075c9d301d32b7c0fc825b07e903361d480e881631dd43c180ea80f7166433680ea807b173c34385b08033166c5e08eb8801701ec05f81d700f602fc2e88051043a006456c821107522d845ce851b024a014403d857f0ba2087485180190222304c1138bdd185e00245ba803d075208445ce869916c214340148ad315ae0c6c6188399082a128c82987610eca1d54066800b0e7e1e4419483270af611dc23d84f107960fac05841258d5e07ac824812484130e2c104422780f6006405f85d10afe0ea412e421d80a205c2058c76b02ae02c2104c427038107961bc82470b8d01560178105028648441ed8e8b07e6015203fc16100fd077e3b681b587520554045827b08f503a61c3857f1dba16742d085cf01d106be21984e7078200820a5c0b7016a10ca086cb19030503a60c98696803304340288339001200640748317036a027c0ef40e98012014405f81d7182630cc0748b74821b043403d8bf9092e052c001410d80a201ec0d740f38f0a2f3a03dc05100f601445f84019821a375461a8b6101e618e400c41df86ba350c1388d6e836b2df460d8c4d03ce00f45a181ad804e3e84194419f88263af20c8c38b2005056e1ee8f5e820715fc2e785c081d7127c8ec40e38b06095202cc1c1084a108c071405180a23b1c02c40cd882e077a02cc1b500120ce4081805303ca06d40288059072612c41d6877503220334042820906362fb456083a9070e03ac113819f177d03ae2bf833900a63c64209838704122b04028839309620eb43b9876d0ebe10d4042852d17ea133c075815b067611dc5df850d0d3210bc21885c107e63df42e78a7118e614bc53b410383ca06d402c839309620eb43b9876d019a08240818387075207047968e45082609445fa4103836a014402c84b1032208240d6810283cb087419c805300a201642588191041207945f683a7036a014402c839309620eb43b9875f0ef613f43ba80cd010a082418d8ac117f6089c2878f27177e0f8c216816f09323c6434c85730b59089e1c387831a4645742b983c51e323e5481341e583ca08245fa421d836a07941048f2d17e9)))) (q (q (ReplayFast.packedGroup 6 0x2c11884ab09a622d41258ed70ae640146ab83511481092e25589250d76098c17e821f140a09e408c82ab049509e61368df309fe166a131c4ab0d7604940668de11bca278c130c1bd141d05fe0bf82628407002c13086bb095613340528924825f017c097810880bf04bc02f8bf4825f017c0a3800b00be04bc0078203011e073c8a28b44840b1a448a5838b0d76118408c86a30249080e5ae81ce825f0be402f8c3100be051c005805f001e1aec00984d3025e08146248271026a267461d86990d76134c00988b5072e392c492877304f2087c50285a904061cf4509843705562a1a13cc6bb1446049412a817f1bea256a102c00f00be2f82097c00b001e017c5f086bb002630c46248397182e30ec5e58123083200245bc8027075a43bc3ba84eb0f060a5202fc00f025e0a6402f81710d76081202fc299025e003c13c817100be211a13cc12f04f20a5c15a82c50af20e7434e8319095e0afc62f42c5801630da14bc279025e003c14c81710d76002c257829705871a7426a8270857f10740ab82f0856b04bc14c8171165e073a14cc12f02e2255c097829917e10aa60058ce48533003c35d84d304f212bc097800b04e21a744ab8c3684e31aec1388a8905da37ac85a85ff0ece08ba13cc00f025e05c44ab8bdc84eb302c3588663030505f621d8182825f09d40978e8302f9081626a820482fb002c5fd8395095601441d8819f17dd04be13a8e83001e09d40be8279025e1aec005829884f3002c13c8be685331a7426a84ab0d760a620bec00b001e1aec26a82a8825f002c0be8027025e3032102c38b040909d6255800f0d76002c26982a904ea04fc15a895717f509d625586bb056a09d2154c4ab0d760aa45f68cd3071e1a741188a88855312ac35d82b50552307215ac69d053109d613a84ab0552303213ac27512ae05f213ac3950956009c13a82a9813e24920cfc3a300961a741ca84ab033d09e634e83950956014c02583a30762067e3b9820907ca1db4103850d1c0e11f41a7412fa3fe32da03cc4d5108d003e0058079001e051c249826117e9003e03c82a9001e051c35d812f19c1003e1548079056a003c0058c49187612dc911819f04f104be0978161014a0c0488242b5801e305a154c07905523cdc61842a980f2051c03c800b092630ec5e59223182e312425b841904f30c648df407985520afc03c82a9001609840b8407985520afc1548279056a0c640b880a5073a124c7fd8c2f040e15e420a8078857f3cdc5f842b582e2124c60942af814a44fc3e042a98d76002c15486b7233637ac85a809102ce381c2d1835b14aa295c3658a1e855309e4255869d15120ad415482ae856b12ac02583a320ca081c1da82098746012c255839d0d3a1dec3b983e509fa1db42868ea9069e0dac10442af86b62962048c0a101210aa6050893681231adc85a816701210a661388a8905da37ac2d185fe852f002c5a981ce84f309e40058f37181909e6005827909262fea13cc6bb001602941808ffb216a029411b86bb0206370448942719512466c51142618d761a448518149060245346058f0d1589097654489b908ea29d212ac0cd04aa1b3c3638aa684ab033451786c31455092e1018a128493387426680cc818f031c0c142478d6e1ac412b85ed0c9108fe1b7837a8477249449986c3126d08e68a28f0083cb0e040f242278736164a0e7c2bf039d08761d3823a83a309840e84215817e0f420e7c14f039d084e25f8b2283a309ac0e841f789620d920f7c4cd1c3a24920ebc44700a507160a3894102e107062f785fb0d2d06d65218a1d0d8a092a0d7c169238103be61284ab1841004e00980ef035e12ec6534119950a04645434013802607bc65541af895e128465240ef898603bc2558cac835b127c625419d850a1bd2021c043095a460a0bcc933126e1af449a412595122a1c3608a2281a72424069893482331af45444103921224cc362893681f724d449986cb121103de2b78a2715161b0451240cd95122a143628a22802735840bc400b8016255c0098170818f19a415040138016255c00940b181624032009c013027d013e25c8b88802702140eb800a80230bac7e6400b8022002c61080130022442c5f8403d8d761332009c01300222fc200ec04b14a63c2c0564013802600446098387007a004c0088c13070e00441d0857f0ba2012c1088d97173a0bac00e90a502e101360258e22802700440098bf1068605c2009c01117e200440278b75186608fc3a987130eb61cac0f384ef185e174456c8ad500520e840258b610422388c6cb8521173a2f740aa82eb035a00140e2905b04922f1c0b78e9902e20bf409a804c8023013c005801300222dca02cc0ad00d1004e0098085023200440058013184e031c6088ad1071602140278058818f08fc3ab8777033a30943028ac318590046009808502320334009838b0382108c212804f010a031c8a283a10afe2fb47be85711d26113428f9031002213a2066c0cd072a004c042804f018e301c5fb40cd8026021402780c7033a2fd2063c3a10afe174452f82390716012c5b08211221600f40e08e230a3e381c5ce842303323c1417584ff02ea03d417b403d8ba20e8401e40938d0e1be2026d10f058100f610881c11c0e122c5ce4037891a0d3a009c013012600f4009852d006e024c5f9846d0096) (q (ReplayFast.packedGroup 6 0x4fc5f88063814e018a04ac0a1012904160288c2281d7030c01040e7870e34fc27b810515be03ac1cf8a7b1c590246087800b01ce0242087caad19a1032e0658fe6805b00b4007410b8042040e30081ba81cf028401f83a305ce294c73787808123003c01691b880e712dc0d6402d807e02840168105212d01562f3800b0bc9003e073800f1e6a042c01780550d7617dc00580a1007e3cb4048823b02f2040c348893103523cc4039410b80aa1aec0508f2d03dd003e07380551e5a003a073c8df0226039a069cf7317ed0156796805481970f14876405580362ac400d800b021603ac00d8bf10216043c04280cb15ca0152065c435010a01446168ad1034a1a1425280d3019629020cacbf717f62fd45068bee821f2fc408780511849043e00d810b032a04140058bf12446021479a810f029a01445688c23094a105457d87750ef61dcc3c18701014244a474481e1040207240e583df07ae3c9403d41cba1ba13ac29e83ff080e254a03dc387078a0cb403d41c9914a29e47e885a70e7905360288c2a821f313c6138293187903ae08283871e6a0d4c86b8d3f15be01141eb84f714f60d34601826b01d5042e00d800b029a061c0858bf117f62b04087828117e5043e5fa810b021e0a4c5f7414d8036002c5f88bed17ee2fec5fa84a51c15043e01f80a106aa45140fa401b99ea061c6718bf9029a043c46f805119b6386400d41a199ea2fe4741810f99c60534641839519da237c8b58b9700a2336c07e8fff0eee1c2c0878f9719f5053676688de81cf338c0288cda80370e8c025822d0066371c0a683db1d1625641a78eb509ba140c7b78629071a035c00d80db206a039c8b68d930341071e0288bee812b0c145b381610f0200fc0a08603075207e404a824d20d60adc33c90ae838318e41a641bd8752012c28c8e07069e170c17591648357033c16040a38732028a0d3c3a10f6504761de83bf0239069661684cb184504ae256812a832f37b48d580da81d30d4c022802f16020dbc1a48e2d1bda007c07483b9032e4182074c95501d1068637a85bf1c0d065e2f88ccc832b0fe412d8ae082ff274c830415d87ba0f540e5402b80560d5404d8244821f0e8c1a8804b0696145c019894681c304bc0708f1d0d76387400586bb025e03841029113021e05740978f1d01c1057635d8e1d007a0384097800b0d760814889800b1aca3b5c2b9800b1e6a2ec405e8c931aa1038600580fb01c1043e01e82a881c3002c070803d19c903860978dd50016038407dc69d094e0a52070c03d0589034e1c39051226d00f609780d3053200f2069c00b0d76034c6f5812f007a043c00584ab15121a740bf403d81c21aec26a80e100161aec0698deb007a1a7449b81a712c20ad4266403d81f6038400586bb01a6043c01e868b0c8e3ab467e40fb814203840cb805100161aec069810f099a1a2c225864703f6337470383a3038e074c67e85bb1325038600586bb01a637ac087812f01c204fc0198e1b0566098a070c00b0956249435d80d31bd6043c07080ad027e1aec346864704aa0ac450781bd13c60a1c0ae81f881c3002c25589250d76034c6f5812f01c21a2c3238255032a430412e8ded2039038600584ab021e034c35d8deb00a2249414a869b0d3a03ec34f862f0382028435d90bb150a09540ca81a5126207fc4dc895b0a4a278c070827f150214cc0e4851316ca3bca07dc6bb0d1a191c542825505660ac41558195034a26745078a131372256c139860f053d034e09780d309f6166a069c00b095603ec34e8295021e014411286bb09aa04bc1c386bb001600f415f81ab0d6e302c8cd86b104ca095c2cc80d30cc63bdc0d0827508d207e41d1832d139a346207dc4ab0d76002c101823f09a9034e35d80fb048e034a11fc00b025e12ac112820300a20e1c35d803d047e06ac13a83a31a390896255812f0d76002c112824b09aa1aec5438295052e1af41368a84849704bc25580850016080c11f81ab0c6e280a112c4ab0d76002c266820283572b140d5817884071aec5438295052e1af46c88a8482ff01446498cdc821f12ac09786bb0016080c125810f09f6081426a8a890d3a166c78e84fb010a0e1c35d8def02fe095411d82251f623c8c6068623207d05fe35d8def09f602141c386350c323c8a087c24b09561aec005810f0d3a135414a410f8496080c35d800b04e237ac26a84ab124a043c0bf868b0d76191a087c4ab124a1aec087817f84aa08944f190c104c1043e3368df3021e0a44511895b192205fc6964271801604bc12584ab0d76135435d8295052e1a6408c828b04f109b6396826d09fe44da125c4ab025e1aec005824b0d3a09c41028a8905333c7401e427184961a742558270847f04bc1c386bb0016399c6ca8c691c12191c2fb9029047e0cbc12d82590be200341b083f506da0d3a14ac6bb1512466c6f5829484e31aec0058271053237ac49b81a712c200f415ac68b08a6191c537840d154d0a660058271025e0e1c35d82b5057e0a648cd86b101f6198c0d083db08d10afe1238e6718d224dc0d0897e856b002c01e8270853324dc0d58ac4852f1aec0928295848e17fa125c00b025e080c77e8c0c846307447774205981637ac3c7420389561aec00582030586080c09783870d76002c11884ab04961354102424b80a2080c09783870d76) (ReplayFast.packedGroup 6 0x15e426d8d2280cb10d417d8077078a104c7ca911b0cda01946ce408181fa2f9202dc0bf000e03fc1cb85a5035210d4267892f0746012c01a819500b602040aa80b320760d3c1a883ad0a0a1dd40108715015e2f9482d8bce816703d46f6817507ea00841328102810310d449784cf032a016c01a83a300964514703820d041e087c040903b069e0d447f083ad0a0a17ec3ba8021054a1e0c059826f049a0adc15c81210cda035462340819c0e083421a8195006a0e8c0258ded004202043b7825b009600d46f680211c0e08341d1821b0b5e14140dd8b390bde1934338405b8746012c09a80a9034a433c02d85af1c0e086c77c829b04b609ac7bd821f1f262ce455585ef06a2193477d8993019a361a0cac0350746012c1c38c93117e06b40d7818b831605d413284e7004237b40ca834e835f0e8c02591450b5e381c10684e7004202dc6f69205164e0d3a0d6d145026a06946e985af1efe2f020d4c0bf000e03fc2d281a38746012c17387c7006a45b401081a500d203d40d141a5826a0692086c2b7050606da07fd0d90f8210d42d28115014a294c025914104b2096c1d1804b228a050412680ff0216035c81d834f06560d447f085bb0219042e01a8ded02160fd20d2c16b00b70e8c025805b0152051c0d1d03b069e0d4428241958a4a0db458c8f18818f0e8c02585a5125e133c474808b12f2062c0ba826505d626842d580c71335062e13580f501b30d3c063c52506da043203dc2a10cce031a039c03519f201cc06c807b000610d474a83a3228a0e5c17d8077078a104c1ec4077870e038c17d80771d6d01ee21a8e9502a600d41d1804b0b4a24bc267807b11d2205c0108ded069e062c045916d12f20994175852506da268458c8f190b524014623418b8b5e26720a3c03512b20f5c1fa40d9806a01cc2d280d9024233e408bc05b016a012c054803507461414838834f12b20cac1eb83f504ce05ac0d1811681b3012c0548081009602a406c812f82de062c70385fb1f25036602580a90b4a0e8c03980b50126000c0e283c5017b00d486e8b3916422c9406c409384b609643b7408186a23dec555407b886a133c49780350746012c282834f12b2065c1e280cf128224e407e8be080e702943e381550f820c1c86c83970b4a10d401a810700e604840a381b7093e105426680031382176c7ff88bf0eea1dcc3c1876d11ba1fcc7c184790ae6100403d891880e700d43e0825904b6029452990d90746012c00189c10ede071401083c51bda43746c6834e80df0f5c2144007817e04bc0478ecd025e01bc04080731626023c2bc8007222a081c7478c08800f15e418d84350126001c8028e2480e7023c1808b130af201cc1d38169222a2664103820f1d1e2ba488640738af201cc049c0bd188901ce0038227093601cc34c85db012502060408c4c825f37540378c29184e04bc02980ab81fa02aa097cc0115f60d843b984b1025e0c040528ad102f104be21a8c251ed6223444285db099901be097808f1d9a01bc589808f0b4a06541c385d909f606941d3816920ce44547ce80e3001a083c5498dfb178205a41d383f70932132435941a5828e07f405e419589622c4c047831b072e15e405e8c47222a083c0ca91bb179d06560b49067002a3e741d3842d15c636146ad85fd035d01be589808f0b4a10d4180806f032a176427d87950b362f048fd9153227e376c6d582310e76092457c41959626023c18d8195188e1054051c1fd01450656578830102f30e9c0b491151332083c886412f872e04bc0ca81791baa30a456885d909f643741e283d707be075c792866d0f1d06560978efd180104be1848c2915a2298a040c4b1000d00960028025025e02040ca40eb8242048c02d8bd081030e8c8a280bf034a020407583871baa3124071818b17a2106409182fb078a391c6db8779232503ae6ea8c52810302046ea8095189d02061a880811926314a040caab00960e24019809f208a02047bd80ea834b37545f3418b82de062c8368f651c0d0656097800500a23754615412f825e00120bcc1210e463002097c2110016009409787d10096439c5f28c4d1c0e05540f38095188e05bc5e781230425025681580950eed04be00580511baa30a2074c051001630a2012c0bf004a03a476680a514a6083402591410f82412c8a2843518a6303407f8141049a197c585914c821f176415740e980a23bf461540259c1e05840aa80a51a4241dc0058ecd18522f3c0128c46800b094c00240ab99963672053c0ab13c1009620c849f1dc1001605f8005014d001e8988dad20b900161cb8b71004a2b1c5658051182203a408784b11ffe1dd43bb870b21b22f6407e8fbb00020014003803b0072078c0978bc320da2ffa097c7150f06048c82d915d1a463b9c82f83cf078e15d42bb85e8821f2ffc0288c11086a306c2ec812f055e307c181868701f2133c37e85590a822aaa074c05118222dc460c8d9d0ee61ddc3858db31f2e001c07380fd17b1039e052811520962f0c60b80c58af244d2053c0a1183900de2e98519006e170a050c00b1835025638588da8123029408a90af14a5018e3348182805b0e9c01f838f01363e2c7368b05042e39bc74481d50189003e0168f2d0122003c074800b01cd003e048813f0142018c007800b0329003e00785e100aa025409f40a18122))) (q (q (ReplayFast.packedGroup 6 0x13fc27b83e91cc6066409b814301ba0fbc02c405d9c3202fc03f804b07462b9c2108fd90b760d3c1f691451f3601747928af30d1617942cd407f80960e8c2108fd915ce16ec1a783db1d162c3426f80ad00fe1f1a03ac00500062fca027c5e119f6006c31f81e70d7617dc4f840218292395a001c005000600845d38c890042000c5b8404380e20d8c059903a806302a48fc4021800a000c010803100a208645d7403180a22eb2010cdd50006013c05f8003000a2ddc01883db155e2df41d182fb004100c6745870f02862c3401883a3228a0fa2018c14317722ed43e080a5201e041c0cf921b1775000e00180051baa322401840338b8605ac1fa8dbb077201d40464003806600140508043000603a2039c07315a1000e02680bf0006002c3e88c4d01023e5c3858777235d000e8a2800b01ca000a021c05118461f4461e804300ca2f7a021c04d1a42010a019c005017e00cc04940b387160e8c21081830b0216ec703815b013902be1b180b281530e8c025819b07da46a481d409580aa1be2049cc15183a024c0478c11183602a40578c1917b2025460b40af87160e8c2108071030616ec1b68e0717b238cc1b18b2501fa14e2054cc1b0bb22b340e78bfe812730740498c1918360e2c05480ae81671f04555903b04b6096478a40a9874e108413b80a8815f305c052839706c61294807872f0ee630443b680e706d2422a054d0d900d6304434c822681272ffc0548c170e5e024c60840a982920c0426381f08127307486c8c17201e067c60f809189960c2c2ee804b21b21f048a086451df5019e2ec81ce807b176426585970616474a019c00500660414048803d00a6014425f80fd1e3a3354613403d80a2385c06885d900ce30b401e8c248123014461440738e5e2b92021cc230e5e30ea019c005008602fc0548e19006601cc0548021a28a0e8c025803507b63a2c50184ff09ee066405b8021012602f2039d145074602fc03987c0810f12946224073870a00d41ed8e8b0286041c90881cd1ef900ce05f808718a6311c1d1804b014a1f0408a87c704b609641838bcf00e615e420e8033069e1144292869d0bf6315404884cb0006052408640a99c3245141d184211fb202a41d1858881533e6c17d409d88420fb424281990d161182043cbe5189a02048478f9680ff10841c2848508c23dbc745407381da138a032c4bf01fa3352021c0bf187e01cc6498c3d03ce0194021903317bd019603983a300961f0408a806480e743645ef84bf01fa324c66a8c3c80c318ec0e040559df2432c34382bc808704ac61d4033894a311a003c4a51c4900160028007038e014409f895719b500660cf8e4a800f001c0028019027e255c46f4019800e00145f64007800a0064003801f80162fe200ecbfb033e2fd2003c00706a22aac025801d071200cc8228f7b0042030c043401d800e324c5fc4007800e006601983890bf204fa003c019003a001c1d1804b015a1f1c03780430bc22494347801e80871f1c1d1804b228a10d405f807701da007e630834e803b10d400c80430746133c00f8389003a178400d86bb04ea01546c890bb0249015600d86bb099e092408c83130566125a00ec435003a006400f80bf00660e241d1804b00e602bc0308f1904ca015458c88d880e70e8c025818b1c0d01566f684e70041007e00c801f027d007600c804b003a47b487280ac800f10d4003401d8342007400c805480c33e1c1d1804b228a085c12c81db00e5015601981810266045a00fc0ad0345007602583a3003202b4173801d009602a40ea8216803302fc00c8033013a413403f401980322fe400f813f00960e8c1c380e30eb2451421a80bf00de0bec03b805d078a0e0420990af00aa19b4343806103bd01560a085990bca418c26482bb019e06c200fc13f086a0e8c02580b3017e00d403f81410746012c8a28e07127641940b2818f02ce019470a80b5069e007c05b80c71e32052c2f6867d0cc6193437b80550492061a063c5831e4a0a94127827a816b00d46f682f507e902ce7c380af1e322c647f09219069d02be01a85810b760d3c6f68f93004101fe1d1804b228a294c3e382e702ca4004630825900e70d3c6f681c280330e8c0258f0b00fe02a40ea82e0800f12e43a64005800a001c00c8dd500db01445b94019800a37540038019009f002c5be4019800a001c00c80bf16fe0e8c8a28397009e12c45be806f086a01dc17d805d0826446c1e2866d00d9013e0278073086a06545be404f80e6013c5bf84b1086a3a541d1914516fa0e5c21a807705f6104c662404f80e62e8c5c1804f086a3a540a98b7d072e10d41c38c93099e205c06383ad0b5e11c43ba4019817e0014003807300320e8c0258435006a04d414e80a920da013c7bd8aab069e0d440a384cf034a065c4ac82670b5e086c86782a7050a0cb435c8993019a3bec5db4019809602a40978073086a000c02580a9016a0e8c6498505022e0d3c049801902d60fd41eb80bc80330e1c1d191450b5e381c107807b00323dfc8a8409399260e8c025809280e71f0408a90d90746012c21a8b7d00cb00d44e0825904b60e1c08580d880b7429407c84ff1e49009634385db033a0b02003c0051baa00140128007017e016c03940638cce018a02dc4b1000e016c83680bf01fe0e8c8a28065072e2f945e78fff0eea) (ReplayFast.packedGroup 6 0x2c0008033005a0e3c58281211c1633ac6608cf2803b0074019c0310032034a018c01900062fb401181dd0001007e0008019001e3204000800f1ee6007a017c02900a2008c0058feb1aad008e0008aad0006082c000401f800600040048c76803b39ac000400380a2000c0008019001600741168bf8803b0624614401b875205bc0948490802f00640e3400380a2000401780170006026c87c40038002000c12f4017800600040048cda800b00dc2664003800600041a9802f000a006c00b8001045a2f92002c00300020d4c017800500373cd445f4005800200141168c52800b000c00c8001045a001400d8c468007000c0008353008a0e7c1a483ed002e008c030838701c608ca001c00100062fe400cc0090001005e0898000800b00041a98aab002e01142f0854b0a7e05fc717400386a601141cf8e2d0e62411474f8e2f1f1a0302000c005003a41ec028800116e600cc00e80050002007c0018b7d16f22dac0058b7f155e00645c085db039d000e00f8033003a0014000800316fa133c5b58b77079a2de40058b7f003202c44a08b810cda048418185db0129007e00e80050002000c05f801f16fa0c948a280310085007e0008003003a2df4836800b16fe2ddc258801f16d100ce00e8005014e00cc000806c806f015434385db020203e2019c01d000a029c002804d00022df40028003017e0c9486c810f015d007e18c8397075a07a43ba401d800a2e640008b6e800b000c17f813f12ae2db4000c00100060bfc019800100a22fbc0008037003e02b4002800b030e2fec005801c800b294c02583a3228a00dc0058005000202fc34280391f0e01a201cc38b084e04dc0be9158803f00040058bfb0002002c01b801f000a000c0138039030e007600e91428073132c34280ca806f00147418001006e02b4002800b00a202fc5f7842107160e9c0c18581228a1f1c0258c6102b602741a74037800a0004706813e800b000400182ff000a00ce0008108803f0e5c1ca8cf6800b001400580010006009c003cbf3025a2fea002c00105fe000a000c005191200140018027017e001c0058001003e01440198743006e04441d687750ee61d543b68327078a0144088800b0e8630946158c2d0d3a467c5e28191180100de005874300a20c642ed8c251856088c815857909d61dcc89982e3178900ce1d1801f02ee00041c5800b064a488c01b8033048209d426884d506c600f45558a41045208ac2a389c7148606d429a8c5080670004019801e806f002c91183250632176402f80330482312c62b83ad044615e43b984eb22660b8c5e940338016488c01384bf075a1dd43aa832909d61e8a00fc00b00660534000803300a6002c18c83250e86007c01b80270f3e01cc01c8327078a00ec24d83ab0ee61d7c02e8065226203145e240658e5e309a02ec7ad188900ee0a180a51fe61eac77840398ea61d5c3af87770756021c89880ef185900de05285db0d0a132c18586fd0996050c87690992435007e2ec805f003e2be4033846a80670004019800b064a02bc5f38f7317c500ce00083250bb2017c01985d9055e2fa2019c00b2446009c18c809117c22f9c2528579075a1dd43b98755226a057c1934001806e01440058c2b00023dcc613400180660144005803718560e5c0bb838b074e10840c18581004e0c942ec835b01fa40b43ba87770eaa1c2c194800109d607842b58949164a14aa01bc325228a010c05485d9228a0e2c1d384210306056c2148ab8806710841c5800b0066014c0528e2100d6131c0278f9d1bf611841078af31bb500ce192914521b2010c05491f917ad001e0288c29017e000c0028007006e311c1118b43188e05dc21a803318a6088c276802720561dd43aa83270c2e1df439487770e161dcc3b684ad072a2bbc57581770632020480c8001079200ec01c81e3013217a438d872702b21a840c2919f024d00ce025821120ee174c0d385191c0e38dc01981bc806f00dc02e80511ab212a46af405d806e014c18c827d0f3e311c6148bcf18a610740514037806e0c9402e8be4806f311c5f280a5009a02445298c5318aa081c01b405d809a02ba01bc2090c09001e0288c2900ba000c192800718a600dc03891a31899001e0bb8027072e0204003902c80bb00145f28421014a38840b490d9098e1cec0a1804f1f3a3eb407881b31bf600340ec80da809f029488a403d86c61354486401f828600f2002c253000600140058027009e007c88e8c46809f0144108800b1a42007c6148be51c0e05540b780f2806f0ea4108804b006e381a00fc00b187d00160018027000a007c1c88be7009e009c02cc0eb03ed007e001800500a2009c00f8c2b21b2013e9118fea803f000c1c88005988200145ef8397004e40b407e80078eea1ddc3aa870b065206fc0004005872e0144611831902ee43642bc80050ee6001c1d6400597be436408a8c3b1eda2f22001c003003e00145ca804f04d22e5a027c00316da007e001801f19a2000c084800317da007e00f8e830006013c002801f1d9a31f40288cd70fa20194675404f803e19ec00f8003000a33bc02c8ce9009e33ac2528cd501fa3b3463e4059809e33ac0288cd7209a02ac63e404f80a2335c5cf8cec8037006400d401f8006007c03a8003038e017470c81fb228a0e8c02580bf006a1c3c1ed8e8b009e)) (q (ReplayFast.packedGroup 6 0xcc00683a90026008c0248a31157a095c8e5807b1ead0116009813b00460172019c00d0422174c04183a90026008c05f804500a602842c383450b86146c02b82d905420bf401940579eae004a029c00d0422174c1d480130046013e1ba85c70e723d5a024c02309a901162e9802309aa17fc02286cd0d9228aa022ca2d0d9e2a92009c00d000201240098023017e0ea410885d30106011c0f280450b86146c0278023017e3a6413782f305b2454408d40458422174c0418023068a0114027c2fd00d9012605f807d0001007e047801e808b198405f83a91d4e1ab428d80328027008c00984d3017e002400083a90422174c0418047009201147ef895a808b0004005801d01fa0112024c0bf0002174c10880830752011c00580230026134c00480490046002c02640498bfe09540538fcd0cb20fd481a86930c462542011c023009200fc0004049817e008c00085d50422020c1d48047009e00342678009013e439c8418e130c0601247b8816d00a600ca011c0231d06019a011c04f0bb6008c02ac1cf00d9014e6c4828d051e0512027c0a502c20c2c70780010262132c0d94049809202248f3404784b6099c0b58724807705ac05c40339d321c92011c023011e07b402c401b8046023c02c4015855a3c0a006c42d02de0e9c00c8009224600ec00a800d0096011c08f80010422006c7298dfb0bfa014c1b080330ba60154172804e80ab171c2e183750a860cda029d1230076011c0258019085a000400d8e530c0217c40b782111c2601240298527047a135c323806100ba1e940074053a24600042e9803b008e012c00c842d0036394c2fe816f0422005408f804f053601b2027c16f085a047c1d38e3b037207ac04d82a08077090c108800080670024025835a804b018c1524021832636d200cc05500a600ec79683a70032013c21084c71c423f641c286610d66099c87b800d0096394c6fd8331066e1184010836109f608d200cc03b000201540b483a71ca2388400c8033004a005a019c05500a600ec02590d921ee0bfc359838b00650096029803b074e02947ce8ebb0049015601d806b0001014e0368169007600040a48689060a405c0d590ac809f00ec000403f8016019a01dcd210016010a01bc2b900d900d62538450804b1acc0b9802480670e9c071402f92ae01b2013cfc30d7200961748096803b009400e806d20f60192011d145004500960128e6b0002009c0058aad20fd009e0138001001600240c48bf8804f01b41c28151004900161d3842103063ee424c84c50b7a001435940258012005a002c42b0cc2060a000c0ab0002094c01f40018156094c000400380ea023c02940018156019c002802d07460004002800900c201a403284b501fa009c267803d00da10541ce8135053a15e40198fc3005e0e1c649802500ba01fc6398002805f00bc00c40338b5e47cc04983730702429402e4027801201948a283a3017e10b403b8019043a0f340139194805f0c648508c64805b01a404780288003001405f800900020e9c0308069000e019402f84b5013203f4047841900523e9400c8387192601dc17d806f005a01b402d807f18e6267c064895c805b02fc3bf858c80030014004800100c201a4032805f007a12d404c8fa501fa055c04780190052324c04e800e805700ec019805700550016033806d02820c040028035014a02fc003802d074e013c0b4809101be083c777402d817e001c5318069070e00dc01e8055093a0212002c06700da050418080a5005a05840b18005036500b603680190012019418c8c650ea61d5c016841900d215e45fe8741007a0e6c056402d8602029405f802f00e22ff40bc802c815b436401440ab808601b44ab8016815319fc8aa40a78be20fc2051c9e31b8a2a12050c427030502760f3870c813705ec11740998246017a04ac5a501f50096181802481032764040409388da0382048c25903a1023621780ba810f165410a40038d3a000a042c05d00fe31cc042405b870e016a042c4cd1db102066f28e6701ad0006000912e80ff00041284075800235ca039c0011ae101c60008afc80db00040b84069800230da033c001186901960008b7480c300045ee405f80022f1a02ec001187101660008b5280a700046a74051800235a2026c0011ae901160008ca880870004671403f800230ba01ec001186100ee0008ca6806700046b54031800235da017c00118dd00b60008c6c805700046a6402980023082011c001167d007e0008d52803b00045c940198002304a00bc00117e1003e0008c32800f000456c400384ea2a32000c017000e0064011800b00020144001801d0056310400792232301003e00080230016001c00c801d0056003c0288003002e31040148058803b014400180010012005c0038023001630ac0168751005d000e00380190046002c0018001183a00ac6a04017800e008c005800100120072003c0230002077400b803100020024011800b0052001a00bc0011cd60004004800f003e12fc01f8397003202145608bf5002e0d541d187bb15560f8c28e87b522ce0eb48c38bbe803f008c1d3838b0842060c2c08001001200640428ac1002e1eec1f681991e86053c09f400f80020024007801900a600ac5ea4019803200040048023001607745fd401d9cd62fea00cc01f0032007425f80310046) (ReplayFast.packedGroup 5 0x1802f0002010a001c0170003094c033800b0002001c1bc801d005e0024014800300be001400c803d083a0034151805c800f00bc00480290716000c02f8005003200f420e80a500160074006805d06162d4401386a9000d003601e800b03e601a2004c38b000600bc02f8005003200f420e800b00d2029405f83a300961f048a083070af2001c5a8805d0d3a00d2003c6b90cc20a22002c02f000a017400580010bb6001c02a4005801600bc01680610006017c00380690012001401e800d095e0e7434e85d9233e1e4c27e904100da143455580010a6e0d8a002c00b005e001c00080050bb20152002c00502e6002c35d802f005a0e8c000838b01c61acc0c685810006009403084c10012007407e84210096001c007807f0022006c04380371bca03dc3cd834f06da29ec59281e712790046017800b0d7601fc03084c10012007407e800107160634002802d00220db412c8b251c12257a008c02f00fe003c02583a3003a0d3c24281e70145001635d800b005e00b41d18007017e381c2d787c7041e087c00680010716063400280e30b020fb43598ab903363654010400d8d760032001c06d0006004404f90e7027241ca008c03f0005003601e84d50125000e0018023000204f4006801102c2004c2ef803300a21354253809500e618fc0408a84802700440b08001001a008c03c40118002109c8f94003817e000c13e80010f3e000e00880150026176400140138022005400f80130046003426a802b1d06024c033401f8046007c0184021958a095422b80208067008c026401b844208ac529401580960e8c008801b0026008c05f800d09aa3a0c00a834f0a2e00cc01d803900cd00ee00d80bf08be116c0ae4033801a008c26a801b017e0234054806c802b004c74180150bb2019a00ac00d1bda0e8c008801b002602fc019820f0082011401d83f51b1200540458047023a45a411b4047826e004a00ac427002a047a01dc42702d600ec00ac0151bb101066f684271dda05ac01d8dd9027a117403d4033801a0e8c008801b002602fc0238e0707ea3bb40b68d890066147411c804100920112020c041002501262fe85f10046412434a40338022006c05f83a3008e381c0b68d890c0217c4009842715560d44019804503a61422022c023001a13548e240338be2008c2b4864b051608ba008c0131eae01142e982110046004c213800d0066004409d916909aa095402e40458ba608441d480230026109c00680330022171c2c383750b86002c30c854f0d2a04f459d822e80231ce40088e7c8067003410885d30752004c011804f008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25266 : (runProg 6 (evenMask 217) (s25266,get4 s25266 0) p25266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h56 h71 h74 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s25266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u82 82),(R Z5562 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u44 Z2227 44),(R (R Z6983 u6 6) u30 30),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z295 u69 69),(R Z4556 u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5843 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2412,(R Z7430 u24 24),Z2412,Z2412⟩,Z3195⟩,⟨⟨(R u74 Z593 74),(R Z4796 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1646,Z6310,Z1646,Z1646⟩,⟨Z2588,(R (R Z7685 u24 24) u54 54),Z2588,Z2588⟩,Z3326⟩,⟨⟨Z793,(R Z5150 u36 36),Z793,Z793⟩,⟨(R u101 Z1901 101),(R Z6730 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),(R Z7843 u54 54),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3742⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1236,(R Z5716 u36 36),Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R (R Z7001 u6 6) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z384 71),Z4624,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1495 u85 85),(R Z5864 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,(R Z7458 u54 54),Z2438,Z2438⟩,Z3231⟩,⟨⟨Z671,(R (R Z4879 u8 8) u56 56),Z671,Z671⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6504 u30 30) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,(R (R Z7706 u30 30) u104 104),Z2639,Z2639⟩,Z3465⟩,⟨⟨Z818,Z5177,Z818,Z818⟩,⟨(R u101 Z1996 101),(R (R Z6836 u30 30) u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2804 u86 86),Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4312,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5770 u36 36) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),(R Z7025 u6 6),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3074⟩,⟨⟨(R u74 Z489 74),(R Z4680 u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1552 u86 86),(R (R Z6056 u6 6) u24 24),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u44 Z2454 44),(R (R (R Z7635 u24 24) u30 30) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩,⟨⟨(R u74 Z709 74),Z4984,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1799,Z6578,Z1799,Z1799⟩,⟨Z2675,Z7739,Z2675,Z2675⟩,Z3578⟩,⟨⟨(R u18 Z898 18),(R Z5309 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u121 Z2109 121),(R (R Z6921 u6 6) u30 30),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2853,Z3866⟩⟩,⟨⟨⟨Z176,Z4472,Z176,Z176⟩,⟨(R u91 Z1384 91),Z5796,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R (R Z7340 u24 24) u54 54),Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z518 27),(R Z4754 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1590 91),(R Z6082 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R (R Z7662 u24 24) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3302⟩,⟨⟨(R u71 Z752 71),(R Z5053 u56 56),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6690 u54 54),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2691,(R Z7803 u104 104),Z2691,Z2691⟩,Z3644⟩,⟨⟨Z989,Z5398,Z989,Z989⟩,⟨(R Z2164 u108 108),(R Z6941 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R Z2908 u104 104),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1163 21),(R Z5581 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2235 44),(R (R Z6988 u6 6) u30 30),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R Z4568 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1426 91),(R Z5849 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z7435 u30 30),Z2421,Z2421⟩,Z3200⟩,⟨⟨(R u74 Z605 74),(R (R Z4855 u8 8) u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1650,(R Z6338 u54 54),Z1650,Z1650⟩,⟨(R Z2592 u82 82),(R (R Z7689 u30 30) u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3352⟩,⟨⟨(R Z803 u8 8),(R Z5155 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1938 101),Z6788,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2748 u85 85),Z3749⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4224,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1246,Z5737,Z1246,Z1246⟩,⟨(R u101 Z2313 101),(R (R Z7006 u6 6) u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z391,Z4640,Z391,Z391⟩,⟨Z1529,(R Z5871 u56 56),Z1529,Z1529⟩,⟨(R u44 Z2442 44),(R (R Z7465 u54 54) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3241⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u30 30),(R Z4887 u8 8),(R (R (R Z697 u6 6) u10 10) u30 30),(R (R (R Z697 u6 6) u10 10) u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6524 u30 30) u54 54),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2645,(R Z7718 u30 30),Z2645,Z2645⟩,Z3475⟩,⟨⟨Z822,(R Z5188 u56 56),Z822,Z822⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6845 u54 54),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2821,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1307,(R Z5774 u36 36),Z1307,Z1307⟩,⟨Z2356,(R Z7029 u6 6),Z2356,Z2356⟩,Z3100⟩,⟨⟨(R u74 Z498 74),Z4704,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1559 27),(R Z6062 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R (R (R Z7640 u24 24) u30 30) u54 54),Z2471,Z2471⟩,Z3276⟩,⟨⟨Z713,(R (R Z5017 u36 36) u56 56),Z713,Z713⟩,⟨Z1813,Z6594,Z1813,Z1813⟩,⟨Z2679,(R Z7763 u54 54),Z2679,Z2679⟩,Z3595⟩,⟨⟨(R u27 Z945 27),(R Z5376 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2119 44),(R Z6926 u6 6),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2857,Z3875⟩⟩,⟨⟨⟨Z183,Z4508,Z183,Z183⟩,⟨(R u91 Z1389 91),(R Z5807 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,(R Z7352 u30 30),Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),(R Z4761 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1597 91),(R Z6088 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R Z7673 u24 24),Z2537,Z2537⟩,Z3306⟩,⟨⟨(R u71 Z759 71),Z5072,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u37 Z1882 37),(R Z6715 u6 6),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2695,(R (R Z7809 u54 54) u104 104),Z2695,Z2695⟩,Z3651⟩,⟨⟨Z1021,(R Z5404 u56 56),Z1021,Z1021⟩,⟨(R u44 Z2179 44),(R Z6945 u6 6),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2929 57),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1184 71),(R Z5676 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6992 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4580 u36 36),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1430 91),(R Z5853 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R Z7442 u30 30),Z2430,Z2430⟩,Z3204⟩,⟨⟨Z621,(R (R Z4863 u8 8) u36 36),Z621,Z621⟩,⟨Z1655,(R (R Z6462 u24 24) u104 104),Z1655,Z1655⟩,⟨Z2616,(R Z7695 u30 30),Z2616,Z2616⟩,Z3408⟩,⟨⟨Z809,Z5163,Z809,Z809⟩,⟨Z1958,(R Z6819 u24 24),Z1958,Z1958⟩,Z2790,Z3754⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4264,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1250 u86 86),(R Z5754 u36 36),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u101 Z2322 101),(R (R Z7011 u6 6) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z429 u10 10),Z4655,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1539,Z5970,Z1539,Z1539⟩,⟨(R u44 Z2446 44),Z7477,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3258⟩,⟨⟨Z701,(R Z4895 u8 8),Z701,Z701⟩,⟨Z1760,Z6552,Z1760,Z1760⟩,⟨Z2651,(R Z7723 u30 30),Z2651,Z2651⟩,Z3539⟩,⟨⟨Z826,Z5205,Z826,Z826⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6861 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R Z2830 u56 56),Z3840⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨(R Z1355 u82 82),(R (R Z5779 u36 36) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2366,(R Z7033 u6 6),Z2366,Z2366⟩,Z3105⟩,⟨⟨(R u74 Z504 74),(R Z4720 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1566 27),(R Z6068 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2484 u108 108),(R (R Z7649 u24 24) u54 54),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3291⟩,⟨⟨Z717,Z5022,Z717,Z717⟩,⟨Z1847,(R (R Z6620 u54 54) u104 104),Z1847,Z1847⟩,⟨Z2683,(R Z7774 u104 104),Z2683,Z2683⟩,Z3620⟩,⟨⟨(R u91 Z970 91),(R Z5380 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2131 44),(R Z6930 u6 6),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z2889,Z3881⟩⟩,⟨⟨⟨Z187,Z4524,Z187,Z187⟩,⟨(R u27 Z1395 27),Z5817,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z7392 u54 54),Z2389,Z2389⟩,(R (R Z3180 u30 30) u54 54)⟩,⟨⟨(R u91 Z554 91),(R Z4767 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1629 u30 30),(R (R Z6092 u6 6) u54 54),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u18 Z2561 18),(R Z7677 u24 24),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3310⟩,⟨⟨(R u71 Z768 71),Z5081,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u101 Z1890 101),(R Z6721 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2699,(R Z7813 u104 104),Z2699,Z2699⟩,Z3666⟩,⟨⟨Z1033,(R Z5412 u56 56),Z1033,Z1033⟩,⟨Z2214,(R (R (R Z6974 u6 6) u24 24) u104 104),Z2214,Z2214⟩,(R u121 Z2933 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,(R Z5703 u56 56),Z1232,Z1232⟩,⟨(R u37 Z2285 37),(R Z6997 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4596,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1470 u30 30),(R Z5857 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2434,Z7449,Z2434,Z2434⟩,Z3211⟩,⟨⟨(R Z666 u69 69),(R (R Z4872 u8 8) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6492 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,(R Z7701 u30 30),Z2626,Z2626⟩,Z3456⟩,⟨⟨Z813,Z5172,Z813,Z813⟩,⟨(R u37 Z1969 37),(R Z6828 u24 24),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2800,Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4292,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R Z5760 u36 36),Z1254,Z1254⟩,⟨Z2341,(R (R Z7015 u6 6) u104 104),Z2341,Z2341⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z443 65),Z4664,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1548 u86 86),(R Z6040 u6 6),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2450,(R Z7483 u54 54),Z2450,Z2450⟩,Z3263⟩,⟨⟨Z705,Z4914,Z705,Z705⟩,⟨Z1765,(R Z6560 u54 54),Z1765,Z1765⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7727 u30 30) u54 54),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3572⟩,⟨⟨(R u65 Z872 65),(R Z5294 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u121 Z2093 121),(R Z6881 u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2841,Z3859⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4456 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,(R Z7295 u24 24),Z2371,Z2371⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z509 74),(R (R Z4741 u8 8) u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1580 91),(R (R Z6072 u6 6) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),(R Z7655 u24 24),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3298⟩,⟨⟨Z734,Z5033,Z734,Z734⟩,⟨(R (R Z1865 u104 104) u108 108),Z6676,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2687,(R Z7788 u54 54),Z2687,Z2687⟩,Z3637⟩,⟨⟨(R u91 Z979 91),Z5387,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2160,(R Z6936 u6 6),Z2160,Z2160⟩,Z2898,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z191,(R Z4540 u56 56),Z191,Z191⟩,⟨(R u27 Z1400 27),(R Z5828 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R Z7425 u24 24),Z2404,Z2404⟩,Z3188⟩,⟨⟨Z560,(R Z4782 u8 8),Z560,Z560⟩,⟨Z1640,(R Z6100 u6 6),Z1640,Z1640⟩,⟨Z2578,(R Z7681 u24 24),Z2578,Z2578⟩,Z3314⟩,⟨⟨Z778,Z5108,Z778,Z778⟩,⟨(R u101 Z1895 101),(R Z6726 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7834 u54 54),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3692⟩,⟨⟨(R Z1037 u82 82),Z5417,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z2221 u108 108),(R (R (R Z6979 u6 6) u24 24) u54 54),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2938 121),(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5567,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u44 Z2229 44),(R (R (R Z6984 u6 6) u30 30) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4560 u36 36),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1423 91),Z5844,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7431 u24 24) u54 54),Z2414,Z2414⟩,Z3197⟩,⟨⟨Z596,(R Z4842 u8 8),Z596,Z596⟩,⟨Z1647,Z6316,Z1647,Z1647⟩,⟨(R Z2589 u82 82),(R (R Z7686 u24 24) u54 54),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3339⟩,⟨⟨Z796,(R Z5151 u36 36),Z796,Z796⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6774,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2734 101),(R Z7846 u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3743⟩⟩,⟨⟨⟨Z35,Z4208,Z35,Z35⟩,⟨Z1237,(R Z5734 u56 56),Z1237,Z1237⟩,⟨(R u101 Z2307 101),(R Z7003 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z385 71),Z4632,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1496,Z5866,Z1496,Z1496⟩,⟨Z2439,Z7459,Z2439,Z2439⟩,Z3233⟩,⟨⟨Z675,(R Z4882 u8 8),Z675,Z675⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6521 u30 30) u54 54),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,(R (R Z7707 u30 30) u104 104),Z2641,Z2641⟩,Z3470⟩,⟨⟨Z819,Z5181,Z819,Z819⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6837 u30 30),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R Z2805 u86 86),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),(R Z7026 u6 6),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3089⟩,⟨⟨(R u74 Z492 74),Z4688,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1553,(R (R Z6058 u6 6) u30 30),Z1553,Z1553⟩,⟨Z2455,(R (R Z7637 u24 24) u30 30),Z2455,Z2455⟩,Z3270⟩,⟨⟨(R u74 Z710 74),Z4988,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1801,Z6582,Z1801,Z1801⟩,⟨Z2676,(R (R Z7745 u54 54) u104 104),Z2676,Z2676⟩,Z3579⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R Z5353 u36 36),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,⟨Z2112,(R Z6922 u6 6),Z2112,Z2112⟩,Z2854,Z3868⟩⟩,⟨⟨⟨Z178,(R Z4476 u36 36),Z178,Z178⟩,⟨(R u91 Z1385 91),(R Z5798 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z7342 u24 24),Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z522 27),(R Z4756 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1591 91),(R Z6083 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z7664 u24 24) u54 54) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3303⟩,⟨⟨Z754,Z5065,Z754,Z754⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6692 u54 54),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2692,(R (R Z7805 u54 54) u104 104),Z2692,Z2692⟩,Z3645⟩,⟨⟨(R u18 Z1003 18),(R Z5399 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z2170,(R Z6942 u6 6),Z2170,Z2170⟩,(R Z2909 u104 104),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4112,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z5616 u36 36),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u44 Z2236 44),(R (R (R Z6989 u6 6) u30 30) u54 54),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z334 71),(R Z4572 u36 36),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2424,(R (R Z7436 u30 30) u104 104),Z2424,Z2424⟩,Z3201⟩,⟨⟨Z608,(R (R Z4860 u8 8) u36 36),Z608,Z608⟩,⟨Z1652,(R Z6340 u54 54),Z1652,Z1652⟩,⟨(R Z2593 u82 82),(R Z7692 u30 30),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3353⟩,⟨⟨Z804,(R Z5156 u36 36),Z804,Z804⟩,⟨(R u101 Z1939 101),(R Z6790 u54 54),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2780,Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1247,(R Z5747 u56 56),Z1247,Z1247⟩,⟨(R u101 Z2316 101),(R Z7007 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z393,Z4644,Z393,Z393⟩,⟨Z1530,(R Z5879 u6 6),Z1530,Z1530⟩,⟨Z2443,(R Z7467 u104 104),Z2443,Z2443⟩,Z3245⟩,⟨⟨(R u74 Z698 74),(R Z4888 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1749,Z6536,Z1749,Z1749⟩,⟨Z2646,(R (R Z7720 u30 30) u54 54),Z2646,Z2646⟩,Z3495⟩,⟨⟨Z823,(R Z5189 u56 56),Z823,Z823⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6846,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2824,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4408 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R Z5775 u36 36) u56 56),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2358,(R Z7030 u6 6),Z2358,Z2358⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z499 74),Z4708,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1560 27),(R Z6063 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R (R Z7641 u24 24) u30 30),Z2477,Z2477⟩,Z3277⟩,⟨⟨(R u74 Z714 74),(R Z5018 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1814,(R Z6612 u104 104),Z1814,Z1814⟩,⟨Z2680,(R Z7766 u54 54),Z2680,Z2680⟩,Z3613⟩,⟨⟨(R u27 Z954 27),(R Z5377 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2122,(R Z6927 u6 6),Z2122,Z2122⟩,Z2858,Z3876⟩⟩,⟨⟨⟨Z184,Z4512,Z184,Z184⟩,⟨(R u91 Z1390 91),(R Z5811 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z7358,Z2381,Z2381⟩,Z3155⟩,⟨⟨(R u91 Z546 91),(R Z4762 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1598 91),(R (R Z6089 u6 6) u54 54),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R Z7674 u24 24),Z2541,Z2541⟩,Z3307⟩,⟨⟨(R u71 Z761 71),(R Z5078 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u37 Z1885 37),(R Z6716 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2696,(R Z7810 u104 104),Z2696,Z2696⟩,Z3661⟩,⟨⟨Z1022,(R Z5408 u56 56),Z1022,Z1022⟩,⟨Z2188,(R (R (R Z6971 u6 6) u24 24) u30 30),Z2188,Z2188⟩,(R u121 Z2930 121),(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1193 71),(R Z5689 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2276,(R (R Z6993 u6 6) u104 104),Z2276,Z2276⟩,(R u57 Z2952 57)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4584 u36 36),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨Z2431,(R Z7443 u30 30),Z2431,Z2431⟩,Z3205⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1656,(R (R Z6482 u24 24) u54 54),Z1656,Z1656⟩,⟨Z2619,(R Z7696 u30 30),Z2619,Z2619⟩,Z3441⟩,⟨⟨Z810,Z5165,Z810,Z810⟩,⟨(R u37 Z1959 37),(R (R Z6821 u24 24) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2791,Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1251 u86 86),(R Z5755 u36 36),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2325,(R (R Z7012 u6 6) u104 104),Z2325,Z2325⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4656,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1542,(R Z6000 u104 104),Z1542,Z1542⟩,⟨(R u44 Z2447 44),Z7478,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3259⟩,⟨⟨(R u74 Z702 74),(R (R Z4898 u8 8) u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1761,Z6554,Z1761,Z1761⟩,⟨Z2656,(R (R Z7724 u30 30) u54 54),Z2656,Z2656⟩,Z3563⟩,⟨⟨Z827,(R Z5231 u56 56),Z827,Z827⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6871 u54 54),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R Z2831 u56 56),Z3841⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4432 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),(R Z5780 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,(R (R Z7034 u6 6) u54 54),Z2367,Z2367⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z506 74),Z4724,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1570 27),(R (R Z6069 u6 6) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2485 u104 104),(R Z7650 u24 24),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3294⟩,⟨⟨Z721,(R Z5025 u56 56),Z721,Z721⟩,⟨Z1848,(R Z6624 u104 104),Z1848,Z1848⟩,⟨Z2684,(R Z7775 u104 104),Z2684,Z2684⟩,Z3632⟩,⟨⟨(R u91 Z971 91),Z5382,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2148,(R Z6931 u6 6),Z2148,Z2148⟩,Z2892,Z3882⟩⟩,⟨⟨⟨Z188,Z4528,Z188,Z188⟩,⟨(R u27 Z1397 27),Z5818,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,(R Z7395 u54 54),Z2392,Z2392⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z555 91),(R Z4776 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1634,(R Z6094 u6 6),Z1634,Z1634⟩,⟨Z2568,(R Z7678 u24 24),Z2568,Z2568⟩,Z3311⟩,⟨⟨(R u71 Z770 71),(R Z5084 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 Z1891 101),(R Z6722 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,(R (R Z7815 u54 54) u104 104),Z2700,Z2700⟩,Z3689⟩,⟨⟨Z1034,(R Z5413 u56 56),Z1034,Z1034⟩,⟨(R Z2217 u108 108),(R (R Z6976 u6 6) u24 24),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2934 121),(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1233,(R Z5704 u56 56),Z1233,Z1233⟩,⟨(R u37 Z2290 37),(R (R Z6998 u6 6) u54 54),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z380 71),(R Z4608 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1476,Z5860,Z1476,Z1476⟩,⟨Z2435,(R Z7450 u54 54),Z2435,Z2435⟩,Z3214⟩,⟨⟨(R Z668 u69 69),(R Z4874 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6494 u30 30),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,(R (R Z7702 u30 30) u54 54),Z2627,Z2627⟩,Z3458⟩,⟨⟨Z815,Z5173,Z815,Z815⟩,⟨(R u37 Z1970 37),(R Z6829 u30 30),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2801 u86 86),Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4300 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5761 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,(R Z7022 u6 6),Z2342,Z2342⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1549,(R Z6042 u6 6),Z1549,Z1549⟩,⟨Z2451,(R Z7486 u54 54),Z2451,Z2451⟩,Z3264⟩,⟨⟨Z706,Z4945,Z706,Z706⟩,⟨(R Z1786 u36 36),Z6562,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7729 u30 30),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3574⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5303 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u121 Z2096 121),(R Z6882 u54 54),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2845,Z3860⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4460,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),(R Z5787 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2372,(R Z7304 u54 54),Z2372,Z2372⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z510 74),(R Z4744 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1584 91),(R Z6078 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2499 57),(R (R Z7657 u24 24) u54 54),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3299⟩,⟨⟨Z737,(R Z5038 u56 56),Z737,Z737⟩,⟨(R (R Z1866 u104 104) u108 108),Z6682,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2688,Z7789,Z2688,Z2688⟩,Z3639⟩,⟨⟨(R u91 Z980 91),Z5388,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2161 74),(R Z6937 u6 6),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z2900,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z192,Z4544,Z192,Z192⟩,⟨(R u27 Z1401 27),Z5829,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R (R Z7426 u24 24) u104 104),Z2406,Z2406⟩,Z3192⟩,⟨⟨Z565,(R Z4783 u8 8),Z565,Z565⟩,⟨Z1641,Z6258,Z1641,Z1641⟩,⟨Z2579,(R (R Z7682 u24 24) u54 54),Z2579,Z2579⟩,Z3315⟩,⟨⟨Z780,(R Z5111 u56 56),Z780,Z780⟩,⟨(R u101 Z1896 101),(R Z6727 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7836,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3694⟩,⟨⟨(R Z1038 u82 82),Z5529,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2222,(R (R Z6980 u6 6) u24 24),Z2222,Z2222⟩,(R u121 Z2939 121),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z5568 u56 56),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u44 Z2230 44),(R (R Z6986 u6 6) u30 30),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4563 u36 36),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u91 Z1424 91),(R Z5847 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R Z7433 u24 24),Z2415,Z2415⟩,Z3198⟩,⟨⟨(R u74 Z602 74),(R Z4846 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1648,(R Z6320 u104 104),Z1648,Z1648⟩,⟨(R Z2590 u82 82),(R Z7687 u24 24),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3341⟩,⟨⟨(R Z799 u8 8),(R (R Z5153 u36 36) u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1936 101),(R Z6781 u24 24),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),(R Z7849 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3745⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4212,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1244,Z5735,Z1244,Z1244⟩,⟨(R u101 Z2310 101),(R Z7004 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z387 71),(R Z4635 u56 56),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R Z1499 u85 85),(R Z5869 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2440 44),(R Z7462 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3234⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R (R Z4885 u8 8) u56 56),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨Z1712,(R (R Z6522 u30 30) u54 54),Z1712,Z1712⟩,⟨Z2642,(R (R (R Z7709 u30 30) u54 54) u104 104),Z2642,Z2642⟩,Z3471⟩,⟨⟨Z820,(R Z5183 u56 56),Z820,Z820⟩,⟨(R u101 Z1998 101),(R Z6838 u30 30),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2806,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4384 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5772 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),(R Z7027 u6 6),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3096⟩,⟨⟨(R u74 Z496 74),(R Z4696 u56 56),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1554 27),(R (R Z6060 u6 6) u30 30),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R (R Z7638 u24 24) u30 30),Z2464,Z2464⟩,Z3271⟩,⟨⟨Z711,(R Z5013 u36 36),Z711,Z711⟩,⟨Z1811,Z6584,Z1811,Z1811⟩,⟨Z2677,Z7755,Z2677,Z2677⟩,Z3589⟩,⟨⟨(R u18 (R Z907 u17 17) 18),(R Z5374 u36 36),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨Z2117,(R Z6923 u6 6),Z2117,Z2117⟩,Z2855,Z3873⟩⟩,⟨⟨⟨Z181,Z4488,Z181,Z181⟩,⟨(R u91 Z1387 91),Z5799,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R (R Z7345 u30 30) u104 104),Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4758 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1592 91),(R Z6084 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),(R (R Z7665 u24 24) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3304⟩,⟨⟨(R u71 Z755 71),Z5066,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u37 Z1879 37),Z6693,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2693,(R Z7806 u104 104),Z2693,Z2693⟩,Z3647⟩,⟨⟨(R u18 Z1004 18),Z5400,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u44 Z2172 44),(R (R Z6943 u6 6) u54 54),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R Z2910 u104 104),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1180 71),Z5625,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2239 44),(R (R Z6990 u6 6) u30 30),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z335 71),(R (R Z4575 u36 36) u56 56),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,(R Z7439 u30 30),Z2427,Z2427⟩,Z3202⟩,⟨⟨(R Z616 u108 108),(R (R Z4861 u8 8) u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1653,Z6342,Z1653,Z1653⟩,⟨Z2594,(R Z7693 u30 30),Z2594,Z2594⟩,Z3355⟩,⟨⟨Z807,Z5159,Z807,Z807⟩,⟨(R u101 Z1940 101),Z6791,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2781,Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4244,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1248 u86 86),(R Z5748 u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z2317 101),(R Z7008 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z405 u104 104),Z4648,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1536,(R Z5954 u6 6),Z1536,Z1536⟩,⟨Z2444,Z7474,Z2444,Z2444⟩,Z3252⟩,⟨⟨Z699,(R Z4889 u8 8),Z699,Z699⟩,⟨Z1752,(R Z6538 u104 104),Z1752,Z1752⟩,⟨Z2647,(R Z7721 u30 30),Z2647,Z2647⟩,Z3519⟩,⟨⟨Z824,Z5190,Z824,Z824⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6850,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2827 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u74 Z1345 74),(R Z5776 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2361,(R (R Z7031 u6 6) u54 54),Z2361,Z2361⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z500 74),(R Z4712 u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1564 27),(R Z6064 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7642 u24 24) u30 30),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3280⟩,⟨⟨(R u74 Z715 74),(R Z5020 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1815,(R Z6616 u104 104),Z1815,Z1815⟩,⟨Z2681,(R Z7771 u104 104),Z2681,Z2681⟩,Z3615⟩,⟨⟨(R u91 Z964 91),(R (R Z5378 u36 36) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2128 44),(R Z6928 u6 6),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z2886,Z3879⟩⟩,⟨⟨⟨Z185,(R Z4516 u36 36),Z185,Z185⟩,⟨(R u91 Z1391 91),(R Z5812 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R Z7372 u104 104),Z2382,Z2382⟩,Z3158⟩,⟨⟨(R u91 Z548 91),(R Z4765 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1606,(R (R Z6090 u6 6) u54 54),Z1606,Z1606⟩,⟨(R u18 Z2551 18),(R (R Z7675 u24 24) u54 54),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3308⟩,⟨⟨(R u71 Z764 71),Z5079,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6719 u6 6) u24 24),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2697,(R Z7811 u104 104),Z2697,Z2697⟩,Z3663⟩,⟨⟨Z1025,Z5410,Z1025,Z1025⟩,⟨Z2207,(R (R Z6972 u6 6) u24 24),Z2207,Z2207⟩,(R u121 Z2931 121),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1194 71),(R Z5698 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z2278 37),(R Z6995 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4588 u36 36),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u21 Z1461 21),Z5855,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2432,Z7444,Z2432,Z2432⟩,Z3206⟩,⟨⟨(R Z643 u5 5),(R (R Z4867 u8 8) u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1657,(R (R Z6484 u24 24) u54 54),Z1657,Z1657⟩,⟨Z2621,(R (R Z7697 u30 30) u104 104),Z2621,Z2621⟩,Z3443⟩,⟨⟨Z811,(R Z5168 u56 56),Z811,Z811⟩,⟨(R u37 Z1960 37),(R Z6823 u24 24),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2793,Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4276 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1252,(R (R Z5757 u36 36) u56 56),Z1252,Z1252⟩,⟨Z2329,(R (R (R Z7013 u6 6) u54 54) u104 104),Z2329,Z2329⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4659 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1545,(R Z6018 u54 54),Z1545,Z1545⟩,⟨(R u44 Z2448 44),(R Z7480 u54 54),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3260⟩,⟨⟨(R u74 Z703 74),(R (R Z4899 u8 8) u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1762,Z6556,Z1762,Z1762⟩,⟨Z2662,(R Z7725 u30 30),Z2662,Z2662⟩,Z3564⟩,⟨⟨Z828,(R Z5276 u36 36),Z828,Z828⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6875 u54 54),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2837,Z3854⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4444,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,(R (R Z7035 u6 6) u54 54),Z2368,Z2368⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z507 74),Z4728,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1571 27),(R (R Z6070 u6 6) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7651 u24 24),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3295⟩,⟨⟨Z724,Z5026,Z724,Z724⟩,⟨Z1854,(R Z6664 u54 54),Z1854,Z1854⟩,⟨Z2685,(R Z7784 u54 54),Z2685,Z2685⟩,Z3633⟩,⟨⟨(R u91 Z973 91),Z5383,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u74 Z2150 74),(R (R Z6934 u6 6) u24 24),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z2894,Z3886⟩⟩,⟨⟨⟨Z189,Z4532,Z189,Z189⟩,⟨(R u27 Z1398 27),(R Z5819 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R (R Z7423 u24 24) u30 30),Z2401,Z2401⟩,Z3186⟩,⟨⟨(R u91 Z557 91),(R Z4777 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1635,(R Z6096 u6 6),Z1635,Z1635⟩,⟨Z2570,(R (R Z7679 u24 24) u54 54),Z2570,Z2570⟩,Z3312⟩,⟨⟨Z773,Z5086,Z773,Z773⟩,⟨(R u101 Z1892 101),(R (R Z6723 u6 6) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2712 37),(R (R Z7816 u54 54) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3690⟩,⟨⟨Z1035,Z5415,Z1035,Z1035⟩,⟨(R Z2219 u108 108),(R (R Z6977 u6 6) u24 24),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2935 121),(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1234,(R Z5710 u36 36),Z1234,Z1234⟩,⟨(R u37 Z2291 37),(R Z6999 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z381 71),Z4612,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1483,Z5861,Z1483,Z1483⟩,⟨(R u44 Z2436 44),Z7451,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3219⟩,⟨⟨(R Z669 u69 69),(R Z4876 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6496 u30 30),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2630,(R Z7703 u30 30),Z2630,Z2630⟩,Z3460⟩,⟨⟨Z816,(R Z5174 u56 56),Z816,Z816⟩,⟨(R u37 Z1972 37),(R (R Z6831 u30 30) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2802 u86 86),Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4304,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5765 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,(R Z7023 u6 6),Z2345,Z2345⟩,Z3052⟩,⟨⟨(R u74 Z486 74),Z4672,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1550 u86 86),(R Z6044 u6 6),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2452 44),(R (R Z7633 u24 24) u30 30),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3265⟩,⟨⟨Z707,Z4949,Z707,Z707⟩,⟨(R Z1787 u36 36),Z6564,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7730 u30 30) u54 54),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3575⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z5307 u56 56),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u121 Z2102 121),(R Z6917 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2847,Z3861⟩⟩,⟨⟨⟨Z172,Z4464,Z172,Z172⟩,⟨(R u91 Z1382 91),Z5789,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2373,(R (R Z7332 u24 24) u30 30),Z2373,Z2373⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z511 74),(R (R Z4747 u8 8) u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1585 91),(R Z6080 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),(R Z7658 u24 24),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3300⟩,⟨⟨Z747,Z5039,Z747,Z747⟩,⟨(R Z1867 u104 104),Z6684,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2689,Z7790,Z2689,Z2689⟩,Z3641⟩,⟨⟨(R u91 Z982 91),Z5390,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u74 Z2162 74),(R (R Z6938 u6 6) u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z2903,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z193,Z4548,Z193,Z193⟩,⟨(R u27 Z1403 27),Z5840,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R Z7428 u24 24),Z2407,Z2407⟩,Z3193⟩,⟨⟨(R u44 Z583 44),(R Z4792 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1643,(R Z6264 u104 104),Z1643,Z1643⟩,⟨Z2581,(R Z7683 u24 24),Z2581,Z2581⟩,Z3316⟩,⟨⟨Z783,(R Z5134 u56 56),Z783,Z783⟩,⟨(R u101 Z1898 101),(R (R Z6728 u6 6) u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7837 u54 54),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3696⟩,⟨⟨(R Z1039 u82 82),(R (R Z5547 u36 36) u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u44 Z2224 44),(R (R Z6981 u6 6) u24 24),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2940 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,(R Z5577 u56 56),Z1148,Z1148⟩,⟨(R u44 Z2233 44),(R (R Z6987 u6 6) u30 30),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4564 u36 36),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u91 Z1425 91),(R Z5848 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R Z7434 u30 30),Z2418,Z2418⟩,Z3199⟩,⟨⟨(R u74 Z603 74),(R Z4847 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1649,Z6326,Z1649,Z1649⟩,⟨(R Z2591 u82 82),(R Z7688 u30 30),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3351⟩,⟨⟨(R Z802 u8 8),(R Z5154 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1937 101),Z6784,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),(R Z7850 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4216 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,Z5736,Z1245,Z1245⟩,⟨(R u101 Z2311 101),(R Z7005 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z390,(R Z4636 u56 56),Z390,Z390⟩,⟨Z1527,(R Z5870 u56 56),Z1527,Z1527⟩,⟨(R u44 Z2441 44),(R Z7463 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3240⟩,⟨⟨(R (R (R Z696 u6 6) u10 10) u30 30),(R Z4886 u8 8),(R (R (R Z696 u6 6) u10 10) u30 30),(R (R (R Z696 u6 6) u10 10) u30 30)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6523 u30 30) u54 54),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2644,(R (R Z7711 u30 30) u104 104),Z2644,Z2644⟩,Z3472⟩,⟨⟨Z821,(R Z5187 u56 56),Z821,Z821⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6842,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2817,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4395,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5773 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z7028 u6 6) u54 54),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z497 74),Z4700,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1558 27),(R Z6061 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,(R (R Z7639 u24 24) u30 30),Z2465,Z2465⟩,Z3274⟩,⟨⟨Z712,(R Z5014 u36 36),Z712,Z712⟩,⟨Z1812,(R Z6590 u54 54),Z1812,Z1812⟩,⟨Z2678,(R Z7756 u54 54),Z2678,Z2678⟩,Z3593⟩,⟨⟨Z936,(R Z5375 u36 36),Z936,Z936⟩,⟨(R u44 Z2118 44),(R (R Z6924 u6 6) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2856,Z3874⟩⟩,⟨⟨⟨Z182,Z4504,Z182,Z182⟩,⟨(R u91 Z1388 91),Z5805,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R (R Z7350 u30 30) u54 54),Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z541 91),(R Z4759 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1596 91),(R Z6086 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2532 121),(R (R Z7666 u24 24) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3305⟩,⟨⟨(R u71 Z758 71),(R Z5069 u56 56),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u37 Z1880 37),(R Z6702 u54 54),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2694,(R Z7807 u104 104),Z2694,Z2694⟩,Z3649⟩,⟨⟨(R u18 Z1005 18),Z5401,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u44 Z2175 44),(R Z6944 u6 6),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z2911 u104 104),(R (R Z4012 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1182 71),(R Z5634 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2242 44),(R (R Z6991 u6 6) u30 30),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z346 71),(R (R Z4576 u36 36) u56 56),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1429 91),Z5852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R (R Z7441 u30 30) u54 54),Z2429,Z2429⟩,Z3203⟩,⟨⟨Z618,(R (R Z4862 u8 8) u36 36),Z618,Z618⟩,⟨Z1654,(R (R Z6450 u24 24) u30 30),Z1654,Z1654⟩,⟨Z2600,(R (R Z7694 u30 30) u54 54),Z2600,Z2600⟩,Z3359⟩,⟨⟨Z808,(R Z5161 u56 56),Z808,Z808⟩,⟨(R u101 Z1941 101),(R (R Z6818 u24 24) u30 30),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2784,Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1249 u86 86),(R Z5749 u56 56),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2320 101),(R (R Z7010 u6 6) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨Z1538,(R Z5956 u6 6),Z1538,Z1538⟩,⟨Z2445,(R Z7476 u54 54),Z2445,Z2445⟩,Z3257⟩,⟨⟨Z700,(R Z4891 u8 8),Z700,Z700⟩,⟨Z1759,(R Z6540 u104 104),Z1759,Z1759⟩,⟨Z2649,(R Z7722 u30 30),Z2649,Z2649⟩,Z3525⟩,⟨⟨Z825,(R Z5198 u36 36),Z825,Z825⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6853 u54 54),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2829 u56 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4416,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u74 Z1352 74),(R Z5777 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2362,(R Z7032 u6 6),Z2362,Z2362⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z501 74),(R Z4716 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1565 27),(R Z6066 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7646 u24 24),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3283⟩,⟨⟨(R u74 Z716 74),Z5021,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1817,(R (R Z6618 u54 54) u104 104),Z1817,Z1817⟩,⟨Z2682,(R (R Z7773 u54 54) u104 104),Z2682,Z2682⟩,Z3619⟩,⟨⟨(R u91 Z967 91),(R Z5379 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2129 44),(R (R Z6929 u6 6) u54 54),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2887,Z3880⟩⟩,⟨⟨⟨Z186,Z4520,Z186,Z186⟩,⟨(R u91 Z1393 91),(R Z5813 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R Z7375 u104 104),Z2388,Z2388⟩,(R Z3179 u54 54)⟩,⟨⟨(R u91 Z550 91),(R Z4766 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6091 u6 6) u54 54),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u18 Z2557 18),(R Z7676 u24 24),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3309⟩,⟨⟨(R u71 Z765 71),Z5080,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 Z1889 101),(R (R Z6720 u6 6) u30 30),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2698,(R (R Z7812 u54 54) u104 104),Z2698,Z2698⟩,Z3665⟩,⟨⟨Z1032,Z5411,Z1032,Z1032⟩,⟨Z2211,(R (R Z6973 u6 6) u24 24),Z2211,Z2211⟩,(R u121 Z2932 121),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u85 85),(R Z5702 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2284 37),(R Z6996 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4592,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u21 Z1467 21),Z5856,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2433,Z7447,Z2433,Z2433⟩,Z3207⟩,⟨⟨(R Z665 u69 69),(R Z4869 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1658,(R Z6490 u24 24),Z1658,Z1658⟩,⟨Z2623,(R Z7700 u30 30),Z2623,Z2623⟩,Z3451⟩,⟨⟨Z812,Z5171,Z812,Z812⟩,⟨(R u37 Z1961 37),(R (R Z6826 u24 24) u54 54),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2796,Z3763⟩⟩,⟨⟨⟨Z88,Z4288,Z88,Z88⟩,⟨(R Z1253 u86 86),(R Z5759 u36 36),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2339,(R (R Z7014 u6 6) u104 104),Z2339,Z2339⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4660 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1547 u86 86),(R Z6038 u6 6),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2449,Z7482,Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u74 Z704 74),(R (R Z4900 u8 8) u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1763,(R Z6558 u54 54),Z1763,Z1763⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7726 u30 30),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3566⟩,⟨⟨Z829,(R Z5281 u56 56),Z829,Z829⟩,⟨(R u57 Z2067 57),Z6880,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2839,Z3858⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4448,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2369,(R Z7036 u6 6),Z2369,Z2369⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z508 74),Z4732,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1572 27),(R (R Z6071 u6 6) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7654 u24 24),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3297⟩,⟨⟨Z728,Z5029,Z728,Z728⟩,⟨Z1860,Z6666,Z1860,Z1860⟩,⟨Z2686,Z7785,Z2686,Z2686⟩,Z3635⟩,⟨⟨(R u91 Z977 91),(R Z5386 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2152 74),(R (R Z6935 u6 6) u30 30),(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z2896,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z190,Z4536,Z190,Z190⟩,⟨(R u27 Z1399 27),Z5820,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,(R Z7424 u24 24),Z2403,Z2403⟩,Z3187⟩,⟨⟨(R u91 Z558 91),(R Z4781 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1636,(R Z6098 u6 6),Z1636,Z1636⟩,⟨Z2573,(R Z7680 u24 24),Z2573,Z2573⟩,Z3313⟩,⟨⟨Z777,(R Z5105 u36 36),Z777,Z777⟩,⟨(R u101 Z1894 101),(R Z6725 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),(R Z7817 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3691⟩,⟨⟨(R Z1036 u82 82),Z5416,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2220 u108 108),(R (R Z6978 u6 6) u24 24),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2936 121),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R (R Z5713 u36 36) u56 56),Z1235,Z1235⟩,⟨(R u37 Z2294 37),(R Z7000 u6 6),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u71 Z382 71),Z4616,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1494 u85 85),(R Z5863 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,Z7457,Z2437,Z2437⟩,Z3221⟩,⟨⟨(R Z670 u69 69),(R Z4878 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6502 u30 30) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,(R Z7704 u30 30),Z2632,Z2632⟩,Z3463⟩,⟨⟨Z817,Z5175,Z817,Z817⟩,⟨(R u101 Z1995 101),(R Z6834 u30 30),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2803 u86 86),Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5769 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,(R (R Z7024 u6 6) u54 54),Z2348,Z2348⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z488 74),Z4676,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1551 u86 86),(R (R Z6054 u6 6) u24 24),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u44 Z2453 44),(R (R Z7634 u24 24) u30 30),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3267⟩,⟨⟨(R u74 Z708 74),Z4979,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1788 u36 36),(R Z6572 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2674,(R (R Z7731 u30 30) u54 54),Z2674,Z2674⟩,Z3577⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R Z5308 u56 56),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,⟨(R u121 Z2106 121),(R (R Z6920 u6 6) u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850,Z3864⟩⟩,⟨⟨⟨Z175,Z4468,Z175,Z175⟩,⟨(R u91 Z1383 91),Z5793,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R (R Z7335 u24 24) u104 104),Z2374,Z2374⟩,(R u121 Z3138 121)⟩,⟨⟨Z512,(R Z4751 u8 8),Z512,Z512⟩,⟨(R u91 Z1586 91),(R Z6081 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),(R Z7659 u24 24),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3301⟩,⟨⟨(R Z749 u7 7),(R Z5051 u56 56),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1868 u108 108),Z6688,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2690,(R Z7791 u54 54),Z2690,Z2690⟩,Z3642⟩,⟨⟨Z985,Z5394,Z985,Z985⟩,⟨(R u74 Z2163 74),(R Z6940 u6 6),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R Z2906 u104 104),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z4552,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u27 Z1404 27),Z5841,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R Z7429 u24 24),Z2409,Z2409⟩,Z3194⟩,⟨⟨(R u74 Z592 74),(R Z4793 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1644,Z6276,Z1644,Z1644⟩,⟨Z2584,(R Z7684 u24 24),Z2584,Z2584⟩,Z3319⟩,⟨⟨Z789,(R Z5148 u36 36),Z789,Z789⟩,⟨(R u101 Z1899 101),(R Z6729 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),Z7839,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3726⟩,⟨⟨Z1040,(R Z5550 u36 36),Z1040,Z1040⟩,⟨(R u44 Z2226 44),(R (R Z6982 u6 6) u30 30),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2941 121),(R Z4084 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25266 ok25266)
