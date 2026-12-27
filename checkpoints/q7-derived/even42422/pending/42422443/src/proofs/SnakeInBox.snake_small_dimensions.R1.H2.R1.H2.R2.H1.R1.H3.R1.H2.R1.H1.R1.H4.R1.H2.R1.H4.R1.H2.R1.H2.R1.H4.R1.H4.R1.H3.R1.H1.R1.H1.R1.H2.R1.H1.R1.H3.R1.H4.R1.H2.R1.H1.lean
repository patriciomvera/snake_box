import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s25872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 417804) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023669) (lf 96767358353434) (lf 2023669) (lf 2023669))) (node (node (lf 9740205152083657170950) (lf 1134990678310223896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855780697969049742) (lf 9298023787849274884120) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804037) (lf 1152996279987568648) (lf 14832804037) (lf 14832804037)) (node (lf 17114816731) (lf 140748495257636) (lf 17114816731) (lf 17114816731))) (node (node (lf 1677910035) (lf 963862688562855976) (lf 1677910035) (lf 1677910035)) (node (lf 1368215) (lf 85768350007324) (lf 1368215) (lf 1368215)) (node (lf 138553297895580) (lf 693635708220506124) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926620958785) (lf 130854501072956) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 120958896808090) (lf 1116999922052169780) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021021) (lf 8412580083304722071596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108012517094375590) (lf 96766553047054) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309867))) (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 136348770959456) (lf 1384489) (lf 1384489)) (node (lf 117661100425350) (lf 16577151002) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121131109) (lf 7231970438291049119770) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094170578948) (lf 864776899690758172) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450157) (lf 711654509474201628) (lf 1450157) (lf 1450157)) (node (lf 9076798001593970114710) (lf 9445426594857286320136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 13153894442) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893333) (lf 878304193461829676) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 9371972895929856196636) (lf 12416622745) (lf 12416622745)) (node (lf 122610177982622) (lf 96768029392908) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326211) (lf 122059079008326) (lf 3326211) (lf 3326211))) (node (node (lf 122606218043535) (lf 1116999922454822970) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 7084387489496965791790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1941613) (lf 140747018862606) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1144040758518464614) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925315) (lf 1466544) (lf 1925315) (lf 1925315)) (node (lf 16443547861) (lf 129752707727386) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 1144000076588236828) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 7084324429206577840156) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087579) (lf 11812274184) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345131196) (lf 1062952877964492860) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043492070650799079562) (lf 1144021519279570988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126003273486450842) (lf 8412580075608140677150) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 1441804) (lf 15504007331) (lf 15504007331)) (node (lf 3326221) (lf 9445804944504986124382) (lf 3326221) (lf 3326221))) (node (node (lf 6510092317) (lf 1035935129564659776) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 1116994970223116346) (lf 12819325103) (lf 12819325103)) (node (lf 61030076833839) (lf 882786895388819476) (lf 61030076833839) (lf 61030076833839)) (lf 3457353))) (node (node (node (lf 1543626759) (lf 864774700667502616) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 9371648634557661675544) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043744303020015894674) (lf 1062971569863491678) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623416) (lf 999895885306118180) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 83418980840616371454885892) (lf 1026927928028200990) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466983) (lf 9371729701549977747484) (lf 466983) (lf 466983)) (node (lf 51133398294557) (lf 8707854069482969071624) (lf 51133398294557) (lf 51133398294557)) (node (lf 140203773386943) (lf 1071977669405294684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4093878293) (lf 837768496066019380) (lf 4093878293) (lf 4093878293)) (node (lf 35738221912093) (lf 1116985074618466344) (lf 35738221912093) (lf 35738221912093)) (node (lf 134705543946405) (lf 1153042459476590604) (lf 134705543946405) (lf 134705543946405)) (lf 3162395)) (node (node (lf 55528894308389) (lf 136352529055816) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118384) (lf 9150621006130030886998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2105583) (lf 8781532965983954173972) (lf 2105583) (lf 2105583)) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 2751782947) (lf 117660831187030) (lf 2751782947) (lf 2751782947)) (node (lf 116561454579844) (lf 9529876494) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007219) (lf 999883785980166170) (lf 2007219) (lf 2007219))) (node (node (lf 10268778629) (lf 711654512359882780) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715618958) (lf 1143997876692320280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295802005) (lf 6051198663690790535176) (lf 14295802005) (lf 14295802005)) (node (lf 9372081034554964132026) (lf 108863462883370) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893331) (lf 1026927928699289640) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 8412670146501176623132) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 882786895388639244) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249067257) (lf 8781641078763290329156) (lf 17249067257) (lf 17249067257))) (node (node (lf 2080595983) (lf 1144021519816441908) (lf 2080595983) (lf 2080595983)) (node (lf 106115557073053) (lf 9298113870836938735660) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 990888684574965774) (lf 7449976939) (lf 7449976939)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 10920724715757726105608) (lf 139647305891936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 12013830180) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566549) (lf 8707709964190497603610) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 954848892238331932) (lf 1171471) (lf 1171471)) (node (lf 1581233) (lf 9371657643955939688476) (lf 1581233) (lf 1581233)) (node (lf 16711852185) (lf 8191093033839028895752) (lf 16711852185) (lf 16711852185)) (node (lf 139105067180221) (lf 13288128554) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416393353) (lf 954857688331354156) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 6420223629252828135454) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 11006148620) (lf 6510338141) (lf 6510338141)) (node (lf 3514795) (lf 140750776959046) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 1144021520219095098) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9298023799943902789678) (lf 4362592287) (lf 4362592287)) (node (lf 1639378441399517284) (lf 6936669407425293664276) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 1144050654123114616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128657491771530) (lf 12616958003) (lf 128657491771530) (lf 128657491771530)) (node (lf 1040503) (lf 9445795899922336022554) (lf 1040503) (lf 1040503))) (node (node (lf 10403094675) (lf 810734803673841694) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 8412490002516081475612) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846135515) (lf 8117450172732132589576) (lf 16846135515) (lf 16846135515)) (node (lf 9445872510601273245884) (lf 13154779204) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 864786795295408174) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 7895981175048344272936) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162520133) (lf 882808885621522444) (lf 59930162520133) (lf 59930162520133)) (lf 3260687)) (node (node (lf 1297089473536049180) (lf 1135014321366990912) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325167) (lf 1116998268757999680) (lf 17114325167) (lf 17114325167)) (node (lf 13503516619794991923246) (lf 990888684977618964) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260747))) (node (node (node (lf 13355786375) (lf 954846693215076376) (lf 13355786375) (lf 13355786375)) (node (lf 103365905588388) (lf 6346436649659320827928) (lf 103365905588388) (lf 103365905588388)) (node (lf 64327672045637) (lf 15838666860) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 8117414159328276348964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339658901) (lf 1135014319085289502) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 7084387479601361141788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 8707863076682223829000) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445881518900173848766) (lf 15839133804) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6241624093) (lf 98965375221812) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099004218327990436) (lf 17180917772) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178785)) (node (node (lf 99517145063587) (lf 139651063988296) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119024) (lf 9372081032898448162936) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941681) (lf 122055723565076) (lf 1941681) (lf 1941681)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 135801498402836) (lf 1630279) (lf 1630279)) (node (lf 2056419) (lf 882802294323183642) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 774704902311346204) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 9372080980121890029592) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926889492541) (lf 129754184122410) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429708439) (lf 1134999474403246120) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 963856088607408156) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 1153002877057400844) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249050817) (lf 130855037943876) (lf 17249050817) (lf 17249050817))) (node (node (lf 6375596055) (lf 107214866546746) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971885) (lf 1144008871808598060) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449960491) (lf 103363622961166) (lf 7449960491) (lf 7449960491)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 1117018065000661092) (lf 101716705222821) (lf 101716705222821)) (node (lf 180324806459400) (lf 417834) (lf 180324806459400) (lf 180324806459400)) (node (lf 7852433461) (lf 8781532969282489057306) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671480967) (lf 107212853477404) (lf 10671480967) (lf 10671480967)) (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 16644751512) (lf 891787497708011528) (lf 16644751512) (lf 16644751512)) (node (lf 141304224653533) (lf 14898937898) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 50029859676187) (lf 1026915282369413164) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 8412490003615593103390) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 107756703268876) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 9445732885811436437596) (lf 3211529) (lf 3211529))) (node (node (lf 2080612377) (lf 954870336271843392) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 9298194936729743179822) (lf 8523341883) (lf 8523341883)) (node (lf 15906726117) (lf 84672327663636) (lf 15906726117) (lf 15906726117)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 711652313336627224) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 5829873772398985314328) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 13288128563) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 882795691481841700) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 86870747316254) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 6862972507520915324956) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 8781532959386884407304) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747998) (lf 999907980739330118) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6241361947) (lf 95666840535086) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504349) (lf 9150359772062875484200) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418382426148) (lf 13153894412) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490067)) (node (node (lf 11208532131) (lf 116561319460936) (lf 11208532131) (lf 11208532131)) (node (lf 4362592317) (lf 9372062987713613070400) (lf 4362592317) (lf 4362592317)) (node (lf 17114718439) (lf 1071953478270435348) (lf 17114718439) (lf 17114718439)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 83572212629528) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877965025444) (lf 9150359763266782461976) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544200348022960848916) (lf 693629111150673928) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389615675) (lf 107763145932836) (lf 8389615675) (lf 8389615675))) (node (node (lf 117110136348821) (lf 878296496611885096) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 9150422815860589019164) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 130851011411976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841377) (lf 1153051258791133292) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51131384569869) (lf 963869285632622644) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 9150368781461153497132) (lf 106115557187765) (lf 106115557187765)) (node (lf 61029808365639) (lf 8707529813608332689422) (lf 61029808365639) (lf 61029808365639)) (lf 3309861)) (node (node (lf 125905692598437) (lf 116561319559252) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 846775145363636232) (lf 581699) (lf 581699)) (node (lf 958563) (lf 129752305074196) (lf 958563) (lf 958563)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 125353654517856) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 84665818234906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 11812421658) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 810733704162213916) (lf 352267) (lf 352267)) (node (lf 1450159) (lf 7084261378811794538524) (lf 1450159) (lf 1450159)) (node (lf 14430134471) (lf 8191047997842755108872) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658419772) (lf 12616957994) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677893641) (lf 878297596391964716) (lf 1677893641) (lf 1677893641)) (node (lf 8120639529) (lf 1134992876326617116) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 990876586591076364) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 8191345269503022563398) (lf 3195139) (lf 3195139))) (node (node (lf 87421577519247) (lf 107214866743354) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 6862999539014284247086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846266603) (lf 120955809267726) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 828759099802173604) (lf 1144039662764933220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876611) (lf 108863462883379) (lf 876611) (lf 876611)) (node (lf 16712114357) (lf 8781641055673546145818) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171593) (lf 1116978478823964700) (lf 1171593) (lf 1171593)) (node (lf 1466531) (lf 9371702679952213475356) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 882802293115224072) (lf 6241869907) (lf 6241869907)) (node (lf 139104664527037) (lf 15972810794) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85232590957989897477251082) (lf 1116999921515298860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138001394393243) (lf 837756398552432670) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504023779) (lf 107763951239180) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 130856782774366) (lf 3195149) (lf 3195149))) (node (node (lf 6509813785) (lf 107215269396544) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 16980484269) (lf 7231862348601457147924) (lf 16980484269) (lf 16980484269)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 783709907374686232) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 7084252369413516525592) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933395) (lf 16577691740) (lf 5704933395) (lf 5704933395)) (node (lf 1693423836756623476) (lf 846773497975242788) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 46732801187861) (lf 963877533244899358) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 783712103512260636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 8707754990291166740488) (lf 1810525) (lf 1810525)) (node (lf 141304358985951) (lf 1153030368070205510) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33537051025421) (lf 1116988374428614702) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 7084360464600666636328) (lf 68723570860061) (lf 68723570860061)) (node (lf 125909316706469) (lf 13288128524) (lf 125909316706469) (lf 125909316706469)) (lf 3227925)) (node (node (lf 29139809902627) (lf 125353654517832) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806492703664705601592) (lf 139646433230920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1144045712696983726) (lf 8707709960891962720276) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 1035911486507892760) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 9150395792063801491480) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804051) (lf 891787497707765768) (lf 14832804051) (lf 14832804051)) (node (lf 16980599019) (lf 122056797306916) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822230218758660702340) (lf 864783496760524840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 864776896805077020) (lf 1466519) (lf 1466519)) (node (lf 138553297944788) (lf 9445804897225986129928) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023611969) (lf 108864268189756) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121508719730837) (lf 1026919680415924276) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 127008828350631) (lf 8707556835206096961550) (lf 127008828350631) (lf 127008828350631)) (lf 3522857)) (node (node (lf 125906229436549) (lf 1035944475614822484) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 12013600776) (lf 1859779) (lf 1859779)) (node (lf 811091) (lf 6936714446720102334490) (lf 811091) (lf 811091)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144030862913814612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1466380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056437) (lf 882790193923702810) (lf 2056437) (lf 2056437))) (node (node (lf 9740205152083657170948) (lf 1135014318682636312) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176731410598) (lf 9371810764144247308312) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 5460875831733246869512) (lf 16443482325) (lf 16443482325)) (node (lf 17114816699) (lf 9445795905419894161444) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080579607) (lf 92368305651752) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 1134992876326420508) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 738671705165299724) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 140750105870396) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 990895282651873428) (lf 1135006071473012788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557138605) (lf 9298023798844391161900) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108016365720617126) (lf 846754799298101262) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359023))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 136352529055840) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457193447558) (lf 882803944261713956) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121131093) (lf 8117414153830718210074) (lf 8121131093) (lf 8121131093))) (node (node (lf 1206988890263601156) (lf 878307490923020316) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460905) (lf 8412426952121298173980) (lf 12953460905) (lf 12953460905)) (node (lf 16711868629) (lf 738665108498317320) (lf 16711868629) (lf 16711868629)) (node (lf 141304224768221) (lf 1071964470836232234) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 101715094446217) (lf 864785695783780396) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 139652943790238) (lf 846766893925957644) (lf 139652943790238) (lf 139652943790238)) (node (lf 3416479) (lf 8781650087062056714310) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592719) (lf 1135009370007896122) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 9150422825756193669166) (lf 1564735) (lf 1564735)) (node (lf 68726792478821) (lf 9445795893325266255886) (lf 68726792478821) (lf 68726792478821)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 1144040762276560998) (lf 58827026571307) (lf 58827026571307)) (node (lf 1925339) (lf 1441911) (lf 1925339) (lf 1925339)) (node (lf 16443547829) (lf 130852219371546) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 1144021518205829148) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 774704902646890524) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 1062946278210371592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 891820490170613828) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539944263818) (lf 810743599766863918) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004372998078618) (lf 1144001175227203614) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772442787) (lf 129754184122380) (lf 15772442787) (lf 15772442787)) (node (lf 3162383) (lf 130857722298476) (lf 3162383) (lf 3162383))) (node (node (lf 6510092313) (lf 1116998270033264704) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 105559559307328) (lf 12819325087) (lf 12819325087)) (node (lf 69826438324271) (lf 9932455956) (lf 69826438324271) (lf 69826438324271)) (lf 3490121))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 6346391613663047041048) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1112518865231642718) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 11812503588) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980840616371656237060) (lf 1116979578335592478) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466967) (lf 6862999529118679597084) (lf 466967) (lf 466967)) (node (lf 68725987057749) (lf 8781641045777941495816) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881521099734106334) (lf 14899609694) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6241361941) (lf 878304193998700596) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311917) (lf 1134999473396383784) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260036) (lf 14898937868) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195163)) (node (node (lf 55528894341157) (lf 138547794247752) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 1135043453861691488) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1958065) (lf 108861583835156) (lf 1958065) (lf 1958065)) (lf 3195229)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 1026938372113596502) (lf 3154452519) (lf 3154452519)) (node (lf 125357547602052) (lf 12013649934) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056439) (lf 10335109146) (lf 2056439) (lf 2056439))) (node (node (lf 11342520453) (lf 756690508633669660) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 9150611964845915668504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 666607514460258312) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 120958090969130) (lf 2072701) (lf 2072701))) (node (node (lf 10671562903) (lf 1035920282600914984) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 9150539909450900865052) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 990873288056143884) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067201) (lf 122058944790596) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228112411) (lf 864793392365174842) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472877) (lf 963864884700430380) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315742763) (lf 999895883829723150) (lf 7315742763) (lf 7315742763)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1333096278779019272) (lf 139651063988320) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 180324806475844) (lf 11006828580) (lf 180324806475844) (lf 180324806475844)) (node (lf 8389566517) (lf 8781496940485470027802) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593097067773902854) (lf 954870333855924252) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 16644751572) (lf 90169080578056) (lf 16644751572) (lf 16644751572)) (node (lf 139105067049149) (lf 999920069864292394) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 774706002158518302) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 1153011673150554124) (lf 8657838175) (lf 8657838175)) (node (lf 3547567) (lf 122060555403356) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 105562444988480) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 9150611976940543574062) (lf 8523358271) (lf 8523358271)) (node (lf 1639370194860933164) (lf 7231817312605183361044) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 86870747275294) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1144050657881211000) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 12617932860) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 9445804907121590779930) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 878304192522305566) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 9150359765465805717532) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 8191237149027105013768) (lf 14832853147) (lf 14832853147)) (node (lf 2089087) (lf 1062957276011003972) (lf 2089087) (lf 2089087))) (node (node (lf 1946378261) (lf 107214061240366) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026781) (lf 774711501327269928) (lf 35738222026781) (lf 35738222026781)) (node (lf 55531981545509) (lf 990895278289027084) (lf 55531981545509) (lf 55531981545509)) (lf 3293455)) (node (node (lf 1297089473536032792) (lf 1144019867797536832) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325151) (lf 1135012667535917120) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538449985582) (lf 999895884232376340) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293515))) (node (node (node (lf 10134610055) (lf 954870333587488792) (lf 10134610055) (lf 10134610055)) (node (lf 129754184655012) (lf 7084324427007554584600) (lf 129754184655012) (lf 129754184655012)) (node (lf 51132995510293) (lf 15972810803) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 103365099356196) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 1144001176099864606) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515699) (lf 7822257242551085383708) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 8781650052977196253192) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9408965512754617893054) (lf 15973351534) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33537050976269) (lf 107214463893556) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 1153051255569743884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)) (node (node (lf 99517413499043) (lf 963886877818667092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620096901296) (lf 806222407751811080) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2105521) (lf 8707863083279293595668) (lf 2105521) (lf 2105521)) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1135024763170685014) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9932529684) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 891809493577941018) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 878296495806578716) (lf 106507) (lf 106507)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 8707529810309797806088) (lf 1761367) (lf 1761367)) (node (lf 70926889361469) (lf 130853695766570) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 9371909845535072895004) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 96767358222348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249018049) (lf 140750642741316) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112399) (lf 954865384912748602) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971869) (lf 8486529189186280128556) (lf 139100905971869) (lf 139100905971869)) (node (lf 109412288176133265261609002) (lf 8191237152325639897102) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 1135032459752079460) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 1466410) (lf 745551) (lf 745551)) (node (lf 16980582645) (lf 8707755000186771390490) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745353871) (lf 1026906486276390940) (lf 11745353871) (lf 11745353871)) (node (lf 417811) (lf 7822176177757792567324) (lf 417811) (lf 417811)) (node (lf 16644735128) (lf 990866690986557448) (lf 16644735128) (lf 16644735128)) (node (lf 141304224653501) (lf 1062971565098647594) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738724379) (lf 1026927928967725100) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 9371720695450234617886) (lf 33539064422427) (lf 33539064422427)) (node (lf 6913040483) (lf 120952453414924) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 129757136912476) (lf 3227913) (lf 3227913))) (node (node (lf 4362330141) (lf 963875882702389312) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 16980484331) (lf 9445426601454356086804) (lf 16980484331) (lf 16980484331)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 878288798956634136) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 6346382606463792283672) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 2023655) (lf 990882084149346340) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122323) (lf 107212987498526) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 7084333436405832597532) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 8117459179931387346952) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 13288996934) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15944730714125) (lf 107214061436974) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 6641611585233067819048) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604253569890156580) (lf 1062957271447273484) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522835)) (node (node (lf 15235063971) (lf 117660831105096) (lf 15235063971) (lf 15235063971)) (node (lf 8657575999) (lf 9372081002112122585152) (lf 8657575999) (lf 8657575999)) (node (lf 16040911023) (lf 7231970434992514236436) (lf 16040911023) (lf 16040911023)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 107212585041944) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 783709904489005080) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509879316) (lf 96766150148104) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523833403) (lf 108862657576996) (lf 8523833403) (lf 8523833403))) (node (node (lf 6641530511650192507012) (lf 810740301231980584) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 9297996768450533867548) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 140746616209416) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841345) (lf 1153052358302761070) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103914386186389) (lf 98965375418420) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187757) (lf 9371729710346070769708) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400242012121219110) (lf 792718206342217742) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375401)) (node (node (lf 125906229469349) (lf 1026937272601968724) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 891787500996575240) (lf 1614019) (lf 1614019)) (node (lf 958547) (lf 130851816718356) (lf 958547) (lf 958547)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 125357412614240) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 96767358427162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224480056518695862450) (lf 1062946279418331162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171595) (lf 878300893853155356) (lf 1171595) (lf 1171595)) (node (lf 11879686313) (lf 711654507863588892) (lf 11879686313) (lf 11879686313)) (node (lf 14967038151) (lf 84671522357256) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672658288700) (lf 1062952873400696874) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825410069) (lf 810742500255236140) (lf 3825410069) (lf 3825410069)) (node (lf 8120639513) (lf 1144000075715575836) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 10334978060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227907) (lf 120959567364166) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 1026922978950807610) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 7084360467899201519662) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040943843) (lf 122055320911886) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 1117019160754192486) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 876635) (lf 135802975027270) (lf 876635) (lf 876635)) (node (lf 16980549861) (lf 122056126218266) (lf 16980549861) (lf 16980549861))) (node (node (lf 1450127) (lf 1116999920441557020) (lf 1450127) (lf 1450127)) (node (lf 1466515) (lf 6420241642551826022428) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 891809492369981448) (lf 8255152219) (lf 8255152219)) (node (lf 139104664395965) (lf 17180917802) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85232590957988797898440714) (lf 1135001673426501676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 855787295844221082) (lf 864777994706092062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772459235) (lf 108863462883340) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 140752387571806) (lf 3244301) (lf 3244301))) (node (node (lf 6510092319) (lf 1026926277485690944) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 8117306064141126238228) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 810731505138958360) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 702645111196188696) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 14898937907) (lf 14430150867) (lf 14430150867)) (node (lf 13872528070710259515448) (lf 882802294994272292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 86870747512862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 8412499009715336232988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555817045) (lf 8781541966586139164680) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358887647) (lf 999920075367235676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 864783493874843688) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081079493) (lf 999920069864292364) (lf 134706081079493) (lf 134706081079493)) (lf 3277077)) (node (node (lf 55528088969251) (lf 126453166161992) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691421873) (lf 1135043453861691464) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248936173) (lf 8117450179329202356244) (lf 17248936173) (lf 17248936173)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 1035935126880305176) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 837753100017549336) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916741) (lf 990866690986311688) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 8781650068370359042084) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822230220957683957892) (lf 878307491728326696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 8412580074508629049372) (lf 1564839) (lf 1564839)) (node (lf 121510666338460) (lf 96766552817676) (lf 121510666338460) (lf 121510666338460)) (node (lf 70926889590881) (lf 120958896275516) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 103364630364308) (lf 1026927929504596020) (lf 103364630364308) (lf 103364630364308)) (node (lf 139100906021045) (lf 7084387488397454164012) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143297191) (lf 9445426598155821203470) (lf 131407143297191) (lf 131407143297191)) (lf 3162411)) (node (node (lf 6641602578041397330052) (lf 1117009265149542484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 16577003528) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 7231862351899992031258) (lf 811059) (lf 811059)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 1144030866671910996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 2023436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007267) (lf 891797393312661530) (lf 2007267) (lf 2007267))) (node (node (lf 10268778631) (lf 1143997877564981272) (lf 10268778631) (lf 10268778631)) (node (lf 1071953480082833550) (lf 1116976278525444120) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832803989) (lf 78074452492296) (lf 14832803989) (lf 14832803989)) (node (lf 16846250171) (lf 103365904662570) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 107213658783784) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 1144000075715379228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701915) (lf 96766955520012) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067261) (lf 108864805060676) (lf 17249067261) (lf 17249067261))) (node (node (lf 120958896808084) (lf 1135014320561684532) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557138589) (lf 94564443029548) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076870067985174806694) (lf 9529802766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1333096278779019300) (lf 138547794247776) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1035945575395639430) (lf 1112496871106445348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121131061) (lf 8191201130125690634266) (lf 8121131061) (lf 8121131061))) (node (node (lf 1206988891270258698) (lf 85771235688476) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953460905) (lf 9150296715071022415900) (lf 12953460905) (lf 12953460905)) (node (lf 14430150809) (lf 7231862342004387381256) (lf 14430150809) (lf 14430150809)) (node (lf 141304224768189) (lf 990900775847247914) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10268876937) (lf 878307491996762156) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 9372062967922403770396) (lf 12953526441) (lf 12953526441)) (node (lf 139652943757470) (lf 882795691481792524) (lf 139652943757470) (lf 139652943757470)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251))) (node (node (lf 855771350710796430) (lf 1135014320964337722) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592315) (lf 9297996778346138517550) (lf 4362592315) (lf 4362592315)) (node (lf 59930565189677) (lf 6051225691885624573972) (lf 59930565189677) (lf 59930565189677)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1135043454868357240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794187) (lf 2023600) (lf 1794187) (lf 1794187)) (node (lf 16443416757) (lf 140747824168986) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570207763) (lf 774706006654812190) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 7822194192156302082076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 103363220307976) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513899808129212) (lf 990899681972944964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 878300895061114926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7084324435803647606824) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 130853695766540) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211535) (lf 140753461313646) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879068287000) (lf 1116999922857476160) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325179) (lf 1135012667535720512) (lf 17114325179) (lf 17114325179)) (node (lf 69826438291503) (lf 882802293920530452) (lf 69826438291503) (lf 69826438291503)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 83572212432920) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 6862900447727854010392) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995625029) (lf 15838576691) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 1062946280089419812) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516071190675) (lf 1116999920575774750) (lf 99516071190675) (lf 99516071190675)) (node (lf 417831) (lf 7084360458003596869660) (lf 417831) (lf 417831)) (node (lf 53332555767837) (lf 9445723832432693313544) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445881521099734106302) (lf 1062971569662165086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4093878285) (lf 864790093830291508) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 1144006672785342504) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820260004) (lf 15838576652) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 138551552344136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 1144050653250650208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2105581) (lf 8707754996888236507156) (lf 2105581) (lf 2105581)) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3260781) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276495052932) (lf 1112518859862933518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023635) (lf 1071941381091835930) (lf 2023635) (lf 2023635))) (node (node (lf 11342651529) (lf 878294296783290396) (lf 11342651529) (lf 11342651529)) (node (lf 11879702701) (lf 9298275989428408090648) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 8117233999950018412552) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889607261) (lf 122057602613290) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14429659287) (lf 1116985075893731368) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 9932275724) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249050873) (lf 8781650085962545086532) (lf 17249050873) (lf 17249050873))) (node (node (lf 6375596059) (lf 878307492936286266) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472861) (lf 9371909854331165917228) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449960547) (lf 11812323342) (lf 7449960547) (lf 7449960547)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1333096278779002888) (lf 1035953271707844708) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1477220814650114056) (lf 11811577898) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7852564565) (lf 8191237158922709663770) (lf 7852564565) (lf 7852564565))) (node (node (lf 9961593105863866925062) (lf 963877533110681628) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 434227) (lf 6420223628153316507676) (lf 434227) (lf 434227)) (node (lf 14363033752) (lf 846751500763217928) (lf 14363033752) (lf 14363033752)) (node (lf 141304224719069) (lf 14764703786) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 94567328907308) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 7895981169550786134046) (lf 16711622825) (lf 16711622825)) (node (lf 8657838173) (lf 11811504140) (lf 8657838173) (lf 8657838173)) (node (lf 3383707) (lf 8707863122861712195676) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552427150) (lf 107215269199936) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 9371972905825460846638) (lf 4228341807) (lf 4228341807)) (node (lf 1639378441399517228) (lf 8117261028144852451348) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1144052853146370172) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 13154803780) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 96768029442084) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 864777999202385950) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 107761266884616) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 1071964475265761348) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1946378253) (lf 954870335063883822) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311931) (lf 8412490009113151242280) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918533) (lf 12616957964) (lf 64328745918533) (lf 64328745918533)) (lf 3326223)) (node (node (lf 2885984291) (lf 1144021520621748288) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751483038) (lf 1144019866924875840) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943847) (lf 11812372500) (lf 16040943847) (lf 16040943847)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 963853892469833752) (lf 11208351879) (lf 11208351879)) (node (lf 129754989985965) (lf 774702703623634968) (lf 129754989985965) (lf 129754989985965)) (node (lf 64327672045589) (lf 15973376110) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523849851) (lf 7305793448880598712356) (lf 8523849851) (lf 8523849851))) (node (node (lf 99516071190661) (lf 1144021518340046878) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564857) (lf 837755299040804892) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 9445732839631948070920) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 17181311104) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 954862086377865268) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 7084333445201925619756) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1099008066820014244) (lf 792714907807285262) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277089)) (node (node (lf 125906229436579) (lf 963886881576763476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1112473779482869768) (lf 1597507) (lf 1597507)) (node (lf 140753462198448) (lf 8781650059574266019860) (lf 140753462198448) (lf 140753462198448)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 1135024766928781398) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821735768226848834) (lf 9933086740) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056371) (lf 990888685380272154) (lf 2056371) (lf 2056371))) (node (node (lf 122891) (lf 783712106397941788) (lf 122891) (lf 122891)) (node (lf 12953460911) (lf 6420178592157042720796) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 693629112224530440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 140749300564010) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 1144006673658003496) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 1026906483659112476) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 846761396367736844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1157564759124410560) (lf 8781713136357328388164) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 6375596047) (lf 954870335869190202) (lf 6375596047) (lf 6375596047)) (node (lf 139100905906333) (lf 9150611975841031946284) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 1135032463510175844) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 974890) (lf 876623) (lf 876623)) (node (lf 16712114405) (lf 8191345245313766752282) (lf 16712114405) (lf 16712114405))) (node (node (lf 783713206178758790) (lf 1026927927893983260) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 756690505747988508) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 999873890375516168) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 1153043558988234794) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85231410240267290920763402) (lf 1035935128222482476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 6641611579735509680158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7181475939) (lf 344076) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 130856648556636) (lf 3326217) (lf 3326217))) (node (node (lf 6509813789) (lf 963877535526600768) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 16980484325) (lf 792723704303091732) (lf 16980484325) (lf 16980484325)) (lf 3293509))) (node (node (node (lf 882795696851320965) (lf 756688309610414104) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538124898317) (lf 6641530511643681980440) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (node (lf 2023639) (lf 11006197796) (lf 2023639) (lf 2023639))) (node (node (lf 29139004497941) (lf 954849991749959710) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7822203199355556839452) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846119067) (lf 8191246156226359771144) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 1062958375522631750) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 1026916381881040942) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 9150368779262130241576) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681093) (lf 1071964470836232204) (lf 130307497681093) (lf 130307497681093)) (lf 3178773)) (node (node (lf 1017911383462019235) (lf 9328918600) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 136347495694408) (lf 8657575997) (lf 8657575997)) (node (lf 17114718383) (lf 8117414150532183326740) (lf 17114718383) (lf 17114718383)) (lf 3359063))) (node (node (node (lf 1122313) (lf 1026904287253135384) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 9150368770466037219352) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308434414017740820) (lf 846751500762972168) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8255266875) (lf 8191345250811324891172) (lf 8255266875) (lf 8255266875))) (node (node (lf 7822122132367603810436) (lf 878300894658461736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 9371783744745506291740) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 8781713103371979554824) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023808609) (lf 107764756545596) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121506572230805) (lf 98962489499700) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187741) (lf 6862999537914772619308) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400238163494748198) (lf 7231817309306648477710) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408169)) (node (node (lf 99517413499013) (lf 1026937276360065108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 999873892053663752) (lf 1630403) (lf 1630403)) (node (lf 958515) (lf 9445795896623801139220) (lf 958515) (lf 958515)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 126453166162016) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 1112511164086730778) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007157) (lf 1071953478673088538) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 837755301926486044) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 7822131141761518780444) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 8707556831907562078216) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672121417788) (lf 990899676335603754) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825410057) (lf 878300894926897196) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1062934181702746124) (lf 140202699579551) (lf 140202699579551)) (node (lf 3252619) (lf 8707854103567829532742) (lf 3252619) (lf 3252619))) (node (node (lf 122606218076303) (lf 1026927929907249210) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 9150395804158429397038) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846282987) (lf 129751902421006) (lf 16846282987) (lf 16846282987)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173576) (lf 1117019164512288870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12175328519692063621130) (lf 122057602613299) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980549845) (lf 8781650062872800903194) (lf 16980549845) (lf 16980549845))) (node (node (lf 1450121) (lf 1134992877333479452) (lf 1450121) (lf 1450121)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 990888684172312584) (lf 6241869851) (lf 6241869851)) (node (lf 139104127525053) (lf 882808892869345340) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008792731) (lf 1135014320024813612) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261234) (lf 7822284265248361283614) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 120958090969100) (lf 15369789603) (lf 15369789603)) (node (lf 3260685) (lf 8781713150650979549278) (lf 3260685) (lf 3260685))) (node (node (lf 4362313753) (lf 1026927930309902400) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 1135006070466150452) (lf 12953575583) (lf 12953575583)) (node (lf 1135037413930598572) (lf 90169885884436) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 837753102903230488) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9150287705672744402968) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 14899634270) (lf 14295916691) (lf 14295916691)) (node (lf 13872528070710259515448) (lf 891809494249029668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980732527781374738436) (lf 107212987695134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 9150368772665060474908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057755) (lf 8191345235418162102280) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358756543) (lf 14765391964) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51131384569883) (lf 1135002772938129454) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 9298023796645367906344) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 14764703756) (lf 134706081079461) (lf 134706081079461)) (lf 3375385)) (node (node (lf 29140078370853) (lf 126456924258376) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 1144050653250650184) (lf 141300197744829) (lf 141300197744829)) (node (lf 1958125) (lf 107762072190996) (lf 1958125) (lf 1958125)) (lf 3539287))) (node (node (node (lf 9740205143286557491204) (lf 1116976279800709144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594852390) (lf 9150422813661565763608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14295916693) (lf 9126903816) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 129753378816036) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822230220957885309060) (lf 107213658587176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 138553297944732) (lf 990869989521211404) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889590849) (lf 122058407919676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 120956816408724) (lf 1035926879670681652) (lf 120956816408724) (lf 120956816408724)) (node (lf 103916399599773) (lf 9297996777246626889772) (lf 103916399599773) (lf 103916399599773)) (node (lf 1108016365720846534) (lf 738668407033200654) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195179)) (node (node (lf 8412526040113757855906) (lf 1117009268907638868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 1153019920025387016) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 90170288537626) (lf 679987) (lf 679987)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 117657073090646) (lf 1368103) (lf 1368103)) (node (lf 125358554259650) (lf 129754385448972) (lf 125358554259650) (lf 125358554259650)) (node (lf 2007251) (lf 990876586591207450) (lf 2007251) (lf 2007251))) (node (node (lf 92919001325703) (lf 1144021517937393688) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410574) (lf 1134990677303361560) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416773) (lf 5682263782215928414216) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 107763951239210) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838725143) (lf 1026913083346157608) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 954848889352650780) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 846758097832804364) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002305) (lf 120959433146436) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 1144013270727770164) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 954857685445673004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925227) (lf 882802293517877262) (lf 1925227) (lf 1925227)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1333088032240467976) (lf 138551552344160) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1035945575395639430) (lf 11006271524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389566565) (lf 103364428267546) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887652997285959254020) (lf 107212853280796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450153) (lf 9297870667660967264284) (lf 1450153) (lf 1450153)) (node (lf 16711868569) (lf 7305649318299359805448) (lf 16711868569) (lf 16711868569)) (node (lf 139105067180253) (lf 999907975236206634) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416393365) (lf 107213927022636) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 9372080982320913285148) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 990882084149297164) (lf 70925010329693) (lf 70925010329693)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023))) (node (node (lf 999886538786652302) (lf 1144016569262653498) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 8412580084404233699374) (lf 4362592303) (lf 4362592303)) (node (lf 68726792429613) (lf 792718206744870932) (lf 68726792429613) (lf 68726792429613)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1135043458626453624) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925259) (lf 1112511166368432188) (lf 1925259) (lf 1925259)) (node (lf 991351) (lf 8781713113267584204826) (lf 991351) (lf 991351))) (node (node (lf 82814444134824463330082835) (lf 783713205909569566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 774704904257503260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853203) (lf 8781496930589865377800) (lf 14832853203) (lf 14832853203)) (node (lf 9335178535360133824700) (lf 999906881227702340) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8043618172539877081226) (lf 837765197531136046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 774711499716657192) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 140749300563980) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 1297089471254331416) (lf 1135012668542779456) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 1144019866924679232) (lf 12819226783) (lf 12819226783)) (node (lf 13503584176538450182222) (lf 891809493175287828) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 107212584845336) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 711652310450946072) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995624981) (lf 15839158380) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 7231970443788607258660) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626131) (lf 1134993976845107230) (lf 99516339626131) (lf 99516339626131)) (node (lf 516135) (lf 9297969746852769595420) (lf 516135) (lf 516135)) (node (lf 68725987057693) (lf 122054918258696) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881521099733975230) (lf 1071978768916922462) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6241361933) (lf 878307492533633076) (lf 6241361933) (lf 6241361933)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1062975421309026468) (lf 15972810764) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326235)) (node (node (lf 88255274414894044026257412) (lf 139647305891912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1144052852273938528) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248919729) (lf 120956211920916) (lf 17248919729) (lf 17248919729)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 1117010364661170262) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 96766955773972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 1153006175592464410) (lf 2023603) (lf 2023603))) (node (node (lf 756688309476966532) (lf 774704907143184412) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 9372062965723380514840) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 8191020976244990836744) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926889492573) (lf 1441834) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 9371900838335818137628) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 1062930883167813644) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751809) (lf 129755526299716) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 2080563215) (lf 102263910105146) (lf 2080563215) (lf 2080563215)) (node (lf 103915996946589) (lf 1135001672419639340) (lf 103915996946589) (lf 103915996946589)) (node (lf 8255299691) (lf 1153018271160598542) (lf 8255299691) (lf 8255299691)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1117018061242564708) (lf 92919941079177) (lf 92919941079177)) (node (lf 180324806475784) (lf 135804584968234) (lf 180324806475784) (lf 180324806475784)) (node (lf 7852564533) (lf 107762474844186) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593105864873598986) (lf 85771235885084) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 483379) (lf 6862945485923151052828) (lf 483379) (lf 483379)) (node (lf 136353804877976) (lf 882780298319052808) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224719037) (lf 1153042459476590634) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 32437673631771) (lf 107213927219244) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 774706003769131038) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922204) (lf 103358119886860) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178761) (lf 8781650099156684619868) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 954868683447631936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 9150620984139798331438) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845590572) (lf 8191048004439824875540) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 878287699444989976) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 1144052856904466556) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302181903) (lf 16577495108) (lf 5302181903) (lf 5302181903)) (node (lf 2040055) (lf 846766893926006820) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 8707745983091911983112) (lf 16846151899) (lf 16846151899)) (node (lf 69826438225983) (lf 990900781484572742) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4093878299) (lf 963877534318641198) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504365) (lf 8486276985408123666472) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 990899676335603724) (lf 59930162274341) (lf 59930162274341)) (lf 3391763)) (node (node (lf 2886000675) (lf 116557561364552) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (node (lf 17114718443) (lf 1062946279015677972) (lf 17114718443) (lf 17114718443)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 963877532842246168) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961380) (lf 774702705234247704) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879364) (lf 17181335680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615723) (lf 8117450188125295378468) (lf 8389615723) (lf 8389615723))) (node (node (lf 117110136316053) (lf 774711504212951080) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 8412553052910864777244) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 129751499767816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841401) (lf 1071986465498316908) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51131384569877) (lf 954870335466537012) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 8412499018511429255212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 81373390077966) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 99517413531813) (lf 116557561462868) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 98415417835528) (lf 565315) (lf 565315)) (node (lf 1007733) (lf 9445732846229017837588) (lf 1007733) (lf 1007733)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 16577101844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 999895884635029530) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 878297595318222876) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 6862900449926877265948) (lf 12953460911) (lf 12953460911)) (node (lf 14967038163) (lf 7231817306008113594376) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792889672658419804) (lf 990895278289027114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910025) (lf 1144021519011135528) (lf 1677910025) (lf 1677910025)) (node (lf 3825541145) (lf 1116978477548699676) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 882790193923571724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162371) (lf 9445804930211334963268) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 102263910301754) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 9371972904725949218860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906726115) (lf 108861181181966) (lf 15906726115) (lf 15906726115)) (lf 3473719))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 1144039659006836836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647179) (lf 2023466) (lf 647179) (lf 647179)) (node (lf 16712114389) (lf 120956614574106) (lf 16712114389) (lf 16712114389))) (node (node (lf 11879440521) (lf 1035935127148740636) (lf 11879440521) (lf 11879440521)) (node (lf 1532083) (lf 9297915703657241051164) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 9127149576) (lf 6376104027) (lf 6376104027)) (node (lf 139104664527069) (lf 15838576682) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 8412499010814847860766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778806307) (lf 140746078633996) (lf 6778806307) (lf 6778806307)) (node (lf 3178765) (lf 129757271130206) (lf 3178765) (lf 3178765))) (node (node (lf 4362330137) (lf 105562445185088) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 837768493180338228) (lf 8523341855) (lf 8523341855)) (node (lf 15906676909) (lf 6936714443421567451156) (lf 15906676909) (lf 15906676909)) (lf 3342661))) (node (node (node (lf 1105927) (lf 774702708119928856) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 6862891440528599253016) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839167571) (lf 14764703795) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1153011673150603300) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 7895990175650529263644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 108860778528776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711701987074490430) (lf 1071965574777389126) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237069845) (lf 1026927929101942830) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681061) (lf 1153029265336860684) (lf 130307497681061) (lf 130307497681061)) (lf 3195157)) (node (node (lf 1351717) (lf 13087014984) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 138546787385416) (lf 8657575993) (lf 8657575993)) (node (lf 140203773485231) (lf 103364025614356) (lf 140203773485231) (lf 140203773485231)) (lf 3408215))) (node (node (node (lf 40134925950983) (lf 1026927927625547800) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026049810447) (lf 810731502253277208) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262509764628) (lf 882780298318807048) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114833147) (lf 120957285662756) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957885309074) (lf 837761898996252712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 864776895194464284) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 9445795890026731372552) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808577) (lf 8781532987974186729532) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121508719730843) (lf 107214464090164) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 7084360466799689891884) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143526599) (lf 84671925010446) (lf 131407143526599) (lf 131407143526599)) (lf 3457321)) (node (node (lf 125906229502117) (lf 1035944471856726100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9127223304) (lf 1728707) (lf 1728707)) (node (lf 1007667) (lf 792723704705744922) (lf 1007667) (lf 1007667)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3473779) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 126456924258400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126458200121538) (lf 10335182874) (lf 126458200121538) (lf 126458200121538)) (node (lf 8389599349) (lf 1153018271965904922) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997285959254020) (lf 878304192388087836) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 7895918118056491204636) (lf 12953460909) (lf 12953460909)) (node (lf 14430036119) (lf 8781343808202534502408) (lf 14430036119) (lf 14430036119)) (node (lf 114852565098911132447113276) (lf 999906875724562474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330428896601853558792) (lf 837764098019508268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 9298185919634883772444) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 1153006175592333324) (lf 139652943790294) (lf 139652943790294)) (node (lf 3318163) (lf 8781641079862801956934) (lf 3318163) (lf 3318163))) (node (node (lf 122608365592731) (lf 1116994971498381370) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 9297969756748374245422) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126030764565946594) (lf 130851414065166) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802157192) (lf 1135033563021803622) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794243) (lf 1441843) (lf 1794243) (lf 1794243)) (node (lf 16980549813) (lf 9445732849527552720922) (lf 16980549813) (lf 16980549813))) (node (node (lf 11812323464) (lf 1135014318951071772) (lf 11812323464) (lf 11812323464)) (node (lf 64325255864341) (lf 6862963500321660567580) (lf 64325255864341) (lf 64325255864341)) (node (lf 8255168603) (lf 999895883427069960) (lf 8255168603) (lf 8255168603)) (node (lf 9445872513900345131228) (lf 12617908284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6862900449933387776138) (lf 1144008872681259052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 864777996316704798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 122057602613260) (lf 15772475619) (lf 15772475619)) (node (lf 3293453) (lf 9445795937305731367006) (lf 3293453) (lf 3293453))) (node (node (lf 6509797401) (lf 1035933476740448320) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 9298023806540972556346) (lf 17114341567) (lf 17114341567)) (node (lf 1957999) (lf 96766955700244) (lf 1957999) (lf 1957999)) (lf 3375433))) (node (node (node (lf 4764803079) (lf 878304192119652376) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 9297861658262689251352) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 16577708126) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583224) (lf 990888686051360804) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 83418980840616371656237074) (lf 1026907585788018718) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 9297942725255005323292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605909) (lf 120955406614536) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204578824415) (lf 1062970470150537308) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1946329101) (lf 1144009972192886830) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311925) (lf 9371810772940340330536) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497435301) (lf 1062970465587003404) (lf 130307497435301) (lf 130307497435301)) (lf 3408153)) (node (node (lf 55528357437477) (lf 136348770959432) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728433) (lf 1144052852273938504) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960177) (lf 8707745989688981749780) (lf 16040960177) (lf 16040960177)) (lf 3359067))) (node (node (node (lf 9740205152082650513412) (lf 1116999920173121560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 864774697781821464) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 1071931485486940168) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1237015) (lf 954855489308098600) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 954848888547246108) (lf 2023615) (lf 2023615)) (node (lf 1135028616763703452) (lf 9529573388) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889394241) (lf 129754989428796) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 990895282651873428) (lf 1116991672963498036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021037) (lf 864785691287486508) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108016365720846502) (lf 90169483231246) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244331)) (node (node (lf 8412490009117514285188) (lf 1135023663659057236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530236715013) (lf 12012830732) (lf 55530236715013) (lf 55530236715013)) (node (lf 111830139851395718072385586) (lf 8781388854094412939290) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p25872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb417582bd050e124c32788f7005600a400f8017011e108442c885d00f2219446a89bf13d6080447f89ba91ab01e400f802b08420bc417782ed088a027404d88d50a3e06bc4e789eb143a1be452049eb8a7216024e7c2bd0052005c100809d0136321464d8ce71956065c0f088de91ff078465548d585de21e40e18a1c90f317442c148658826335a42ec9ab0386275242cc493003e00ac210809d10c23e6443888650df2221433b83430dca21742e885d510f221642098ed31d520904150885691a320f43c448c985e20bb404e809b034921b634186e68b771cb43c982e8850f193c14386690b760cbc19488f7003e005c047886d0c9e19a4191832f004e005c07c88c912e627bc43888d513a923263278669065e12b4191832905e20bb404e809b139e23444b2885b0df2040c4c38fa91191234600b80270c9e19a4191832f01f20ca446889af10c226ac46ac0d711fd234600b80270c9e19a4191832f01f20bc4176809d01361be44f5810311a223547d48a0293d71be419782ed0c9e221433b86e70a3a276e0dd885093b3210c3fe48d18206035c46888ff13cd234633b86e70a3a23fc46849cf804e005c07c8445013a026c7cc84f90206242c4b880d7139e271c47386f9035e147452649cf8dfe138c4f589aa92e327fc37f89ae9217260c37f8964850f23dc222801f002e18cc31b8639050e25b44b88983094e023c4b4897309f2216c03c84e319bd0a1e0148639002e18d410086370c6623dc2228027003e242c253808f09f203e414389d910d227cc4e781e100f232aa4ecc9db03c221d451989d901ae138c4f5c0791919276e4ed8901920222024edc0d71b763224271898f80f2278a486c029003e1b9437385d50ba212747d7490b805218e400b8635040218dc31988f7088a27ac5058a1303c2281c27c890189c639da2ddc329065e16ec436c4a3136621b40e18a068b77240419783290b7621a44d781c313dd2406191832f0652216c4b281c312e516ee013801706460cbc07c85bb0c96276c06b8c148b7723dc48589db01ae009c00b8323065e03e4194801f011e240400b801f065e023c47b890d1216276c06b8027064603e417882ef05da193c04e809b005616ec30885811f0e06bc0e189d5131e236a2ddc2ed05d602741a188f71216276c177809b0386265c2dd820b12a2174c14549db865e0ca4176864f10c221e44388f990df2221433b85d10dc9263e03c8c82921b009c00b8323065e03e400f890b10f2035c04788ff13b5242e013801706460cbc07c832905da0bac04e820d121616ec486885d1f3219f41a1490d81ae0cbc17682eb013a007c00b808f11fe27544c786f906861a0c4f3490b865e0ca400f801710c2035c0478901935623fe03c8c908b7718c4156832f0cca0ca4183802b002e0e941a382e90f261cb43c382c7058a035c0eb81dd03c2215c43a84091f3216ec2b648f7921a193c48188f711f23e6c3198669065e070c42a48f79206193c04e8029003e0ca433486030c12187431a86330c6e18e4483891111fe23cc37882ad122a0efc37386e50686140c2ea85d111ee242c10f86710c9614cc18280ff093a240422b8f6b9ed63d427dfc6330cd13ef61df86771f7704243734fb99e8e1cac4024fb7940e287420989d48213111404e809b005600a400f80170a4204240d24c878c860b72641c09d0136320c6478197190d0a1e00b802b081621c44f78a1912e627541fe81e1050d3ed606a8db69f67129c2904fb1834a14827d7c21f06093eb60b38d009f5705340a88d0a9f5314740d74fa5944211144e18f810dfe19447d24f4f856e3d3a7d3c9c30caa28847c086ff148a19dc371851d0376238a7d2ca450cee1b8c37283cb0a413e8e15b86510d06186a7d0cfa103be07744bc4fa19262078448d4f9f9376077c4914f9d856a0b6216ec2b505b93e6e48888f90dfe240a7ccc87111021bfc4304f97803e005c6a1c125011d34866908d431d2209746964d4384a2094c6a14e8584be3a1219ac2af06693d3e3418f4e9a4339946908e4d84b239327cac7fd10861dca7c9c2590b1616b2652c8430fa90a1e03c8ca4850b0a1417d82868eb720543ad4f918996050216bc2b505ad1b2636486030d893e3e15b867d06812d6618a830f16b13e3615b833a8acf194c10c85410afd0fae2b386050ad90f9e1f582ed07cd3e2e32085629f130cac11e4f87893610827c2c80b0f6320943d84f8387ea108a7c0ca4914421be44e1423f842e160a11dc23b05de08fa545ca8b151a169c53841098216042429084450065091604c82448e3b028c39d871d0f62100a7bfc73d0fcb20543f24f7d87de153c2014f7b87de153c02384028f0318ec30d471f8e3e1e027bcc59508913dde02383ef0806079c7bac7b50ee31fbc3b8477d906e1df27b9c0ad1eaf3d5c3be4f7189a21122051c093014502b604a80ac9edf0c9c1f44f6d892a3dae2ff87d71ed320f440e47b9906a1ee27b3c2e90f0e3d9642187929ec704640e34f618062006c2054f5f8ef620d439b4f5d80c602b27adc7370e8720d43a14f59906a1d827abc8370e893d5640787ef0e7d1dbe412876e9ea7138c314869a8fe71fd43f94f5188ae12527a7c3c50685161610d85849e9b085c2bf4f4b894204342594be18c9619345f04f4986120d1c1ec4f478a6615ca32cc6470cb1) (q (ReplayFast.packedGroup 6 0x25cc43888af03ba30747da4a45813a3e3c0bd86f50e0229146238c2f1305311e33b8987183a1e2a617c3e70bd21b0260ec367069e2272522c09d02f6291442a485b921613dc42d8855120629160df888a90b70d14323831910b62904522897310e222bc156862501aa0b1c3c487231052197a522c70113060e2c44781bf10ad29061c383911407248c380892c90b7216c1c38a03147721c44db8a0f837a22ba501c701130721840df88a090b70d1442d88998f1625ca42dc78b10b606fc44c490b868a111427e840f0712042447b838510b123de48186fb122121663c5883f92e61bec4c1478b8632191c156862503ba1ca632f82c50d3f2344414440f850e289437e89b6850f1bec38089c6821324b437d893a81ff0274014801711ee0a1c207897f055a0c2c07f84d9121604245108729090a13dc240817b148a0d1431586ff13860e241ba893703f6267c0ee8671058a1e2c392883f0d3e16842d383eb145d1ca6510887d088a0274013801701f213e40bd838d10b1042607f890b088a0274394810913f705ec4fbc48509f1042607f8729050e103c4bf8a4511ee1114014801713ee24dc0fd81dd144213e437886ff094a29244e183bf021214ac73c49f792160e241438729148a270c37f8a208e530a1c485809d01362884394838d13863e040dd88e313c7042c4efc3cb03491ca6143840f12fe02747c7899f0e520d1c1a789c3126e1e3e14f83e68e530a1c04e890b11ee103c4bf80ff02f6049406884f713f618c426c830b055a026c163878f0e521f4c2398457141e02fc2f182a91f4d25c6013801712d3121407d490b850e22e404e809b144206fc0da81c110fa238c4e18901821606ae1de81a4834f069c17e81aa81ff0a1c04e80ff02fa22e446a8a21013a14b448048d5813a242c46a40ff92e20a1c207897f11ee0274014801713be3e5c07f8969030203ac1ca887d126e07ec03c81dd195525a647b8287081e25c44ef80ff088a027404d802b004e007c00b88b901e612940908a210842278c2528a0f1f4a3e042e8867712d228ea4f1c75f0a3e069c4eac1b511c51d7e3288fbc81ff25fc0138017148a18ac07f80f3094a049c51086f10dfe29244e18651077e0f9408483e90dce0a7c341839e81ff034418582ad013a026c0c080eb068a21f416380790f121c8c3af811f01fe04140818a0f11c6069430583bd1f0125c6143840f12e229144bf89fb13aa3e5c4f149e7906e1daa4f1c09b017e288437f82a9138525c647b8287081e27ec4ef8017005610244e7897093ab02740be88b901b23eac6d849cf8c7616d42b186110d7d25c64bf8029002e28bc10081e1148125a631e89df0d7e104c2ef8ed28c170f2c30547a99b52056c6ea472b8e561ea246ac09d11a9242e7d58fac91ab3eac6d6440f850e103c4fd844511aa3e5c48548d5850e103c46a887d013625a407480bf12e222e24c9ce37029a35724b8ca21055207044e1496d888a13ea4b4c9fb088a242e47f88b909f6242c2728a20921702746f389019c6e054c6ae48ff888a02740be817b072613e246ac11509651e461dc833a881f0a1c510840f141e129443e879110b3070c4e14791850e103c50784a510fa28842138a450de229241df860b0372238a305c09d013604447d44427863a191415a8029002e1e42207c28714420ad4222809d0926103c17f860b0ca20d0c28f8a491f02267c3788507148a30bc60e83870666311a207c2871442191415a8029002e103c18e842714921bc45228791870e0b6416d84850d9216d42dc81fe884f109c43e83bf14421e441c281bf11711e4618e82a907c5109e1df831d0926191415a802b003e03bc08482db13be1084374838306e217442ea8937133e28ec4ac824108263aa2207c4931442191415a802b003e270c7c08fa50dfe17442ea8a451476109c4ac8677081e1e4443e80ef05b6277c1c8837b082624dc4cf82411d511e460e18a20881f124c222809d01360bb417888d4850f23dc015801f002e193c14384930f221f5420784a90c6e10844b4885b011e19a44b9807905de0ca4432896512fa1be42c185d1130d103e3ea8791050e124c3278445013a026c4b9840f0c6a19a417682f10652259448586f911fe261a207c493081d1f6e3ed88039032200a207c7d512f200ac00b840f12e625b43278445095a25a419783fd0cd218cc4c184f909c63c1a3eac64f0c720c8c334479180520af400b864f10b219a431a82010c6e18cc30e86090c0623dc18582ad050e193404e8971139e1f544ff89f30de2078450183bf06861b944c985bf0ba20d4c4fb82c5041a3ee43c847d591ee0a1c32788590cd2187431a86330c6e00a415e80170402273c4b8844509f200ac20786030616124c013890114661bc451b83bf0dce042407c88750faa3e8414f83e89203111427c84930c9e0784520890113c61bc44f383bf1f7524060f0830b057a009c00b80f912021f56156864d020a035c1648dbb0f0e149c39687d4939f00ac00b840f139d25c60158017081e25c44e7c9ef1432078452089d492e3273c0158017081e1bfc4b88a3303c2278c520c3fd1ce127ae41e875e939f111427c802b002e103c4d789b71376271c0f084e31cde0ff44d5481b8e5a206c2ff47d58faa3d4247fc67711ab3ec4373485d85de0bb437286110afd2166197832905de) (ReplayFast.packedGroup 6 0x3fc10386f502121a2c0c18445013a0aac48a827d1116109c1c380e91f1e0f9c27d89a711fe3e9213ec6f5122a09f44c38345071623ba155c327077e0aac1c683e485570c9c22286510ebe0efc33b84a50c161b941f4890d09f6177c35f427d813a3e3c37a8029002e0c9c1f383e5077e0eec48a8987134e3e944af827d069e077412081fb1c9d081e08480ff040e17c407f81830212240c1038575064e11140148017056a18fc4458427070e03a41f382d909f60aac44281fe8be3240c4b985f10f2209f44cb8db1125917c61a2838b0f1624b22bac327077e0f941a2838b070e2264496420781fe240c18c81090306191c3c289b70ca219dc10385750cbe20bc3938777044a075c2f88973100224b42dc88648be3075c22282b50c7e0c843c982d901d203bc52084fb03be1afc2da8a188aeb0c6432385f10c3a18843118625143227bc4b985b5094a0ad419080ef0f261afc0eb8479044a186c3b985390e5a28747db87fd0ae9215611282e91eca1dca3c9c63f05b9081e04d8207041a082c50e879312a11e166d48a06855709347d282aa8caf05bc68c41098306242c07f8109118a235420788f3077e195c42a8651064e111404e809b0052007c1f283e9034a0a7c1cf82b5060a087c3c286e90dca1484308849b0af92356090883e918b22bc37d88bc907f231446a4109921603fc20788f7013a06041a28385071220fc3c58108921b194422286030c121b9c4868520921703fc20788f3077e060c193890b07c924ee1e28656858f0ab4163492980ea04aa48fc6510cee1b8a48dc09b055202fa488c83d0fa1231604e88c491df1e2c49f48c582be052c0b18d1891170ad41c3831d0c7e0b6a442c5b50d912196150826a90b701e443248579086209a3c9c5d107920a2a362c8190eed195e04e82b70d060d0a16fc08f017d09f614f826d0052005c14f85b7040209a20c1c0ff0052005c16f827d0306240c438892d06320aac4a18657081e0efc42a829f12a2082c362826d04d20f8c2db831d04011b16512861f081e191c1a2838307120dcc41f88af132e0ab406a83ad1ece0b1a32bc92d055621c44818029004e005c33b85b90d8a1afc5208a030c7625cc45780f30402286406a81e111150aae4798a29055636a20c1c27d05be03fc37d86f512fa195c0c18fa5110a24fc1c5885a8caf244447782ab871616e4364418392fa0efc07f86fb04fa0b7c323809d0632060c49d888110aa25741058657131e0aac42b875d0e5a1e4c17483ad13460adc1b9833a90af027408f81bf01a205f445e42ab813a0aac15682af107e268c1c1833a8caf04140818a130c16239a0c1c97d0cee09f416f80ff0cae00a40138017030612bc31e84270d861afc501838b0b6a03cc447885703f6246c7d080d51b79060e4be83bf0ca219dc372827d05be03fc30588c5030618f42ee86be918b0efc32882b5063a24320c1c09d0052009c00b80f9118a1b240c185b90b6a24a444781fb12363e8406c8dbc918b02745018377071624a4447891f118a246c06c84e5025e36b24bec0ff0e021bd413e82df081e248c4e585b90cee1b141ca898284fb03fc13e8da912fa281e4e58701145125f607f827d081e0b7c33b8531120621c44db880112e618fc3618393141d25863d38859905a20aa400c35b0f1514c607f840f049a027438088f90a6225943c58345069e3e3c4c54531863219dc3288647088a0ad431f86bf0b4216d47cf89bb0c42197c41487230ff2154429885330c3626fc2e886e50dc60f2c24b852084fb03fc13e88f71f520d1442c88f3063a20024a1c1050206281c30588da91e7221451486ef1449221637d86f51499215604d8297191920061df87828f0b00a400f85d10baa087a3c1c2a907d109f607f82df1f520d141268029002e0e341c3837703f621543c1827d0f1625823c1c017004e03cc39287850dea21c43c189728f0b22144c3878381aa07744454725915e1bd4460427d8ca20efc33b86e50f1616fc18c86470ba217544be8943041a09041d6827d0f061e143968725104e200432f85f10ae5222e04e8dbb1b4a056c6814855802e009c16f8fa9071a0e1c0798855111623cc06a88d491ff093404e8029002e230452683550d9216d40ff8a3703be39a46fc815b1a450b7e07f8657088a0b7c27d84af11fe05e47cd8fa985520f9a7cdcda91f3636a443889b71452182c7d3c1b711b53e9637a829f127d23fe07f82df088a13e427d809d11fe280c0bd4d078052005c3808287124618fc31d86b7040209ba501c38d072a280a47fc0ff0cae0b7c257844509f213ec04e817b11fe0d141c68da91a0e3e6e38088611396182c6dbc1b9119936c61a7878a85bf03fc242848305bd36a637a86f7136d341e44c8902991b17541424791813a0adc3c84c898cee1b02641c09d1b6e37e40a98d22948b1ddc40c882e90b7216c49f4a3b856a0c7416d4287948a0a1a42dc5b904d90b7e222809d10b605ec27e8f8f05be28ec6238a4507ce320c0df829f111d320e14f8856988f02740bd897310e222bc4cb80d506a2341c0a68da8947702740bd82b505b60c7451d8a458dea1c044e589230cee16e436042df813a11140bd84fd0052005c1268a45056a0b7c16d81ff063a28ec37a8701139619dc617c5b50d812916126809d088a05ec27e8f8f0052005c0fd8a451206))) (q (ReplayFast.packedGroup 6 0x182c3458eed08463e646db89b690a312c425687090c6e14c20d5c445013a026c29181ab0a3d1976222809d002e007c04d80bf011e0c9447f890b0dda17843898285096212cc32e8523035712740d5465d813a026c0d388d511b6214447588c711c606fc324866d076a187c18d865d1112209c4148843107a210441d86d50a521a6c1a28181090a05ea485c4451dda21c429188d511b61bc447548ff877e1c2c1f448f3813a23cc68988f982ce385219bc2af066d23de17882ed034921c604e809b10e123ce0a681511a7923be421884091ab027404d88d51c2e06246c548d5813a026c0c681951ae5103e20789c2913313040cb813691030bf41f446698cd2060a43ec0c3026d21e63cd80a28f5f20dc3d74871877a0fa417881a4907f04dc400cf590e6d1ef605084010f371d043d087b68e5b1ef44128746813f1f143e387c9106a20dc40a87370e8a1d9405780ab0002002404f82410269108e365809101361cb40848d8f1d2a1e6c2118ef308aa164413b85cb102e1fbc3a580ae8f37027439681091c3e026c0c48d8e88471cb408485d11a8e027470f814d0136363c74a80910056007c2ee84231de23b6412c844f00c602947ad80aa8eef026c646472d8ca2111404e8017004e026c3bb832d0faa19a431b80bf011a13e425680f90c1620fc0be872d10991e4e06b82c68f13210c3cd4777813602fc04684b10c161cb44ed88708e5b06dc0e188da8e5328940e188808e4b0e941d389468cc3191c330472382b636aa2ecc09d06f63e3a2c0c2170b010a3e1dd828e884f035c6ee42d98d3e0b1a147c213051e0a0213ec64f1f7d04be09781090052005c13e8325054a0e2c1c382d9084e17b216cc12f04fa0e1c1c58109054a0c94014801705b2109e2da820304720bec1f44397855a189439442d9821209f4152812f070e0e341c583250be2111c0158029002e0fa417d83bf077608e439285d9040618ec29c856308121224240883e84fb1ddc08485f1025e111c0158029003e005c0c186510cee24ec3c982ed05ea0bec17e83cb0f1221e413e86e10e460e5c21385b9053609ac31e86bf047a07c47c1840b05b215143964723821204bc3bb85f103061e4c1e5878905fa0e54400427d821204bc3bb85f1030624ec391879307961e24157834510fa0e5c501827d0b6a0a9c2f6487d8b720a6c2f648798ca211142e88879123e1ff624d85208f130e4c3c487fd136e06d446647fd8e0206cc46d4793805200ac2228447021204bc2f881830cee194437285d10dce1e4c29084970ffa12743bb8801072a109c252887d0e0222167d3887090fb260c4db47fd8cee194415a863f0ffa186c2da8544900304242f8818312761c8c15786770eee04bc1a28397140609f431d85b50d7e13dc0bc84b306570cac046812a8ffb19dc32882b50c7e0e4c30d86bf0a8a13ec24081f307d509f63fe8701137609f44b247fd92e6286413ec62503c609f23c9c1090be2060c04e809b0c16069408584b08f1322bc38088a08eef04242f8809d013628843bb818313861e2447183cb034a042c0e1887c8f1304242f88a210eee06ec4e1478588f2186a3bbc1090be204bc19282a5071a22e451083e9077a27523afc3bd07d109f613e87298c8e0c3c39442d9888a0b62392c72511711cb630d84a10d5612c4255812509210b6623c84fa840f0f242ea8213051504be09787d5021204bc15a831f0c7e0b6c103867705b21b0c393c48509651c8e4cf898b0e02265a097c109025e17c6327832d1f7d04be04e8f8f021200a400b82070cee0a1c0978293053617c410187270e5a1c044cb8973143224b439189508e5b005c0148203131625944a489bb124609040f1834f1c9d1c9e00b80290406267c4bf8959138628bc49b872384820d1c0f18e4e8be318ec617457585f60bb411e4427888a009c00b8574825f04241038287025e11140138017084e15d627d80fb107e22bc45087011171109e0978427013602fa213c09d004e005c0bd812501f1081e08482ab03071e147c0412f813a04bc27b8180825f18f404e8f8f021200a400b8183025e19dc36186c112e2109c4cf897f11720d442da85b9145e081c49b44278ca2109a097c109025e3e04298c64f084f0cb4334412f82120c9409783e58c9e19a2097c325088a0274510899f12fe22e45248351054a0f8c1de88e30a46142c0978e24830718f4084818305570a941f34287864a0efc15183e283071e1433b86c312e2060c13ec9730e0225920c1c7850cee1b0404e8f8f0052005c13e8997115e26dc1a385b50b72080c50c8183125909f604e8f8f0052005c38082871142093460e85b51376081e101818383c6320a084c09d01fe191c0c18109040e1c0413e878511f219dc18c82ab1f1e262c16c89650c4a197c41487230f12109c45083e506a218f43c58286884f1894380809d1f1e262c15788f9063205ec0c080d11a0e077416443e5935e25942228027002e228427d80fb06a2139406c8dd485b3111415a863f06420b6c36180e901de13ea155c10901fe09f43c286770ca2081c38088f9030611140158029003e005c1558965056a18fc190839314820e44450853109f611e424284a50c360b744d98421135607fc29c89bf0826378c0af8d5885570d1418c8647055a18943c5865f124620a42dc87230f120b140eb886484fb) (q (ReplayFast.packedGroup 6 0x1fd406347d38fea1f4a3e1c7f50f851fbe40c87fa8f8320643e047e9907a20722c9c83d0b251c6641e87188fbf20f441d47cb907a1fe2261c84309851e7e3f7879e8e37209438d4753906a1d4a38bc8350e2d1f2641a87e88bff208c2ff47c7904217fa3e2c81f0bfd164e403859289871f7c261443d8f9210f23cbc7c708791e563e5843c8ea71f1421e42e98f2e0ba23a8c79505d1031e3a880c68e9f1d4c06347198e9e031a009c71900251c8639080128e371c6c00947178e2e004a4d1c09d0136069a4cfc44f012a3d72305c3f30c15160632985808e530fcc39442878e160a1a4cbc09d1f21263e18c8b58847f194c11f4143813a050a09fc09d027d051604e8144828f02740a3441f87ea107a05ac09b01691b8e32886e286870adc1a14341856e0d02375c6510dd51b9632886e4828302740a0446187ee1182374c6510dd1033e15d80ce85b70ad416d45858ca616122bec6530af922163298f4c8aff194c2bf45838ca6160a212c3f5084910861fa84208a8b0fe42a2440787e6101a206c3f30819102e1f9840a83ab0ae40ea44a18caa1282307c60f1109262e38685f082131bb408449878c8e2f8240ac46309f51fb640a87ec907f024c0a980c3107e029a4b8c4c912e1205e3f7881683b3076406d4409809a0fcc24084089307013c0ff4855808209742a7871c80cb0194033830490a3214403e831710a925fe7ca82248e6b1e8439a497d87e61204029840892e71a54276420580be21420fec2e90bfe3da43ca401b840a006c0fe4971898e186a3ccc2e90f561e623b1c8370ec5259601680f892bf211c42c86588fc7072c4f387e292bb0fcc204495992b234540a88d4a92b305340b38e2292a31cc439cc8370e7125261f980530815251e4dc89cd0dea27124a1c6810cb924fe5b38b630dea2daa416cdf108d63c3a3bdc82d0ef50cfe15b83c3067d24de0b2814f02d23462496c4330d26248e29684ec922b0adc19f481d903a17fa486c0c901f5242e01181fe8eaf00942244083906e1d5a040c08300020202481c73d0eda072a3acc8250eb120b641a87ac8fb320b43ec433d856e0cf23b0c761106a1da2480c44911e716742cd861a91d70fcc026840a8fa327ac3e848c7898a231c644852291cf00bc22446e18dc2148a471c67d0679236e1fc861a90fb0c9c1f045278a4e13b221bc437086621f2246c3f309191d063d0874091ab120427d476d902a1db2466c8370fc5231e26288c58db6148a460c09d01923e4245cc0370145228632a86510a3d221617b86190afd21c6328866710b921b611a808e90af0af41004851806e01fa426c14d1012030c41f4765902a1d92357c6a50d5e186a425c6670961210640780a290570aec15c8032901f3d542d647bd80821ef2246c051091a1022404c093007a057c05047cd841a3d1a3bbc03d014e3d542d547338fde203a394c05308191c9622185208dcf173c22446dd8ca20f14436465d8ca21b9a305c04d0819103e15a80e906420b6a19dc09d03570adc0d5428f8f9a10f20d5c3c3067504be04d828e81ff2094399409f918a22e2048c2cf047500ae01580910e2204bc776402b813600ac05f8091002e007c0d588ff064e0c94047402b8056027404d81a701fd02460158445013a026c04f860b034e147c04889c7144a103c52686f90cba3bb22b6c8571081024630586691dda061c01585e10bca024404d8eeb1d1e36346a08ee90ada164422a80af04b216b43a28837101115b604d856c8cd31bb4097460b8c163bb404f84450a46235446d88cd0df223aa305c09f088a026c29188d50bc20a142b688c6881f1ca44e340ff91aa239a04fc02b013a026c04f8705138e28940dd872913c6239a04fc017003e026c04f88610c1602fc428808e813f3bb4015809f01fe04bc4e340ff9dda026c38080bf011a03fa04fceed005604bc512402b81361a2c015809f081e26dc334893b0eee02fc04687251206108c188893b132e0d34376870907b228843d386470c3e20b4415865a8cd3027c20789b700561a2c222809d013628a436e86f3034e19a4776440f8056027404d840f0e16240436ec09f088a236c29188d4881f1b74015409f8056027c20786dd864e0fa41df890a881f00ac04f8eed0dfe1bc436e868b088a23342078fb311a91b7604e809b021621c40d283cb1395027e015868b088a027404d809f034e042c0d286dd077a19a628f865d894e1c5204fc5e50bc21974015868b088a027404d80bf024a027c29185210e16129446684f9038205f4444409f81360a14463884b0cd23a3c04e809104ee38746a28eef1dce05342c584c108a6027c21e46698136363232ec02b0d1611140dd81b511aa148c2908445013a026c252870b09f222840be8125017d15b67478d8d04ee3baa0c1c09d01360ef408881a480571a2c222809d002e009c04d865d10c2069c46488850a3e19540158eed0cd2060c31b863909f203e4479817d115e1bc4460402b8d16111c22288850cba218404e809b034e147c24e81a507861a2417d82f50936125c32a802b0052005c00f80270bca178438a85830cc6128c30d84f90812151447980bf0ada023c0f981f101f20e640be8c471142070c42648858cba2184471860b0e1212c2430c861110a26da430c90d13b62182486c1c31b6d238e32e8017003e026c05f808f10a2) (ReplayFast.packedGroup 6 0x1fa822c1590149410e0388f82a083013c079471d87de1c7281fc3f51f9e3e1c03780be940701645018736a07b02ec6bf503b830e148241dc83b026d40e60b690271efe13aa81bc4bd09d940d62518420a067018c20c501fa03e028a818c0411ffd40be3668514a05b203c053502b80c6105a503c4bd140d048e09182cb01e540a62c58248a04f00f40b680a0a04b017c20b502382b6408602080a093cf0fbc020846b02da028439b873b0e7a1d4c3d887e513ce10127dac1190296030c06e87550e863d647da501f84b2395280ec7d503f5406e31086588437174c10d857e8cf713440a146798cf219ec2245019816606b280bc3b50da5405600a80230405404e312865ea02319cc19b500f8cda1b4a806c62906260d7c3c9500b8dce1b92804c393081d3f9e31f840e867f04f419f4527896e149a7bec095032e13047f380aa92ff1cec39c87b11efa25fc2015007898a1122802c03f04ba028a392c00101410916392851f07961b920e7c1cf041e09124bfc05f0e621eec03e807f08320c5c4bf49c7938e1f32801c30b03c20b141128fbf8d8a1e323e5cfbf11c51dd611285510f961dd270fc0391c3d400601b8fff82ce0282099c77d0e72024c2c582590f2e02940518133000a092274dc25d1d353ff638d873a9ff706240554ff98fae125238cc7190ea13fde02f8c1d806e30727fac1cd03c93d5601b85ab1eaa028a7f9c4bd0f2d21b6091886c9fe3114c0ca80ae92030fd4480477b808e1dec7be4fef8e8602ba7f6c7431fb53fae010808e9fd313440d648578a8e215a7f3c74d051d3f5e3218fd69a07340c2894fe58cfa24527bacf7503c9039e01980e704053f8e01080f89fc314e430d4fdf899e13347dc4fdd808e153c2024fdb80c6113c0554fd9893e10827ebc1f71f393f56289849308413f4e2c582449fa3051471281409f9f01a47e6c3f51f0d3f2e347852d09e13f26187865a9f8f09dc4cf4fc386020a0a3d9c7b30f6e1d6c39a8fc301b93f1627e84fb0c7a19e430d4fc3801201f27e0c0c31ee13efe1e1814496b301145ac4fbd8fbe1a627ddc0730afe107a7a8c1950a523d42269c4d509a63ee62aa855b0c353ede5108f470e9a1f9a7dac059086d3ece0c488548a8308642a081d49f63061c4714f99809a0fcc475895d0aaa28a47cc8a249f5f1ce44044fad831a208a7d5c63b0ac93e9e22887529f4b0c8416d4fa187fa26f27cfc02d0182080415e80da9f37131427d4a218a5228827ccc4d508913e560ba80c902893e4622481450d0a0cf27c0c7310e7222627bcc1ed00653dc60c684c1026d07660ec8716983b057c60e8e1e80d701ac03683048fa71f4c3e34f699a8e11224bfc20d12fe1f32244c457092a11cc48887d680a30144244895c93df12f40c489ef026d3d9e01182009cd323cc7344121824e04841824f659eae02ba7aec3f51ef13d467a38f4d838e1db43a44d438092350a7a5c07306093d1e2298f46886f062421b80aa9e93030c06e4f47832a02aa779c0c90092121409280f49de3125c2304eef80c6113c0c4814d1db302ac7ad80a09d2b1654734c09d1ee138961e187a09c47016403e4d8f9b1e028270fc11900f937e610983c1051137563cd89ae9b771d6c39e4db7832e207a6d8c325047136a62298197015d07a60f480329b4b03cc32280f49b1f1e6c2014d4b8e8a1ce40514d478b32165c30d48078186054c4034d1584a2270e2c881cd1385341e4b8861b0b321122681c7970fd532361f98448990700b40ff49838abe252207ec98305b503de07e801901ed311e269861a985f013c0ff802d01e930764a880a097c311ac06e4b679eb6267a41ac73f0e6e1c7c3a1883496b311ac200431f863e191416d4a4d9eb6029a375c3c50d061baa524c5390afd10d642884350489290622a827710a110f63b2843c945316642cb8a2588f6121c30d4a21896e13aa50ec7b714271d040504a0f8e6e0282503c0c302ae04da501c743015527be3b28749015527ae320856a93cf168c27749db839a09124eac6410ac9272e24d841e938f1fa43ff49c384ee09124dfc4b7051d21260e880328f3b1e7442449b782da00f405349b3887613b22b0c5590ac2186a4d7c46b080926ae31a85390ac9269e7ac84bd026e00443a9492d8ade1b2c2e348e38192050244cc03701412176260881e90ab0164055485180b202b2426c06f0169210e291883f8d060f1419e483d832e201c41dc009015520de02c87370e8602b241ac0ad00160912412c03710a11ef604987bc9047025c426477781261dda38ec0410e39208632a8f4a903f00f441f481d87de215240cc1691259201e04b88988f9b192c3e647fb8ca22172124c09904911fe63258f468ae7192c2b9440187de1002125c0990495091e04c8246880b0fbc202440387de100a24ac64d09291fd63268f508cb7191c32d465f8c8e197a36ac6490da91b5e32486d68da3192436846d38c921b4a20ec3f1083904d604b81348277025c09d4139812e04e220ac3f10829106e1f8841a88330fc420c4137812e04da057c095015d0b1615682c485930ab416440ab812a02aa20bc3f1082d1eae1d28f488143024c05040a581260292053c093014d1e8615b88e28e9f1eac3a7479d8f561e723bcc7ab0ef11c863d087208ecf1e843b3474d8f421d323cbc8370f2d004e41b8012818f)))) (q (q (ReplayFast.packedGroup 6 0x26c155899b074a0a643d1878911de0cec51b867320220cd436985bf050a25541208277126233ec6c4839502b622ca19dc28705c626ec155899b05321e9c42c8422850f0b8c4dd833b050d108e0978a33040e1bb4211433b8f4623bc3d38859013a04bc5198f8f13360e9410386ed14320cec51b84238e0628bc18a866086ff121416d433b840e1bb486285030a16268c46f42e3840e04bc3888a32855704bc5198207013a00a400b837f0bb23e3c49882030d66348214cc12f1466081c37687ab12f228641c981c111650a1e04e812f14663e3c4cd82070dda0e941ec8311062a241c4c58a2e830704bc51982070dda1c1c0c18a19146e237c140c3b1218504be097820705021c2c4dd428194323a0c50c812f013a026c0dd89e311bd04be09789bb05020a1c1b1829912610a1e103812f0d161c5450c89bb146e19b4376828705c60c4c43a84a9094e27cc5058f53209e329441c4299868a0d7c51d8978850f081c097868b0e2a286451b89bb07561bb414389f305560f640dd8298855728dc09789bb075619b410386ed0f461e9447787df21a63d4c2858299868a0d3446f833b13350a1e2228286850304bc22282810c3e18a451789f3050f128c254851f10c10a064838287116604bc4dd8311146e0eac34582070dda027404d8281068a0f643d188ef21a6140c0d38a190a16237a143c12f13760c4451b83ab0cda081c376836507b21e943ef869b09ce2862140c445013a27ec0c0412f825e0a1c4aa412f946e19b410386ed013a026c09783bb120e1c4c14b8a2f050a0a0430f83190b7e0c0432d882711de1b4c36883b70a06432a143ca37076a19b410386ed013a026c3898a19145e187c14389070632196c41388ef0daa140c285850711be282c1de8111035d0a1e152802a840f0a643348a33040e28dc3788a18840f0a640848207064a0efc1f4829902120a8c103c93b040e0a643348a33021226ec37e8a2f08461f5414d8398840f0a643348a330212111c04d879113360aac51b828713761bf4517820708461f544aa829b0b7a34ba143c2ab146e0a64143810885570a643348a3302121bcc15589ba8f2319a4519893b0f2228dc37989baa1bb06cc46f50dba09a25e214cc2991dd93f2650c8e83838621d272bc4a901e534ae7af8fd285330a64150893085333aec1268447013a34ac2de829912aa09044cd85d91f1e19f41a18979068a0ddc17683a3137609f41848a2f07b218947e4429985323bb2695ce571a5600a400b824d03fe0a9c7764e5784a2094c6b54d2b9d06395c12c8d2aa1b3082c11250d78c560b1a74dc625058934be4bc8029002e24c41018241069e393c74d8d2ea1ab03a40bd43378f120cda6bec2591af9434e37990d18cda1b527e4c9611f91433e12c90cd81461cfc3998f929407280c44c437f813a0dfc7c750cb835e237a864c7df10513d9622a8f65138542c622a90b08307027404d81a7088a060c383851ea18f1ad427e428b86020a2a862c6730da93e0601b80591f0201fa861c6730a161b5221ac7370e861cfc38f843490c3268c43050c186460b6a85fc3230c723e7251dc1ef053609a24ffc64501e228ea45ec259014d22a645484e509ce27fa454c8a909c622f285ec003026d42ee24284aca15342a428950b982ce029285bc6bb0c350176262852280b7016c02e505d88a6417285ac1631ec50b5e19082d690db012c43650b1a16202b2859c49b20f9063e220803280c301840c780aa881f18e4207490d809e1214167890c9217005448550b18e96205c2e550af8046159c7c150ad80d23e0a855c5390af942a63f8874d0155429e16781faa14b3dfc05250a38aba155c30d50a18d2a1624816509f87161b220c9c19310a9427603785771f05239e04e84d50672239a849c44f2125426e0ff801b03a60b4430d5099897a054409b509782d214a425b8972a12b01042004fd5896e1f243a185291e8e065402b8fd4a1271ee43a18063205602ac249903a839f073c3fc5091888616cc27f508f80be1062846c1491029422e33f900a942713b450987e6a113185c3028539081612422f9c801014111de0378fcc88e311dc2f98470820f041c3fa508789c618a423b50858cda1b427a5c0711e95420e41e8736a10306740a3507f80b2307283ec4c50a3d41ee0ac883ca0f304942595077904212aa83ac05f085201f202ec05d0b7541ce226841692cb013c4b28202a0e30894522865ea0df126c255447388ae11ca836c3f5089141ae0a69020a0d301bc210506783be07841b748e791ce0512832c69f0591418e02780f9005a0802830c44f2055417e02f8716a0bb065c42a4b8384b6029a5bec6bd0d76158a5bdc17901ed2b06311865a957b35fc6ca854f1b390d9e2b0872886c30d841b3835517690d761ae8b77157a0d1c5604b7786ba0d2c1a88b7696eb2dd475b825f1d312dd612c82551dfd25a615a82bb12d10d7655f8b7506ba2dea5bcd05d17062de41a38b7ca0bb41745bd835316ed41761a6835f16e93a1612c8e849d8303bc760505b8082028a82cc6b50a01415e2a78d50907b3d643a18453107931e602c806318f1363e0208d8ea0ab043c01950538e7a029a760c64505b9396612f825d1cb13996760825b1cc94146694854f1ac9413e28387f4a09b18947e4504b808221e4200504980c6016465d504780b2) (q (ReplayFast.packedGroup 6 0x80a401c803105d1dee3bd89da9fa70e3c1004fc385fa3f0a3cec54f0f393f261de838907c13f061af85d89f6b1df47e94fb1856a0ae41004fa78b1616247494f9d8b0e16b27cac2b50572182430c8563040108d611a822f06093e3e0b981449f0f05e427d49db8b16094c4ed43c187820a0a7bec51d0e292dee1678b7a9ef30f241dd87149eeb12f47ba400b8ee203fc0054f7582a213aa0d1c27f034602d27b2c7f30a5d3d7e26584fe9ebb06342608512887b025c260843d11653bce0b18ef29e9303240b990409de711ac5104ef18996050a681c4b70a52340a61cc097187127be26889ee9d833f142244e9b877a0f82741cdb709f61aec4b84dd59b6e1ab44b84db789fa140424189709b13132c7ca4d2f87aa072267dc15f029a059c6d64ca583f23de2641c019190531ae15a82b90405316e0ce80b50042051a62bd0910b791e6e053879b080124de49b8b58884b194c2124c519f9a339a624c1671441311e2269024987b32dc12a8cc4987313043a94c31859e259400d811504420202616c4b70b223e9a60fc1191c3e002406d4c1b8982063409c4c198d7a30260bb84cb09f92fde0b98fb096ef03240b9804f059e03ea51dc4d5188d004e0098c3e9467110c2de40138176004a517c01d006207ea4f7c0c9028d26be3218f9c934f1954088830493370e6409e83a08027004c60448c1859e006a3cec0470f39204e12f90a09003114c7be4437829610da3ffc15113dd1fde04b89a68f2b09dc7b2436186c22dda3c8c4c11b6d1dfe022899a8e9f113c3c845d9861e1762103c627040d1d2e310865e8e8f00e47da472184be4112091c04902451c6e1e39018818f0acc06345fd85661d3a2fdc045135d17de1878e9a8beb0eac86945cb889e40ca2c9c3b1218915ce18790128aa30ec480844e1899a3bc2261c1a3079202d2132c3211d8104c631f9008815f18d42984013987e1384132859518d6115422185870b261af42d0801300820fbc04a85fd0bee17d42fd82af056230c413b824b0efe1c7c3be87b10e7e1d2c3ca88130146408405785cb04a20524098850d09fe130c23187f70aa21012132c5930d7a099402083ef012a0abc15885bd0a8e177c6358455186209dc2c8824b0efe1c7c3d8873f0e961e542029021015e04c42b945938e8e138438d8c391892164c0208c1b185a027426582551eba1c8207ec0fd00351d9604e84cb20d91d1e624874700820abc1588c3104aa16440518f5f04911d1e2ef8c6a8e3731242c9804107de025415982b100c6113c38b871b14321cdc3a3814902d6028c0558c1304aa061c4608c188e43028c635873f0b221c7c15782b104aa09222e1c1751de5169608581ac8b270acc157814d0312408440081348ae7118c4ac8c1e8a2f1d9439e902089c3004c62b4419832a14ac366851684870c741f44013802631ac22a83ef012a10642708243017a30f2270c24307de02547e781671432018c05e8c38883312dc8188529032a1cdc3a187c90ea60b9605785c30a29090e1f7809517ee01645174013802602f461f40138b7e01041f7809505660ac45198063089e1c5c38d8a190e6e1d1c051899f002610a45fb401385620fbc15980130f761c5c3d687210bee0b942fd8401080610642708573051e1ffc2d282430b2528ce628804107de025415982b107ea28cc7c38bf718b6016422984b70e2e1c6c390828f0e6e1d1c05180ad048630c251bc6430ac528ce1f78057145f059c50cc2b3056201047fe9020941701241fa809d019242bc01949ff8a722212156c2b3055a00f40b680e093f71d6c39e880893e7013c85349e38082375481349bba12a423481049b787de1ef24cdc2b3055a11ac070498f82ea23024bcc4c509f12566265817709fd255629484b7207124ee3f38741204d24de3cd89b692630394019492d80b23d1a483c4b709d9237e22488db87ee236a459c14b1f8121d608c81e582963d22005c07b0016079242cc49b139624b4292484987e212dc22587529073151c20347a7896e13ba3d2c4531fa91e8e026895c8f3b3dd42014791885240aa359c19508a614a425b90a88d4b126c256469f88a602aa34cc4b71f4d19a61d88673066a1e7436945d99d361a7c82645d7819204fa211c3f500e621221aac49d0a410cee2eb844885c719c434d41838c4e060a155c93712b1041e2848106853319140778fa485171884143c3190cb5081e1b481af83c60b120c1c5a70ce20d5c34c412f813a081c376812f146606bc1a28f8f13360a1c4988349069e0d544dd897911661c3c0c189ff1fce28bc42389f310ea216418d8ac0850f06bc1a2812f1466081c376828713761c3c5178183108e216414589071476436a145c3190cc1060e04e812f146606bc1a28f8f0306266a143c12f146606bc1a2809d1f1e266c1a38979069622cc7f38fc8835f04bc51982070dda0b8c4dd8287035e28dc49d8703133628bc14c83150f4e216433041af840e04bc51982870d4a0b8c4dd809d035e266c1c0834311660f0c86e41af85c626ec1d58207050e1bb404e809b053219cc3d1878911de404486286d30a0616fc1558955031a237c1e3828b035d0aae33982070dda0b8c4dd83ab050e0a643d18789066a1e9c42c82ab025e28cc12089310e1a0a6c1c88a2f12f2263c312865a855704bc5198207050e1ad417189bb0dda) (ReplayFast.packedGroup 6 0x826093907f1be1076e0ed820884e701a40478531096504062f4810084571a4c2934101817a04020c9c591045504062ef812700820fbc049819303ae31946348d9d19de254445c80590e6e1cec82580ff0f623adc8238403062e18b41048717086a040413982748413082429b877484eb09d441241938bbe0344093804107de024c6328c691b3a39f467789511172016408a87370e76412c3a180ff0f62118c8238403062e088c0ed871708b204047a381931e6e113c3528f2483273ecc0c987188bbf02f43fa80130e6a096c12a8345008220540b28c3d186a44042ef8eb8902b1cd412a8d848feb1cd41a28b748e6b17a439a81271dfd1cd605e85e9024e01046778d9d0e6a08848238f810e6205240a681670f5e390479984010996205239ac1270e6a3e046c781df0a8e43dc73e4735849a049c0a487350f6914462288529096e14423dec18921311ed673e82511d6d1e7635e85bc8f3711542608197205d144636685108ef71af462b4127817a049a3b9c0691a85091e7ab82468e3b0aec86543379d623f3c754423182e6238a115c04121dd073e15a82b903f5073612f8cac824f02ec0e687bd008208ac5fc8bfb190a1c74051904b0a8e1cfc39b873d08c61c7c3a18f590f721f943b9893719be059c3bd8cc5212e339c0938231039d049e3de904b0ee6337c02080a30e7a1f940e6871d0a8e1cdc231893702ce1dec662909719ce1cec3d887b91eb21d0c39f871f17f62fe409381cf996e162c19b81cf1936335c2688fcd09361ff47a583cb0a3d1dee13082cf16ee405464d8eef107a314466b477380821ef4051873f0e661dcc648877b0f361a2c7c98cb6839f113c03185cb20c23f1c0308f47039d1dee25a84cb1936062440f477380821ef405187371eb21cfc38f904b08c61c742a381cd0ee633140b28cb7066e1fd464d4773809e0984167817913b50cde0c49110845709643de8cb6839b1ef4020897f1946162c609854f1ef607343bd90190f6a1edc3ce8f770e3e1d04105830b2052029c11583ad06b219c40a683370ee5304e3de8caa92ff1ef487847f5931e36247128f5e8f7b02ec61380410f7a028c39d80ff0e6e1d0c38e8547103a1fd460f8c3100b2254460e8117182a304c6f18c2b12fd30c66b78ff71b2d307e02080a30e6e1d0c8258463183e01644a88f47183a04543528de89857016422a819321ce02b260fc04101461cec3ac80ff1ade057c1508c1e8feb309c3de8ffd0bd60104051873b01fe412c231871d0a8e30c439f879f1856410402c897f0fea3be479482bd1c1541066c88da11b2e059402f910f057a1fd2711ca411d6130ae2df804101461cec07f904b08c61c742a38c310e7e1ccc7118c2b12a13ff63de8c270082028c39d80ff2096118c38e854718621cdc3a1873f0e66178c2f58e2300b225447a387f50faa41bc6158f389c47367c6c891071b41382e0b2910e9857016439b8743103a010404983ef0b12115442a81b114324372613c0410f7a028c40e903d103a309c615804121d2178c73f490d856a42423dec5a100820fbc12682591ffa2dd448680a11b1e1ef439d854708c603fc3ac8c31183e370a486c149029a059c0af8e0b1d5a24346e14735808243dc16789f30a8e00b420190410f6e045439a8e22a1bb1cfc40b90e908aa4372618c2611861307e08c8c1ea2271ad40bd50d3809e0b3c87b89f3005a074c7c580fa983f02048698c1e9ffb096440e8e54859b23bc36a4127859a049c7fe5111866640a40078134a21f1a441ea836ea21b042c09546c789ee1b1a885c2591d71442665b84291d51441e3488fe6a0e30c648384cf399e610a4794510588a61d4a881c7d5040132b612c8cac88c31aac35d89710c3611e424c84610042108249bcc91126e337a880d0e9014143fe5fd8bf9060943f62d08b74a1f716242d44ca3903a328a4bfc04112fd43e62c490f89b07096412f8d82a1f31a440b5902c92ff113c4bf49519172254471150f784c2230287ac25d1eab16247aa50e988aa016439b873b0e8603fc05580ad21d201f2879cf4b1f9943c612e8259194543be22a90ed84ee20d641a80a2a1d728ec0a3481382e2204a6bec25d1af943a608183b321cf09e441250e58e721ebc4dd50e3824e122c25950e189f21e162418784a1bf059c491c68f12451e6e02084f909fa118c0a4879aa1bb192432585c69e930b3c7a44f5f82ea3d7a7fec041080642542a38ffc920f14a44834c5b89a2316a86dc1790a01434e11082bd003541660bc90588f430ee41bb87a0a18705b4347902c987310a410245f3889630e2286c14d0be6430a282c5c70a0a14340e350cb856a03e2862c4cb028d430e0a68f70a15318ec2b550a7824a1f6a393c1250e4d42866f881531c81424618e83049c9b0974726508d88a230e216ac48b05aa03e2827c6550ca21492822c69502ba13b2819c4c30d021b92815c29905b618fc28050258c9e12c280cc4031f0b3e142d750138b121a623f1c529212e05a43f14f6d8b1211343a94b5988d211947b647b3807604645ac846b02c61eca5bdc3bf0dd11fd603e807f022a088483140cb88fa032a3edc48516f5073e3fa87db039d40463428340a013063426085148197032c2704c2d83a6151204cc09918593ff623190628d5b1ab427c47d388ae1f4c2394fe78b1216b24edc0fb005a))) (q (q (ReplayFast.packedGroup 6 0x143c58d4aa98a1614245894a9f95422a7c2838aa882df1a540b7846b16193fa65638acd09c62b12498cf830941085607689308423085410843c7842602cc1e34fdfa1261cba7eac5d5050516762ce84488b5316a43f345278d1e149a392c4530e4902ae04a87430ea602ac25a903a9a9701046a58f46920740040b389029fa709dc8584211842200ca7e2c67f0dc51dee0bc877a926f153c49b49df898a126c7e687fd20fa01c44ef4fbd8c4a41347de88288b3f158c301859e9f83185c30884d69f5f06540c48e3a9ed30784050423785f60bb411b48df87e63f7c7b446a78d4e16cc35b88de93df1344421c9ef0462210a739c45302ce1c9241ec14d107a1cdc8354bb589a21ff24f3c093096e114c4f3493784ba24da5c8c46b12a92e36241897884ff09fc05a4b8b8c82124430b8f8a8d4307844e3469d842639ca2f7c69d0bde1a821bfc32306fd2cce1de81ac965f0da41ab8bb4965b2cb45c58b2f0a1e2e42596cb8d165a141c5994b8d8a12142c5c64bb986920d8c1ad8bb89f3f0bbc180805102553e561f985551a0d01360268069011d3ca677a8e1f8a9e02825e5c6f717951f2e1a98e1e8ccb199487145f387e217ca16ac04f05a91c6e1948f288c6303243e542c98c620b2219ac3b106690766085871a8087010c0ec4f91813a3e427c7cfb12135039e02780e69f0300647cf4f7788863f127b8c67f08911c967ea86b30e6e1c92462c4d1033a23127b6c0411ddd3d9e22980950e861d4c0068f469ebf0fc47b647f782b611540c487f70e6e3ffc00080030ffd3a5630b85649bcf09742c48de69d0309648764e7f8996120427c84070c7625f404e8c8d0b6a37f273ec5b51f5539e684987369cef17841424e659fa607fa1e4c5d507921b9272cce591cc90f1e1e382889ce70f1c4d34bcb8dde1bd45e547c38f8620c2738c3fd1e0d24de0208937014d34a612e8e5a943b010450e8404814302846944e638e6e1d0c7a34d7f80e63622655c195026612367d787448143028473c8f5f1afe065473180bd195604cc3a287390bd2123473e4e55899643920bac485099605d427d4dbd9892059c7db87e7000216a63a08ffe8673135419c448d806e407a050ce63207a02a473180a1017a32ac69480590202307473880511b7902862468e77014239f473180bd195634a42f185eb02ce400473f8e810e7e1cf42c4868f0a5a1ccc3f285a91f0213c2246ce63091a178c7ca8e7e891b34a42468e710152398c0508e7d020202f465585e300b210a473f8e730b1242c424d86cb20f937f629d8564891b398c7b880bd195634a442887450e7220242468dbc81433d7c6bf8e5501421cdc3a18f67148232ac05e8e628497061c051c4d1108627ba050c0a1000a00040518e771a52409c0208037217236f47388cab07e63f046fe84d11d2a39fc7bb8d7f04ea03247b882311f1e39540c3833104ee16440558f5704953f060518e77014234a401b8cab000600047b887ff1afe3dde05b8e62814702847bb80a31ce13dde0208d28814734a401b8f76814334a405180a102923f047ff8e769f83131427e86bd04e93e6604e8f988d3f01041f78093097a1d4c39b869e9f6b00540398a4908153e5613b8e549f2706742914f818a8e118c1fe84071ce13dde2048caa9ee33d7c6bf84551cfe178c7314f678bba39fa7afc0bb1cc53d7601b80a69367029439f873d0e661f944d985ae9e531c4c1f249c78dfa3f02114c2c51f7e08a2164c30d01ae0b221b0c64b0a66271a1aec35d06c23ca4571834915c93ca61ad834f15d13be602782cf040515162cb85449d733ed43a24de78d1e2102634cc691aba057c6f34c6982c6059c686467380963d9c04743358ce60cd234fc15b0141043e22f810f019d04ce02c869e800f1ce4634800702653a660378f828eaf026c3ab80b49cd7121407b4c298e7e1c7c6148c6d1a2a30ca2cac595200d2be61f284b294b329640dc81b115f1296653f81b514b1276e02189da9c5309540c94e259fda1cda4a8c23312a11c76242871c95fb2bf41a98ae88e3b0124092871c9c3f18ac1714e0b81861ffa6d6c14d1b5937660b2814d1c4136b67ac908d00223dc219cc0c906723e3a34cc6990e6d362629f857e8f8b1f043e24cd78c86186a65bc1631a9d32b611f90ab0ace07fa651c5710bfd31a612c80a298cb0c848154245892e091249bc9370e75315e268819d0a41314606684e08a2b063445984c10a2930f62148ff6986b06744f74c3181923e3a615c68f21f5309e18c82248f3b351c3ce4263839e098c7ca47f18fe222ca415c3f3009a20aa5c1c03f1705307e29d859f0c0615923f8cf5d0ece1fc260acd5104ba39c2609c91d03c224ca5fcc04302c20b0406d49db8582079a4bfc97f1a12010c692497f807e00f46dc49518096073a28ac7630fd6145221ec451087924de3d8840491c7053c6a6427584ea395412a8e6a8f531ea40ac81711b591ad635a8c088d571aac85b46938d8218142cf42499b8611ac7564139859e013c3494135826a04e4007843b049120963d28ce8902b05340b28e288feb016470f47759fd2051239ac38f01f11c660af81651bb11a9626287fc8d27100c200854708c6276a2efc48520b1116624284fa886b0dd40a3427584a2096c74c41018bd20402104c0690841040608081271b3a049c10480bd19dd) (ReplayFast.packedGroup 6 0x21c0488383070a0dc41c384e9077a0efc1ee85d70a4a34841248b2d075e0e8a274c3210e260fa2216c42d01d2111e1ef87d4885b18e43278087012203a41c1838506e20e1c19084a7024a0b74025808d1906074480a890d077a0f7409f852519f62a7c1d18e8d04b23b921d1c249158e2b3456786f11e610d9e6af82531a650a1e12c8e8a84933fa41438249171d0a1e27484e7170d09262728b88831f111c0c74237888a10fc01941e982be37720eac23707d1021e0748385070e0c8428080ef010e04aa083c22f03a1021e0748385070e1404132804b01de0e0c23c8107088a10fc25a84cb0992131406780871f1e301460b8c5f1f5a3082083c0e9070a0e1c27e40878096021c0f4409181d20e0c1c28387146613f4083832101d20e1c1b88385070615b45198c31028a050c1de890d0c020b740488c82820f222c0748387070615b480a82b5064228cc34b88a5010a0e1c1c182a906ce10b41d1838506e223ac2f285bd1df6165c0ea8107094a2a9a083c32107d20eec14382491dba041c764424984923a820eac2cf03aa0852452c3bd134e147c0d4488b9326222c0b38d1a911705444c94281821e033c22e84aa820f041c1408aff1fd209041fe8aea8d2f15b40748321025617a41c180ef0ef60f3c08a869707ba1f6676e8d411dda40ec66046979df60c8409580ef121a191e32a84aa8adb0aa417d83210bca0fa2216c4470b790ebe6ad814d1c690e8e22085bc86cf28cc29142d782da409c6dd80e2812302340484287961a0a1c5624091854a03a4190809102550a1e575828715aa090475d40e986420aa407482fb07c1064628583b721a1041e54a8ad1075e041a0aec8a5114e00ca074c0e90e223ea2074c0e921aa057455483bd202a2c4414c832106ce3f5c3ec819105032bbc5518b2116122c7458a850b0fc615b20c8c7d901d243540ae8aa9077a4054588829905020644613888b0bb6410458b4287960e1bec58541918532057407490d50fb20644140c6210c5a2c2a0c8c29916220aa480a8aa907460ef40ae80e921aa0d9c83e83211fae041c3ec88a9135e0a640c8842d0502191c552428185320a04575828716190a063238af1164619c414084e305ae2112323c6590ada209c57988ef21a110b65928b0f15ea2c9c32c84e30ce220a416bc7df0d2e16841364191885a291410582d70a162c9457a86470cb20c641578827032216ea16bc299153a2a9454d84e30cb20ff441788290fde2444843846f01a217e416b81d70aa5291655c850b152522a61908b0715da2c6431688a9135f07bc11c428796160a1c55948a995422c5c55a82871635222e593842d163215b459147d986420d9c7eb80e921aa057455483bd20fa405415482990c7242fc3ec82da908f22a445747d98a02049425387290a4a2a7c7858ce71e562bfc21480bf109a3c82083cad5152a2b445708adf15b62b64316850b0de243442b6884715ba1f6408384a715ad0a1e157864704160c64143882711de16ec0c890d086cf03a486a815d15520ef483e901505522c444d78ebf0532389c316888b0a020d9c52284e31a7a385455b8abf06663a2a55bc2551d1529165798b27085a2b342b6824116463a3425385248adb1bd42b649af85523afc07490d502ba2c445898321135e07cc0ae80e921aa2aa41de9015055229142538525154f2a7c7714a4585520f9c0eb82991622057407490d51c4e41f43f1888b148a2c8c81e8ab6948b1bb4522488b95a22b7c1ab8aba8fc7188c3148b228f870c6456045db8df61bc4592442d96322a9c2858b2686cf2bb48388b1882df2dd46a040e9853205bc09880e90517132c27c416f86422c4455483bd0bae0b6c3218639053204fc066814309aa0bfc15a82d706ce132c445867b02ba4054154816f153e1284208832b07ce04ac3768075085a176c58b8b07162a2c041458ab48bb7142c54e8a9b15462a9c2718e70885b2c945878b0516422ae4145c3fd05161f0c216416f96222aa41de8143027e008419085d705b6181414c80cd09aa0bfc15a82d706ce132c445867b05521f8c498816f07ce176c2bf416f879e04540b7456d8cb20aae2b6859282df3bf41558de91e5605bc79b47e386420b6c31c829909550aae77a8f0b1e0e1f8c787415d82922aa41de82a916220a641f3815d0bae0aac38885008caf195c77f415d85520f9c55483bd16220c8416d86390256181430382990956057441085e10afe42b20aec14918ca19ec0ae507d85520c841dd83e0a0e30d5c56350618dea2c9a823cb17163241063778b1a83a307440ff4815887e13ea32bc8150cad40f610590709df71c4c3ea4e8188aa375e2c48e8082bb05746eb8d4d02da3bea713cac515d60d5c5864b03a0a23542557c16d1bb9238e55788e31a352abe0a681651c4d2916581835715e22b445228aae96072aac55d8acb148b082c5224aff95fe2c0c2718b00a07714b4481502fa2120402815c3bd1ff940a62928a9f1df9407e1f990198b6a158a80ac651077e24327fec7750349182e305812a81d303a40c247a9830a43140bd4657829e34720aec7a90cae34040ae8d0a8caf055432b47a982d61ea27f6c6ef16c9309e5768af10dea2bd23bac775027d2c4e58f8aef06ae2b22588c3b915530c8415483e0948b309c30f8a450cb126ce12f869513652a7e54f8aa91622)) (q (ReplayFast.packedGroup 6 0x61c42c409f9882027c2f480e90286301c1298bfe8287027c2f480e904ba319a074c5e9013e093415380a10c32182415c82b503f6006c0298562819b00dc420409f988202ec0fc8c41019a186430a860905ea0bac04f85e90bd6183c37283e5028625442b288eb18ce31bc0748b93172e2e542e286f716de0a5c5c04143988217a4633814303f2302c13b8c328287310414d829f051a027c066860f05ea18542f586e50bd201d414981d700960984131895d0c12185436082eb07ca312c0a1818e85271864304856511d60a4c074c0e901410a4e175860907ca2e9c5d58bad0dee31ba140cd151eae29020e7c8371171027e0fc8c41019a185430482f505d60adc15a85e90bd61b941f2828105ae014c17b8c03013e2fac5fe81cf051a0a7c1308bf10d822fbc348827717522e7c1a38ba4839f07e462081cf05260a945f7827716da2dcc37b8b70813f310414082d7013e151c0fc8f5505ef31042f48c6685af0334620860f05ee0bd417582f9189a302c87f8c0300b204042148d4b18a6272c62e428185ee0bac17a80cd05f2302c87f8c03185222e204fc053013e0a6c635421589ba3d7a0fcc0cd18d907b60c681cb8d9a14ac5a1418f8c2a182415b82b517362e841a9835117521b1c5694143856e0ad40c7831103962e7c5d28bb317620d1c312814283970c4415b82b503962ebc5d18b9d041a0d34315822883970adc15a86fd138e3c0c1a68b98831f2d4c5aa89c716ad050e106822882071bbc7de40ed89ce1a6a074c54f189903362f18c40813f014c7d840878766040c2dd406d8ab6237a032c3cf00ca027c154806d022a1f62036c32101d2021c32180ed00ca04ac07782cf0552191c05f809b07ba063c486806d042a14f40288568813f01940748385070e0c8428080ef0255021637d866080cb03b404380e9070a0dc41c3809f07be0b5c04280cd00560192066c1f3059e1bb43218345005e10fc8638367028a026419588ab117622fc44f888d0fc61f0c27181ca80cb021407482d7059e021c0fc81ed01da0e1c08a82bd0066019430680cf0c8e118c6048c0518b2111c60b406585ae021c0f681f9010a00cc074809f07ba0c841b88385010e03b41ef82d7059e07e40f681f30c860ad414080cd0286184403280b91ced050e14080cd07ba186c26a814301720cd40d685e50a3e158c252895c866b033430d84d50db206b40a142339d0e096469c418f87e60fe42b4409f817a027a09fc04110f21012032c643056a3f84032409f810a0c8404f80e905ae0b3c07680870c860e141b88387056a0fa417f83bd027e063c28084ab066a02620c7c45d031e033a09fc1f903da04fc11b84fd0131027e19080e905ae0b3c04f808703f207b43218385070e0214119823706ce3294154802a86cf0fdc1f984fd09210cae45888af194908ce1b882cf0c860e1415a845d019e1e0c0c7c2ff077a3bc40a1849109aa158204fc32101d20b5c16780ed010e190c1c1838506e20e1c15a8233010a12ac32a832b077a0efc04f818f021e0cd622f867b028613547f08930831f07e40f68643056a063a04fc501108e227444a888f013e0904757418f994a063c11b8248865702f41f442d7810e0c840928c8680cb0ad44868065043d0a8e2d88dfc84931a2446d423387760a5c1f441d18632197a0abc5c50cd1054672f82511d15041e1df865c81db021c321871a816f0a8c65b8d08813333ec0a88d190296342a048cd171a9e055c6844087812203bc132808701d20e0c1c28371064202641ed84a5025602dc0728233202a243464187752056149462f888b153d03960258106813302440778463010e045404c8d3d1b920af401e815f13f6038a04cc0e907060244077832b04ca0c84095808903a2320c2528463070a0dc408a8099017240aa04cd015070a0af4292809902c62a7c2238d3e813314946828dcb02ce2a7a048c33505ae03a40728099010e02441c28371070e03b41b38d651a820f6c1248d6911161a3c58f436787be3502076c2d701da03a4167840d013202441b38d2520ae354a1b3c091013203a416b82cf20a10cd604c8087066a02ec69e4335866a03a416b82cf01ca0264043809107060e141b8902b0bae349c67e8d1903120d9c598433585ae03b420680e9059e026404380911abe353c2a78d2682a3058c0a88d0085af026407482d707b6350216bc32102560224305832b0132021c04880e907060e146028d5d1a1a3544634890d08d607445818b08839743241714099810e03a41c18385070e0f3c190811505ae02643058c6903950a8e557815f1bb5072e5618ac9159a2b1405283fd0e7a3c1c3b684e30395026607482cf01320234151823a81330aa404c424981761dd204cc0e901a20b5c124808707060e141b88387068a0c8404c81671db902660528acb15862b245668ac5157e224455587370c420ff433883190cbe23fc4138829159e1e2447789110dde0ec419a86d5201e026423842d7812203a416b80ed059e0ebc3da825d04b210b469043af8546348216bc3af01220c8408a82bd0c1611bc6f8803d105a0b5a237c32102560224074832b022a0af412e8259085a36fc743846b088f00f416b442d87060f6c05081d1186e24321d7c08701223ccc12c8eac874720bc41487ef1222154c2fc846e849303a422380e9085a0c8409582cf094e) (ReplayFast.packedGroup 6 0xfcc00e8846909f18cc3e186bf00621b241ca86770e1e0fcc00e86f91282211e787898b203a305241bc1e90f861c3c4518837108e22ec45886ff0df222fc46186330cee1afa423c1e91146211c387483783d2228c38788371176211e38088b0906f07a445187230f861c3c1fc83f70c9e22c437c88c30f3b027c35584568e4710fc27e423384663b2a247c92f120a254c4bb83c3144d0eee60a8f0e853b0fe41fa879c83d307a47d44153922628d47b489848123054c04841e987e61f0c78783bb03d20a7476441e987e635440f4889304b23a820f4c3f3189a313c0f4814d02ce38bc78383390e46123c46d43bb87e61f0c787870f087e0e241c68ea1077614b478384f91aa2120c12c8351127a1bec49c43bb87e63a843e18f0f1aa20964497428387760a0c17783e88b0b161441b8a2b0dde289a41bc6f50df6293a2c2ca4714961bc451142e18c7a12420e8c1d1138908b61fc83f50ba61612113c22d05c2089a0eecc1303ba077c4bd4835906a293c37c8a26906b1bfc3798a2a8f971f2c416ca470e02289a3a5c31b0e95202e7668d8704ee3a1a3f1c3d51d7915a605785688fb327143e8c6fb13711f2e37e86ff14451f0e2f483f31d911ed64e689c90de226e23cec5d10af91e6e328867711b50cae184832a8ad30fe41f98031003a407431a85688ca700c400e86528c1302bc0fd42eb85d618241f24795947e1e3e50a84131e091dd60c38ed88edf25dc37c89888e1f0fcc7898d690e1e3bb23abc1951db104d619981348e6b0074017812502e60ce46d288da8e470fe41fb86ab12b107960f281b9140d1c6e21f85228e1f0fd405d8101017a33ca36fc0631a95075619281d48d8f259c1a9898c86af3e844d8434986ae0d241a6893c86af24941ab89c88d371a6c492834f12cd1a6e1a4834712391a5e34b892106d2269234bc34f06a624f22cec63b0ac50d66451898d06b227220fac09b099e16720f5c1eb03ea00ca33dc2f1110119a657e834706be2bca32fc16b1705194e057901c8c8f02f46a046399fc6350a0a9c1530e46376a277c93b09dd175600a84990841173e03184ae8a33159c524820081eb03e407a90be895f398c40444758b721c3436444578cee18cc38186c081db187c33680ec881b0bb417780b308fe0a2428185bf21090a9619282a511fd0f8e4b08334879313447c9433f86ea0cfa16bc45705ae1f4423a43c38c5607741628fbf21b10eb63878350874f04f41a14383821604f405981a4857704f41e182ba83570df40d54335874e0f62114c63706a1083e7b8900a80d701ac05a41b180f208a2083c88d1136078445a40d5877e0aa438583e9064a03547b7820f03620cd40838b7b0cfe17543738757004a007416f41b185520efc38583830c720e241c58f6f01aa0fa41928329041e06c428c84b0836306c4220908a83631124012801d0362023c30180bf07921d5a107c01f002e023c48d41b1889200bc00e84b301e60d9a06ac63907120dcc38583bf05520fa417888c90362173c06a8ffd166600bc28d844881ab06c42ea85d1077e0aa438583e911920ca4192830705e203547b7863907160e241b9838307c6197428d851d18b6261c25785d50ba20abc37384fd005e00740798099116e22b44278897041e226c08283ad081912be1df870b055218e41c48f6f07d20bc40d883e30cba146c46483290dce21fc45d81bf144508a631781e104510f8e2e786df0cbd06c61df82a90e160fa41948f6f0c720e2c1c4838316f61b94323851b0a3a180c017801d095d035632981b1077e0aa438583e911920c1c7b7863907120dcc1a2838307c6035232fc8e703510f8e15483bf0e1606c41f48653060e3dbc31c838906e60d141c1864710be258c1f1889e81ab1974372851b01aa217c37340d581aa2b8c0df8bb681ab189406a85cf113e1122329c3bf05521c2c1f483291ede18e41c4837314fa2bc40df8bc08c8f19fc34083bf05521c2c1f488c9089106d619488fe83630efc38582a91ede18e41c48373036206d452b81b9152d06d60df81b514c906c631c837307122bb459c81b114f518e6385878e8c330d4c1cb420f841a083c55644af81e60d9c25743e38c4a035606a82d90ae50e0e18e838307c5011e7648ee91a4208847478e1f0b1616ac405876f0142011c7fa460b8a4612822fcc6552049175e23b89de8adb099c3ce4565899219e427f453d8aee42b223ccdb71d0611e4355446188c236da274c9711d81137632a8653083d054e0b681531c6d13365f28be70dfa2f3223fc2f105da06b2163c0d9058d11c637d84e30f9503d639a80f488df099c77c445d84a21e5221ec52b0f3510b610785c50ff110363cc88330ae51016313866f0a6a17fa1efc4b706e10506268814087bb162421e43db899e1b6429143b3899a11221d7c3af164a1be458b43af8dee1c0458d438588fe3e521c0c0730af63e0a1b8c09522090d4619483e4866b0efc4a1432b8c560d7c1624321864618e407e90be85f3133c28f42f78c7243020d5c13d03550bd631c832305b9044e0899054859318b416485530fde1e3216bc105023d0aee1c08fe4857303d407c82cf03010a7e2148100852f10a484742938f4a1cda146c58908aa0a3a131c2510325094e13b803f04a220d20fcc0bd1881063e3a18fb282870adc15d84d1210104ce7ad813281d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2da137c0f50292089c00e802f01e61c8c05bc0f507e602da113c7d503a31c3c13787cb04de03d411381d10e1d089e1378309044e0a6a184c26f058f1f2c387426f83d21c3c4e2826f03d227141a3809f0f3618fc163422781ea052400e802f044e0c221a3c70f03d20b46168894684df1f444e442278f8609bc07a81e90e1e0ad431f879b068e0ad431f879b005e052421f814507e61bdc4d4834b044e0ad431f879b07e60e4416783bb12810b1e07a8149003a00bc163830981f6121407a8149003a00bc07d863d03d21f0c38786bf0cee0b441a342c781ea07a43e183f307ee0a6c4b3830f0c4a0c2436483450ae620a446882c705c226c2184c70f03d203d404f8309068f273437a89b8861319dc3288149087e236c31e84fa85371c3c1fc83f307ee0a6c31e849105a2194433b809f0f090a6e07a83f3016e03d40a4881484df18fc33e837b0d81089e710814d1a9107460a4843f07e6007401782d11446194433b809f11b618f431f84fb01f627f44c084e501b2376a07ac7c307e61c3c11380f507f2158c31d837e81eb074407a83f300620074100820305363b220f9c3f907e628da0e8c70f106e07440f980f507e6109c1c7834683e71f0c1f9870f044e20dc0e8826f1e1e03d40f981ef06121bf451885a712710d1e15087e2844f03d43e18031003a089c881827187f20fcc329422784e203d40e8870f07e61f541d1822684e309c441b80f50f860fe41f98031003a194c7324271868e09c2113c031003a182410140f581ea20dc11383ed217e05e417a43ed844e074441b87c30e1e1f2c137c70f072618fc64482d0844f089c137870f06ff1f2c0e8426f8e1e074411380f505a2194413783f907ee027c355837e87470a6c3f1437f8f860fcc787870f07aa3ca2168c2d114561bdc51142d18e021be4525422783a21f0c38782270c660b441a384570a62241437c8916868f193c07a83f907ee0cae17586aa85a3089c319883701ea09bc2a381d10f861c3c1f982d10c2a308c360839503b90b46319864f07f20fcc1fb86ab11b6115c33e876f03c2399c1a389990df226a2113c26f0a8e089c0a9827184e203d2113c2d10e1e1f0c1f98f0f0d2209bc2d381d101ea20dc11388651239089e31383f307da0fd40f08e6d1cce0cac0bc81770f1a36e46fd897f1a4a1fbc36280970186029c2a982270e6e14dc82f42d183a21c3c37f80f5120a09c621f856a84df074407a87c30e1e09c4168878704dd0b461f983eb146a1bf4518427187f20fcc13890a9058b286c3808a3084e30fe41fb864f0f0e286c37c879d147109be51a86ff143507463e183f303a20fac0e880f509b220dc0f487c30e1e0fe41fb89bd013e0b144e484f7137226c4316826f11f6262c4e286f5139a1944355855112ce15cc1d181e3124a0a6c138426f83d226f416289c90f860fcc787809f03a203d441b83f907ee09bc1ca837f0d560774612426f83d220dc07a82c5139213dc4d8862d1372074426c855112ce078413782d1138909be1f981d103d20b144e489b90aa2259c0f08e670f8618cc360867d131a09bc34d455183d21f0c387863f217e1b044e286770dea2732162c1e90f8607441f98f0f0b4e219449241d1906e00c40e8801d058a39941a281e9137a03d43e1843f07e63c3c1bf8967040618bc1ca8551138a15ae298863709f10dfe1c9838f1392169c49242c583d21c3c16289c906fe1f622a8c9bd03ae0fe4018801d07ea259c10085f70b021e344e087ef0a66154a1bfc2c503a203d421f8031003a13e431b837f0a620802162c1d101ea136441b81e909ee26e44d881e9137a075c018801d058a27142f89102858b18b40f487c3058a1c3a168c3a30ae50b1637a89cd074619dc2b986c10c7e259a0e8c7c307f20fcc0e8859d03d21f0c38789c907e63c3c3488ef483a3075c41b81e90f860fe41f9834505a20e541c781f11392259c47d862b06160b1446888290ac618d40e842d1906e03d40bb81e90f860fe41f985510ad60b442b1456b93921c3c018801d073207ec05789c50dde3d3c4e6455187f20fcc5be40f5906e07a43e183f30062007407a855113921b241c983950f1207a42a889c90f861b241ca8879124903d607a85518f861c3c1f98f0f0d1e0fcc78340f5906e1f0c1f98031003a03d42a886c907260e542b58789939e080a2b5c7c30d920e5438783f3077624e4380892e8aa303d418444278f860fe41f98031003a07fc51b81fa861320b438742c98c8615aa07ac8370612154416480f5071e42fa07ac2c9130a1e2429883f3003a00bc31b8a010f1e220c07a84268f1f0fe41f983f5094e16043ca89e48f1326143e18787146a0fcc48981e11cde1c3c2968a268f0f0fe41f9878685931f0c1fc83f30592194e31a85628593075c018801d0faa08041fc83f307ea14c42c08637147e0b24253878f13c90b2651a85331402261416488828aa300c400e85510ca61f5410147878c6a15aa2a8c309127a1f0c43c4309906e1f0c1f98031003a1b2431986bf0cfa0e4c1ca884f10b2080c4238309077624ca184c39312ee0e4c1ca8031003a18cc42c8203068a0fcc184862f10be21e4490898b11e207747378e51058a162c3c385ad0f1220342a887e5206d21e61f983ba90bf0fcc787485987f20fcc2b148478c661f0c35f8677106e1b241ca89410062) (q (ReplayFast.packedGroup 6 0xfdc0ae870f0e0a01145118a27062a187c04285e11436196c1fe883313e21cac1d289991f4619144bb835f0d420cd44828953054e084c1e0408594461c3c3828a270c3e0c5404f8651010a196c4f888291066234439583a513321a0c1e284e512ee0d7c86b900d07b20cd405b88730752254c1c188dc808b0114032809f02ba1c3c38281bb11ca0f0c50883f5053a28f420985eb1da501160e181bb0382019404f815d0e1e1c1418a866110661cac16282cd05be042c328809f07f20fdc38786d90c361b6c03283f50bd63bac769848b085211346e68cc1008a02e46c68d4100c63b62085c3cb00ca0fd42f58ed3096210a40858cc1017206b216fc3150e1e1c1421f88e90a420e9446585e10dd50b361e184a510a50b16032809f02ba0c5433088310fe606ec387870507ee0fd425583c3104223a446b850309c614ba0aec7cb0f3614dc31d82c507fa27c438089fc81db18ec3cd408594460c541fc83f70a6e19043e58a271f46187c4cc865b12c20e92032c9d700ca26b407689e10e021c3c166870513ca26b44f083150e0200c400e8025005e07040dd815d11a60f2c04288330e560e944c88683074d0b364d689d701da2784380870f062a00c400e8025005e1c540e081bb03860574469886702620aec4b58531132225843d540ed935a074407689e883a3027c3848551058d06ae281907681db1be43878031003a0094017870d13ca03b41a2836306ca0d7c1a6892702ba25ac4c8840f10ce06e40d588d281db1be4387870d13ca03b442287df0cda3d4c4e881c30952219a076c5f50322140c28388d3084e274a032c065055203b41df87071ede027c3cd863d0c6612ca076c06513ae27a4388870f0dea0d444f0406593ca06c438589e503621bb421f801d004a27a4336806511fa03b428f89d303a2277438989e10c3e0aa432c882711de0f1c30a894b11a6076405982de83a303b44f281b10e2627a44eb89d30a0e279433681b10dda278418c822d010a252c41383b5059903b64f289e90cda06c437689d701da277438989e1063208b4042894b104e0ed447786d50322140c21388d281db27940d8871313ca27a433681b10dda275c018801d004a00bc4f0861f05521964413882911de1f7c1e381911296234c7bc8427081a0f8428183450b2603b44c8837502b901964f289e90cda06c437689d704420c9404f871303a2278430f862700ca209c47783c70322252c34e88d280cb41341f6896b10ce0434032462793c2187c0d886ed13a6141c4af866d03621bb41e38615210a252c46985bf052118561db850f21a107de2db81f68c1327f44f083fd1461169e43383fd10ed167631d863f12f516161fc901e86b70d6c490456b937a1be451c45318a62413432d862312dd15a64c480f11409154e4da850713991546319879a8a6303ac31e85308a6f18f43cd453187e60fdc27b8490816f02dc45842c98c7640620eec3bd02163ff2083c031003a08040508c6903ba0e2408341f783ee0b22284c5a11f79123e312848e89ff0fcc1fa8ed31a823b2470c8f6d1b190b261fc83f3059113961fc83f7056a335a1d9c3b30d8d123e18790652099109e1fb83f5022212820a3c43f005e3a6c0a343ed8636196a1e3c5c5202d055e120815687870b1c1fb83f502223df425042c7858e06c44e440f5836203d452743bb8a12285a1d9c35f069a258a1d2c3a5069a0f62122c4c70489054e1df8152875b00ec83a43a387ee0eca186c30d0f250e461b18b2e86ff13147c34249807a09221bdc04108050646378819085230a441e343518c660eb20d8c68b036109163098244869700f4861430787de2862124c25f21f106c60d882a9069606c438782490b0a0a9447f831d07ce0d1418382ef077e3f541a8890f1272256c1e1898086a31bec247434b83621c3c12480d50b090d1e0ee890911ea078c478415582aa27c214dc30b078509260d880f5049209c419480910c0618dc18483bf11fe178c372424986a206c607a82c701220fe41fb89cd0536259c1a38271053a09244de89c110c60c341a583fd136218dc7d18531131a23ec1a9820d03610d2e16389ac868f1c3c16387d885370b1c3ea89c50fa21c3a124c271137a024425489b107fa26b2114c3f307ee18dc24841f18b6e07c41f54153888210fc17f83b9049103d607a870f0d96161207ac27102a609c438786f114361c3c37880f5053608a44f8429b8e1e1bc414d809081eb1b2c07a870e85d728041fe8a34858f0bac163432b84ee3aa2175c27105d6054e4f287d5146a0244018801d07fa280431b85310402054a184c9e914720ff450242eb858e1c3c37f82eb0612286c138c2710ad10c262a38905006200743ea82011ed225da175c70f0dfe02440578531143618dc4f8829b87fa275a138c5b704e1089e4ab83fd129907a647083fd11ad07461fc83f513ba160447e415587fa286a06cc3f307ee191424840b792ee03644f840918e1e07a405b809101eb20d43da40918122074432783f907ee0cac0e88633044e03d40a487c3087e0fcc01786c10cfa051414d815f1a92055468b429b9ba636ac0ac8d0881230744319822701ea05243e1844107e61b2435f88e70121089e11381d101ea052400e802f1cae03ea05bc0b703a218cc137c2eb0f3502de0e880f5029210fc00e802f044e09bc25484ff01f6) (ReplayFast.packedGroup 6 0x36ba088c8b110e606f44dc410b8c9e18cc46d41078d3626341ad896281f718cc381826e808f0554023835681b3011407d827101b103ee1ca84f708e903660228633013e1e6c05bc0f50e1e019418481550df20d5c1c68fa8808f1be4184404587f20fcc0238085016e0b2402240b787e60a8415385e707d607cc5174045813e02140238045087e0fe41f98031003a0fdc012802f07ea02dc2f085e50e2a158c1f58f8b0afa07cc3008a2f096612ac193810d0c160ef47e4887d060a03ec1b9821f01660fdc01783f503ba042c38d9076816f02142f283f3008e07c41fc83f50b020214376804500ca10fc00e83f7005e07cc1f585631f16075c3018715096612ac193808d021a15d47c4812b0c1621f410980d101f60cfc1a281312212123c48e89450482258a042c047008a03d431d8584808f011421f83f307ee00bc1fa8085016e02f405c813d008e1c3c07a863d0922049416884b107ce19ec1bb838d2056182a023c13d016e02e405e8085008a027c2f28c4502223b8c0a985e50bc2027c37680b9017a0fe41fb816f0d5e1cd438a80d918d2041c05e826b008d041e018801d02ae0802023c0d9017a0fcc0d580471a42041c478416f87ea0fe42be828502de09b448c8941126624e449a842d1006406a0a9c01d07ee00941fa888b034e051c25284a1011e0bc4180823902a6055e0eb86ed07f20fdc1a286af03561c540f783891136176445d41539116055a088c5e5013e02e405e843f07f200741fb80250a3e148c2528111011e054c44581a5077a1c54357815782de09b40c0889282a7027c05e83f3033e08d4023413d816e02e405e8085008a110421f83f9013e055c622817f1dc6147c291811109061e1435187151b6e054c344813d034905fe05e83f51da602f405c8d411b1a13fc03185c3095e37320abc045013e02dc05e870f02ae0b4417982ff07d1055e022870f05a203d41fc83f702ad02de02280b70e1e0b4407a819100ca0fd40d7817e816f027c0c88065010a0114220843f07f20fdc1fa85eb090a120c0d787850d461c546db81530d120dd41f080b705e212c4305813d02f506be62a842917f506460328085008a06bc21481910bd633020c8cbfb013e0fe41fb870f01ea0b4431e82a90c36064435483e6835f01140d782a90bd60b4438741af87ea3b4a0d5c031003a3be406c820283230fcc01883f70e1e03d4168863d0d92427c24883871df207540c1c347014105fe1fc83f7013e0aa40abc6ab07cd051e0a38a2b077623b20a3c14711ba141c46c41478a16143c5044131947a292c4ad893902ae268205bc32710fa03ac1dc8153028e120c0bf408580ca011430483090306021405b83fd01ea17ac17586ed07f20fd40aa857d203627e441389d911de10b40c8822703d202cc14240b78c12019404282eb0c3e011407a86ed07ee0fd44fa815509c612ac32c88211062140c7b240858c1201940d5870f0e220d5c18a8155008a0c2421f83f707ea12cc25588210a06148c0e0808502620aec29882ab016d06ae02283090c1206bc0324183808a0c243048065087e00c400e802f035606c40c186ed0dee26f415483e7070e0ddc1c6838b028a021407d89330406026435e8d20830706c43048065035627d431185bf008a0c241fb83f50e1e1c441ab8315030506c630481ab13ea188c02280f50dda257c02280f500ca0c24175866d0dda06ac2df86d3202e1b441db89570a0607a40ec84b2835716fc02283090c1201941fe81ab01ea0bac376866d2036209c4ec88ef0da6405c173894d0ff208b44fc41ab80ca0114184860903560d5c388870f035f1bd40aa41ab8c4216fc1fb83f5062a1bdc0c1c3ab0cb6209c47781ab0dad05762d3886a821710fc08540ed8c3e0c541f1865a808b027c022870b055206c40ae80ed148e06bc0c18984835f0aa438583bf1ede06c404f80ed11060fe41fb86250ae620a446881af1f461904500883f068a0c320d7c0d50e1606c449e8697054a1e2c489415d808a1c2c0d882a9077e3dbc06a815d127a220c5238a3506361d2c310882911a206e44c281af068a0f9a0dcc2a903070c7447f415d808a0aa438583bf1ede035404f80650f3614dc30e863f0c121e8405b815d07fa169c2ce89330ae60c6c06b834f05b105764b789f51256078c1a78396821719041b340b7932a0ff44ce408591560ff445a4045813e194421f83f907e60fdc02289b9138a021407682c713921bb430f8659105223443ef80b70d063e8c272864112ce26c427c84e3021617dc2f781d70b420faa085c369124a0a8476e40b79392187c16386ed131a02dc08581f70691042e3388f5305c626c426c84e701b203c445140b7931a19c44b383b30a12259c4c683f907e60ecc23885f71362075c4f54085808a01944e2809f137a0ff44d88537058e1bb42f0901b10521f7c05b809f07fa26c429b82c70dda406c41487df11a2021205bc09f0a6e0b1c37689c9138a18844dc83f907ee19147d1898d0306249415080b705c63afc273838f114502de017834506b20a6407887a9078612c2042c09f0a6e0b1c37689c9137210fc4b3830f040e249415080850d060f1437580b7068a0dac48a88a3027a233c29081b9094a218a05bc30f040e24942fb8ebf0a9e0df42f784e7114502164b3898d076619c42fb854f1f79011604f806507f2))) (q (q (ReplayFast.packedGroup 6 0xcee19d823086b7057c28b880686b309dc69643579f9e3b52087c421215e043a13fc2d304fd0d4671280a4869f1d8485a434d84ee3a2a1a4cd8d1dd63a3c4e180a0868f3764052433fa0f61cdc390433b8c6216947a44335896612c422d81128647114c0b842af8e6e1cf41b887e50b461e9a0b8c037055d04160b890a502090c863038e9485ef162434c402d805a0bda0dfc1bf17f104d612a8134863711547d9418f88aa063a18ccfc50dc61a040984133826622e218ac499083d0aee15d8f8d013a04c2138c4bb04e10c3e317900281db1bf407642f780320bda10cc4c904310a6e1b4829a860f024c183420f8aae083a186c48521b50ae632687d2809f013c15c4309813e1a9a182c64d16b10a3604a828c85ff18141f242f788be044e08984a085d70bac6c981891c590bae0ca818d1ae9047e0ce811e85cf0e0416cc4dd05b10b8e49f86f10df62da216fcd1f02be36ca16ccf4b1fb20c12087c10f00650b463348ae315ce0d3457242cd927e3fb45b042c9a08e176c8308b2284ff122c07b419b833609fa163c4cd17962f8c3798bc8858b1954212415b9dba3504764815b1b190b061608b7907222eec1a78bbe85830f3c5dc8b7885771a1c19e42b796b62d8c3798b64852306540b2829085670a4c7ff42b183123b62157c05900490aae0608032854b1024767429d8ed61da43b18743107508d602482348533059c3928f0a82b73864771815b2106408a0c0c18104710a462958d2e84e314b434684ec84df00f40af8a4d1e8d098613382cf12c9093e29690388483184c3018490846b02740648032845b02742698130845718f40aa86c284532d9c404422784c2434a10fc47b12b9086635184f884271af40bc8267059e0e7c1d083b90685084625e904483d316640f4420f8b2e30b2105cfb9080d081e69e84091a7107de1e5827e83eb38446e28cb90b863b120f9c64d083905ae160816b016d07c60b8822a83df166c23c41eb896a04c20f4c4cf0261078e13388c083bb344c4c78d0483b3165c0ae41d59dda0f5475f41d186060bfc0d2904e83831adc5c641bf801e276a0dcc64b0c9a10520dac0191fd506ce7e38e86812f025c7f941b182aa135a00ec01d03d506be00e81f4835700742b24191803a13a20c1c01d041d044e00e811283030074108417f803a16520b7c01d1949057600e8d0682af007419d4155803a19e20a9c01d200d051e00e8f9081cf00740734145803a39a209ec01d0dcd04c600e844880670074019411f89a210d40a04111849e270a085cdb71baa1a8c3c284fa820f1a1c1a0410582e225ca07dc2b105661c5a07ac34506820d72078cb3b16820ff459e40e394b206ec0db81b314b5013610490ad11d61e8c4ff84a50099037e25e882281b309dc74640b781c6000c06f409180c6113c3ff80031ddd02161fe812680cb007410c821d0065011e00e89431ee21972022c14d11f100c628d8942805f10847da841e803b007404883f30bd63b22012c1670ead00760178047058e0fe400e802507ea011405b811501ea03ec25180650bc2023c2be80311412241442d8a1e8063041c082802f088210fc023804503a2027c32780fb0c6e236c34480f5016e045416383f9003a00941fa84a300ca1784047857d0062021406c837905ed02161fa8917142e216c521403181f60114083810508c603d402381d1010a00c400e80f10402036448b8a391ed215a206cc03101ea0074042820107f20fd40178047058e011407d85e10afa10fc0e884a30a3e019406c810b11f63da44b3410b838602da082c0b7008e0412083c1bf016d04160e188a281f7011c05b808501f503d605b8047010a03d407dc06506ae070c0aa40f5808e01140e880b701ea27340e18a2a81eb0fe41fa8581016e011c07a89c10386287a07ac02f008e0b1c022843f03a2128c28f8441013e193c31b88db0d12178403282a707ea03d40a3829101f63c9c2e2894f0a0e254a07dc0b7008e104c50481c3136903d61fa8f391e421714214841319ce253c05c8df8816f00bc02382c7008a074421f83f907ea1784032857d01ea12a4439888710f6128c28f80b710dd03d61fc83f5005e011c16385e10afa019402281d1010a10fc184815d02aa129c28f80d907fa27b405b89f881b30fd45068a2d016f104c2838f20810b00bc02382c707f20fcc02286630bca158a023c2a9008e06d40224047805e03d43898044805f01141a880fb0e1a1c3c017810b0c9e0fe400e83f7004a027c4c582710d56019402384a9094608a404780d1010a10fc28f8649016e26644dc8a0910e6241415783b100f20c4c082811f0eba16ec105820d12a608b450f40b78df223ec431855300f2339a023c04700c900be386802e810b28ac4e681c3110d00be042870f005e115c085868b131609c403280b70ad60ffc06c8031003a08041368111068e041c72c8e4f219a3bfa06cc0850d9210fc01882f70642036422c411180620074100826d068e041c69140b7810a019413886c902aa12a427b8110805f00bc386827c805f02ec04284570216007401782f105da0c8c19786670d9202dc27b80f302623ff415084a3020e40a205bc08508ae1b2440a8271016d02162f28085006200742dc85b513161f5480e818282170adc33e810a826310fc1fb802f07ea05147fe85230942051c77e8161029e) (ReplayFast.packedGroup 6 0x3d643de4035815e014401a80a90bc60b546344035815e056c2f185e100a200d414381eb040e14b46e5902706261cf4231876d0f460b9c65f4313a07212f470b41eb850e00d40ad85e3015202fc04e80af0bc201443d185dd08c611ec24383131bd63cfc6318c610a5a23cc0f59038862702bc0288313204e372a189c0af0f46118c2f0873d0fca3f2c79d4287806a02a405785e305aa3caa01ac15b0bc602bc22982871b7a118c3d1895d006a00947ff87370f4a4122143c0a9015e056c2f182d500a20a1c6e4803d095e00242868e14850f178c0ad80af1cfe0a1c2ee8ede850f065422980af050e280c05283510e6e1d0c7a380571d9e32f426e809d0f4620ac23d84870a7a28ec48042e79f5e42d216bcc8f01be3262103ce3f01be37ba0adc0af0152056c10385e300a20b5404c4207827a178c2268d3f015e1e8c2318206827b02bc2f1813c85ab102405f413d815204f405f415b82b602bc73f829380a231a20adc15b086909f608c90b506761dac219837c82b702f469f80af0f46118c05e815b040f14a425b8fb709d6018c3f087a51a75056e0578e7f02b6356c05785e100a206542298d0b1ac231ec29581190675056e05780bd027b0fec103413b9fb61d143b18eef029a42f209bc907062618a416b412399c233a41499030815f02bc21a40f1a0621cf43f281670a5a3f2c49183fd086612d44d98a0317ee3bf2057c0af01e2177478740f1815e09f41048493027a3f3c1ff80a902460bac05e80f11d0a0d1c39b8f59085a02f43b98125009212142f090790faa262c73580f913ee052406084b5026e3842078c0af027a09f429e84dd0412126407880bd09263f3c1ff8ec51ce63b1a091cfcf0b8610b2057c3ff04fa02bc05e85dd082903c638e86ab06190326064809d0092048a057c13d07fe09f405e80af015242b43b9838109ba14f40928fcf188217340ad809d019204c451d866505aa08e2057c0a9041212643b984dd215a14f409280491f9e12142e1871d0bc241e42e985d1034e13243ea80af13160cb41f38e851cd603e44fb82e720b6052406084b5079a1cdc1988f590276075407881951c2d09f613e85e31d9109f613e85e31da509f613e843489cb386c41e8ee484fb0ffc09e84e5015204f42ee85e104fa178c1ff8ee91dda010476e868f219e3a3a13ec4850b8625e41bf872704fa18cc47b88c689cb178401685e300821392016c1250092121439390bb0faa00b407c44e580c6113c76e80251dc5138e7678cbb06463b4226bcf33004a3cda091c1731e92048a269c1951405133612e8e5c899305e418689690d5512ae0a484631439123e242837e88eb0fbc4df413d8bba04f2238cfdf0fe9117e2148f2488af178c81f413d827a01d421a444d815202fa119c3ef19ce08cc66f413d827a178c6604449895e339a09ec13d017a3b22220c7e112450abe2578f0a827b04f405e8dcc846705b423589e3096e0aba09ec233017a04f4769443f9d9e3b442358dbc827b191c05e8ee902be202439b87431fb6061c03184af0e7a1f9409e85e11dba11ac7e58eec827b3b8c262805d005604f20f7c3f702ee07ba197c32f025510d605483f8885b3c2c7398f06884f06542958512884b398441e8df68467178c1198cc086b70d6c64e440f9f9a007c85984c5027908ce1ff85e3081e08cc1048fcf092642b47638dc51ce61e447628e110b9a0fda207c3ff0bc6103c20acfcf0412124c8568ee51ce620f476f8e1b0b9a1d92207c2091f9e124c20783df1ce6372a1efc46b077205b402083ef0b1622f439b83df1dc5103e76e8fcf215a17343b2840d9dc620f470c43ff8bc63502083d011020e04c21fcc5e3017d0fde04e84cb02610f3e71c8eef1e3d038e0718a51079e2a621fac017011d06c60d8813087e717a405f417188a6336c0b88f1e87db3c8c6de8f1e87d7118c3d143e39c8e3c5441e8f3c879f04540e183ce87c3392c7a0883d1e2d0f660c481951c790f3e5338b3f037a2a821b4cded06d239ea1e3c06914150f160a6815f1b4d0efe1df883d04a50ec622a8e8b1c2a09dc0c483b120d50f0e74582631cbd0f060c38fdb1d110efe6fb82631c010eee6e780051b7d0ee66968dbd1d19094e73082531d190ede76580051d0d0ed612e826e876732d441e8c9487633fbc39b436982d63bf2002c45504ee3a0412c800500020da21d5c2771d0209640028d2b21710e9e75682631e0d0e9651d906c872f3adc1318f0e872315844a4433b9e9a215204bc0970e8a3fea14ac17306750a0e01f8de684a711541294159852a0a0a09ac159026900b6013802c871b115476a8dd71d110e2e13b8e888713055435f4387923e1b8c34084f8863f07fc18f820282d7096c32f873f0e761dc43ac816a86030c042bf904284af1cb47e342478b12115413b82570666091c05641818bca171c3668eec8247048c0c0422782f2089a1c1c4830d590df6466892286f33be44ff89f286ef26ac25943758d163e721b9c4d102610b6e13382da84ff09fc30d4371830e2ed21b5ceeb04ee3a3a1b4ceb901590d8e0a6889884171664514820a82233bf40888cb484a7164412940df8312037a1aec68506b90cf62ad836285770cf434282ba86cf175410f436584ee34d20b5cbf902d6003c231883913b50d8e6a3822c820b097c082435f896e3d9a1aec6870261)) (q (ReplayFast.packedGroup 6 0x8a402c897d010d031622a82b1000a12bc704408781420df42578eb080c300941898228804b05c40d9802500c217a405e8ce1000a32ca030c17108aa0164030848d015901860b8802504ee3ab2012c0250a0605c422a82290282057c01e80951ffe1cdc39d87410e861ee407f875900c20a941f88063133e03ec0f9827904f6021c08c807b018a12e425d80df088e0c2c3cc82e90fba1b1424a8225083a0b0c65140df897612e408c81f308da136c48183110f321f742ff84950ae21072062c27b04f2115403181f307e20254147858f0b1a170420e80c508ce11b47b540c5807a111c06e82070616031431581fc810f140c187803d1ffe1cdc3a1899f04f21ee422a806303e602541f880fb1fb6037c08d80870f7e10c206fc503061e00f47ff873700c602541f880fb0e82037c22a809f0656118c23387a312ba101c00b8053069612d415f84df09b604c429d82a31cfa190c5de434b87e23d7c147858706e60e8c64e8bed00d90cae281830f007a3ffc39b87b908aa018c0f9809507e203ec3a1899f00c21cec3ac874102be111c06e80c5057e081c147866f0c5616342e087e91ff2107215fc743133e09ec13c87b908aa018c0f983f100c210ec25d82bf083a124c05542bf8ae210c43df85bb057e206a187c03d1ffe1cdc3a1899f04f609e43dc845500c607cc04a83f101f601843a090730b9617042b8828f097212ec24a87d70fba1fa41c58798854b05c40d982a500b20c3c0028321817a17a466c430f817a32c2152c03d1ffe1cdc3a1817108aa0cac056402582e211540d9803d004a0a947ff87370e860b94187805907210b963e4874308aa0b92152c0251e3206540b884550366057c50183fe804b00f41528fff0e6e1d0c0b88fc700c611540128eb0854b05c42e782a51e5a001475542a58b9e018c0b88229130639d41be8eaa82e30c84152817100c6000c1a584af1e5d0d2e01e8063089e009479c4171854a0c84114800302e10a9619081b3054a000c01e8eef0bd217ac721809d06e6161c79a8f431e8a442c1a5432184520c4c190822902be000c1b48f2319b6114c26943698006057c01e80d1089e018c777848112fa257400c84af1db238f467581870232265c0bb836886431024114c14104520c82156c005195d08a60d981410bd23c3c0028ea0836705041568ec3055a0e0411481411d8a00f47ff87370e8606ca1c5c11b08da0afc22342ad87021154156815f007a02a41c68063076a1dd41c543b5871a018c1c08455045200f41da8063095e3b6a1dacfff004a1cdc3a183fc871b0e041568229071a0f3c1da84e2879f08a476743b58f46118c1568381071a36f4768438d807a02a426888a1017e027c7cc838c8703000c1c08ed682e33c8c1f683eb02e10e0601e83811ffe1cdc3a1899f00060ab40a080a9101600f47ff87370e863f6c0c3844f00c600940548ee7071702741b984d1209e02fc04f852311d61e8c33f853b14490e0600182291dc10ab60018229007a0ab41e782ad0006037c70e42ad807a0ab47ff80df0e6e1d0c7098fc71c010ab61148e15045200f47778f1a8453000c114814101520ab416a8ec2855b02a403184af05aa3b1a114c02b098a04c445082291882050405482d5048a3b3421683b68453050405482ad05aa202c11442ad82823b0c204897d062641242f28e5d1da20ed476a4141807a0fec057809f02820e0401582ad1dae0e2c21785e5071910be262813118763b5c01e8245071a10b60e08d468717202439b874307020fec05782ad1dae3b441c58ff087fb3f1c74642ad8702202439b874305590e0640487370e860ff461e83fb015e02a41c08100882b001465a43fd81520fec05780bd07e63c9479380051d510c3e05682771d4d0506054830f0202050440487370e8630f41fd80af070302f46788fc722110c3e40487370e860504156c3fb015e0e020a0ced307f602bc79383fd01520404216846b13c602f4404873b0eb20ab406f84150f6203fc39b87430e82057c01e80d108aa10bc02c811910a22904501807b01ba09e40c3830f01820d140c281411c0910be1f78cd917e60a341afc35f0a92153425c84bb0f8910b61fe83fb015e3c7478f80051d491056404873d0fca1cdc3a1843f1e4224b477983ff817a334a1fec3fd0bd23b4a1fec8090e6e1d0c4cf85e907f602bc1b54391817a33521c0c36b133d07ce32581f286bf10bc200430f87fa0c3c05b42e58a5212dc0ca82e506bd0ac60af803d05610df622a82771ee634521bac47b18a10d6e4e58fcd1afe054a1a8c0031e710cee0028eac843f014c10f83908643000c78840e988aa16240748a0286271314240897d080e25744bc80170c760a8c09842e78ff643ca152c0031e4d0a1e262897906ea04c2127c003198d081e0b684ee83d7000c67841e586b633a20e8c75b049a414a09ec1e51ee904ee29582c6806b257420384b3095a0054190863507ca26ac1788930800702bc01a809f0bc604f405480bf0f46121c23d815b03a223cc16a805108c6177481f85e10276000c7198de501be3c72001ce13054a000c776413b80563bb409884b50276369c1278e148277062409d413d8bc602a405f8035027a02bc02887a308f6027c243815b0bc63f3c69d8063089e344c7058d0482b713444508144800712f40b3852d0d1e437c50987e10006) (ReplayFast.packedGroup 6 0x7fc1268267014e0aec0ea873b0e7a1d643b68f81038a08dc3d4814707b10186302853900c1021e05e8983015e00ac85680690096023c44285e50a7e18140878765211209ca00ec0250b7e3f3c00e406183fe0b6c100401d90121cec3ac808700c2007408a80c4810f00944048737017a115439f8817215a15bc3d2808701b216442e4406190121cdc3a180bd00c23b6a043c0bd1d1900760258025017a0194856853900d242bc0af803d003a093410182bd01b603040158032803b00f4012815f00ca181485685390af2007405e8021215e005c0538737011a03140438ec50f4a3b1a043c04b004a01a404380b6818b012c01280bd0412127c03286050c2e008413985e501f5021e235808710d20aaa05bc193017a3a2a00ec04b00d242bc068851903fe023c7c08fa5003a0e3c04e89a31f5e2222032c025215e057c01e80c510121cec3ac87b101c601a485688850afe03b408880bd0236012c0478115016e048c0978edf0b6e07ec15e80db01820192097c12f1f02108a091c5471f0201960158064816f11ac2fd8857016d046e01280e301da02f44048737002e03f43d28252822303b407180c5017a00141ef8e8a81db009407190ad0c1e0314404874107de038424c802109ba02f407685a1051a17b425a812281db009407180bd215a183c07084990042005c26e8111023603b42f684cb024708641c1861a823700ac0ae86b709f20a2c25a8e170312208a088c0e3004a02f4856856f10121cdc3e4873f102e03842498455022217940c08eed0876109a088c8090e6e1d0c7f8827701c602f474840e3818a202439b87c9004a038424c8493006a008422a80a901c60fcc05f85eb19d2106467b40e390121d041f7815f004a00f42c4828d096a08cc26e84f9013e1a2c35581cd2059031601a8017018a3c3c00280e3017a32ba071c017018a0eda070cfbb0841031605480c5017a0fca062c0250bca031402b8f830afe0bec3748301015206b400b8f0b1dda06540e540c5802e0aba01ac059101212bc0a04021804a005c0688463004201d402c8747006a0c04062857f05de08740958421206a124c24c80e1095e3cdc0028eb0818b009400b8021006a118c3a38315083e124c25284a301c23e2c0128f8300ea118c0af80a9017e0a8415380c4806b118c3a38075004a057c06880a90c2e181424880bf0bd20a8415380350a7e14ec7c180c5921602841408397126e3a8201ac059004a1d940628e408043009422a80d100420824210841f002a015c03982b10afe36248448765095e3262010c017004a13740af80d10152124c24c84a5094600842f285e9013e02fc03490ad01c204b40c481a7005604442bf803505de0bec0be83e901c5044606886050a7e14e4248906d096a13cc519824d103d038601280a90bd202fc856801701a2038408886050a7e12443b28e3a822302a401285e9017e42b40348885011e012c1294103966a2ca47b48b3681c3009405485e9017e42b4034809f0bca005c26e815f01a239cc0708885011e012c01a80fd87863b1201ac4830069038685686050c2214fc24886e30eca00ac83684f309ea0b247224035910a0fd40ae4021804a127c25184a50932118c26e845502be034405480350906027c07d85eb017a0a841548861063200840d380e309ee13d40bd906d01fa186c3428399057a0384650813b193103860af803d018627ec07040fd804a14fc7c180570562326a010c025006a126424f84a501f602f43b280210a7e3e0c02b84488043009426e8035013e12642418765094a127c07d82a910c20a9c15080bd215e005c06880a90c363e2c0c881550d0a05dc07e82ef08fe15fc87580211f0503f607e82dd0582331207dc025013e005c26e80d1015202fc2f690ad01f61d9435a8d890a7e3ddc17d8217057606b40da87a881f7103476440ed89ca3c3a01ac0250946129424c849308c6005c0688b8b05c2124430186050c8a00d40768cb9024608cc40440ed806a005c01290ad110a19cc0508397074e00141dc4061869a3fc201ac5eb0dc617ac01280bd05420aa41538061003639cc07d4017804a02a4857802f0926126c02680170902121c25284a3017e0aa42f585e910c20c641c4803500c239cc676852d058d018666e813b19c900d62f485eb054e0aa4150846302be046401a805303f60af422380b70eaa1d0c520892d1d5500d608c805910c20e2422a803d006a135c050858904ba2a2c0b58841039e03b453540358a8e016422a803d09ae43d40504017804a00bc24d804d0932124c26e815f01a202a44ae8407002a005c0298f830c1e29241778f9f190e046c18c80610222046401a85a10416156c19e8fb9191a0f940be81b10cd61a1c5308a5714aa297c52e8353020500d64ae80530069050639b87431c45046e2f28376822300944ae8053080e137406880a900c2044466e80fb067a0b5a088c0251ce6337a030c95d00a6018401a40fb99d23374654828319d9037e02680be810f00f40b68be080c317a416a4025810e08a406f806300c200940b8897d0812329c66a819508ba32c206fc08700c200940b8822901be25f420480fb095e3bf412d8ca881f725f4204815f007a029c137873f19521c7c08840df8452009406f84cb02ee235206fc17108aa0ac40438061004a08a425784091931021e030802502e2)))) (q (q (ReplayFast.packedGroup 6 0x61c0608e5881b300040208e1b09ca3bbc1ab402b8056000404e81931d2100ae0158fcf004200041fd80af078e1032015c09d0002010406c8ebf0056204c76e402b8002416c39f8733005600842e18485050e103206cc09d08aa1624000809507de416c39b8753096a008406c817908b10366010809d0002064c82d87370e8611542c4809507de1d4c25a80c5008203647778e1881b33b3c34f8e12818b0f0411840c1824a3d2405140b787f602bc36f8ed6813b00041fd80af1dd5008600083fb015e005c1dd8dd08003005c00080211d92014447587a308f607e46e58c11005601b41dd4065813a0dca010c00300423b3201fc0511be500060018075002e065403280511d9a00fc0b38dbd0a52013417280010ed21f843598f51026e072201fc503007e01447658017032a114c0608ec50982053414e80610bca3afc1488eec807f00fc003408d8ee627fc856403f800601d40328051007e3b34260833f0b123d9c75f87f70e6e3b1480290a71cb5019600b8dc50f4610242318dbd1b9100fe001801700a207d47088ecd096e01346de8529007e118c0828e5b16ee3afa003c44d000e03642c480c5011a019422a80b702ea036c1f78e3b012a06544968a030e8a05243cb84b508b1036e04680c5016e05d400380d9000a014470140b78bd6001c06c800501be3aac06f800701b200140468e0701be036c032800701b200142c480c500a2016422a8095015202dc4968d4b07de1d1412e87971ca612d414a40df80ca0c8c032800701b2001406280511d6a02dc00380d9000a023470480d9024e019407880c481b7019400380d9006e036c409806506463bf206dc00701b2001474b80d900ca001c22a825f11721cfc39b87330e86441c42a81951e61036601a808d1c82019401a80c5006e0164003845502ea135a062c035002e37c4003808f800a023a060ce111b8a05d476240b79d3e0c8c74e408f802e370a046c065000e02340c78736811b0d8c03240878bf2186a032c087197e021c03285e919d1021e0478065010e0104003804d011a33842f48cbc811f019400b803519250196003801700ca001c20a8007010e010402680051966023641e81751935021e0038087004a01441564087804a014401a8cce80cb0014645403581520fca012c0171921001e0f580030042009400e80351e123c34751845302ea38c482e81970e8a1d8c3be8007026a3c5477b80618d7a0c3201ac003004a3cd40018f3903d6000c010801d08a605d42428195140604cc0a4896d035620f4706825104b209546ff83e3042638aa012c1eb06460d42010c00300a200766f980178152009400e800309ba00d4010809f017e17ac01980611f0610842498499002e33ac67c84530a5620243f8873d193e1db43b282910a7e093c0bb8f76802f00940308f830006008400e8033006a005c032853f0eca021c00283b3195d021e010802500c23e0c001801d0066019429f8765002e021c01a81e5199d01860128003004200740198087006a015c03084af082a33a2030c0250006008400e8033006a12bc67540339f9a007c1ad4021806a0094001801d004200cc24d8061005e3342030c0030066202439b8743004a3f3402b8f59086e008401a815f003a00f422a80171db20dc464b4033804200d4001801d007a00cc00b8cc9199601367ff82e50e6d00ce01a8025000600740264021810e00d40128003003a202439b803300c2008467187a519d501864128ce0804300cc404874107de00d400e828d000a32cc404873b0f621d6439b8035004a057c00e84110f4a1dfc5fa8020806700cc00188090e7a1f9439b8f590e860fbc0438035004a057c00e803d09363f3402b843700c2115476c80ab030e16245da8c9c80c3057c24d80d119ea018464f84d1033e022c28f4087815200741f9404d807a338c1598cea806b007405483f31956000c40487370e8600d40268f3d14823aca026c02500060074068849b13963f3400f807100e600bc0708d890c2e18140a9849120de0cbc25640358006016440487370e863d6421b8025006a0134043408b9f9a00544e5849b09ba183c07090f3211221c483740899396137404f85eb05cd021e7e68073003e272c6c483731c85018635287fd176a12d471c85eb1246392a026c8090e7e205c012815f01d100d601a800319563ce2019c0a9003a02fa010c03d08d60d7c4f1401d800600947e78025017a0084019801d215a3bac032853f0eca0efa010c025009a3c440128061017a0134019801d215a01a406880a9004201942f286050a7e14e42bc876505d6069c015810f0116022425982f507ca0bb4144880b02050186012804d006600748568f0f00ca02f429f8ec71a521d943c88e2e806700cc79a8033004a013400e80bd01f900ce0128fcf0412124c7398f39003a02840128fcf009a00cc10484931ce61044131833680670094104849305310076001801d017a00aa00ec15f004a42b48578061009602f403480a90066007429f8d89110a023c08a80df0b3e00f407281d11f010076012804b00d203440878061003a0dcc3b2804d1e863c4479c89e71e690186012820901a200744c180af010e043408a80bd015242b430790af009601a41628fcf0bca04a404680610afe0bec0d680b70aba16c406083e10212043a060c09d074902de0af803d01a2) (q (ReplayFast.packedGroup 6 0x1e5c3f5843d0bd63202025c01102ea000402880d10a06008400180a9034e02f40ee8d391a8a13041f7828d0e9a0d646d44011802200fc2f580030002012c6b3404d8dfe2f62025c0011ad214ac02586cd032a02f42818003000202a415482a702120c640e58bcd034e11fc1ea910d151206f408c8b1b02ee31d2025c0011a19011622185970b3216cc870403f800e00046ae403586060bcc09585f8805f09141d140298bbe195a013c0331ab100960348485024a350c13986051109008e30b86050aae15b200fccc11d921ecc6e6401782320372006c4cf0cfe04c2003c007017a0042003c001012a008c010801700b2007422a8589000e35446b184750e9a0d94056400789b2000c0008023013e00340038d51003e3562003c4d109362ed4070851f033e001a00fc021003a162422a809507de005c00680250f5a009c3cb84bb0002300401d872f0a0610a41d6801f0802045c2a483050e9e095c69a402789a200043a287bb10aa061c5da85211ab2124c3a7400d803a0084000800d1a350096010801d0b12115404a8027025a12f401283ef0ea5009e00b801d08aa1d0c42a8187004600040138d511a36356426884292125009e5da8d1a804b00840118001001a345a011c023004300840008d64804700040018d6700a2000c00080a9004a02fc2f5802318f2009c25a8d69002e000c2c485eb054e00a401180510a5a125c24e858909b200046868c6904fa061c30586cb1fa634d2014c0010a3e148436583cb2162060c13b81091a6d009e26c8001012a35646348d691ebe1102012c0011ac601440008d0d05ca1f843b481950a52162422a8051012a058c51081c708c6045406b895d096612b402982f5092625d468140218bd200460008d40801b008400684550022008625e858908aa025c14680090ece1ef2008c0110ffd007e2148402803b00040018d66802f000463e40078c22009c04540059aa20006002800100690016002801f003a16fc0008007002e02a4189802102ea00946618ccf193a010477785d70641009600f80a9002e0004003801d0b7e001401081750052009405f4029803e0004003800506263c3a012c1010bae117a010c3131926373c0128dde800b007c0028001000e131422c814913ee1a2c010825f091e3a1400e85bf0bd60a9c7818109026205543494021803a162440780a4800b007400b8021000a36fc0008007003e0c4c00e85bf002e02a46e08025853e00cc6f140218002009200fc01f1dd200740028e8e803f007c799801f0676007200fc01f003a00842c4800100520eac3fb8c9480530004010801d002e00a41d5803f08220004054902f195d00a60178167005100be00e8021000a000400b802f007f0144645402f808200740108005000232ba014c02100520004003801d08aa3f345da80570ee900a600e8005000232c2010c00119dd007e014801f006e00740108fff0e6e1d0c18d8e408053007c00b8df0803f00740028589006e007c02880211ffe1cdc01487f71c0500a600e80050b12016422a8001000e02a41f7869f053e02ac24d8e0480430004003801d08aa27bc0c381671405007e047801d800602a400080bf01520004003801d013e008424d8fcd13960fcc070801f0c0a184429f8153004e13442f582a105521afc01482ed07ca41bc25880eb01de03d41d08f0080533f34038849b0112069429240279f9a01cc26e849b0ffa147c1e586e521e60484425402180423c9a011c49b005d008600b803f0002001c01080371dde113c02c80170152008c14f8de11c6205d42688f0902ce3b640c38842804700040038021006e3bbc00b8dd11c3a3b340ba84d108523b8473c9030804333c4000c0bd0002009c01083fb015e005c6e88db504c636fa010c029024a008400083fb015e008c02280610192222c81087370e860dac4cf8ed2808b009c0268000804700041fd80af0042009c014804b024a01246a18f97036a008c022804d87f602bc054827520b61cfc38f8348808b0134027847d0916018c0798173013e0112031c2b5059600ac2f283e50669013e07c82cb05a6018a026c0610c0a15142a3804d0596013c23180638bca2be2027ca1d027e059c0a8404d81e612ac07c404b847e160c0338d42805301a401390ad0a8208d43b9821700020fec057808d004217947e78125047236c44428d89065a1814308802900c23f044308130805309a42de87270d85009e010800107f602bc054802700d23f3c014877310da0a1411783c70bca42b4046857f034e183c2b3846f05b218441f383410dc60f32013c0270053005c6e64027804e000402083fb015e3afc0148ed71d26113c03182551dde059405b8ed91c3a092c77340299d7e0004020845500523a24777816500c6380476c8187032a028c74640299c520002013c0210096099c00083fb015e32b410781251e9207e4013846f04c200a423e848b008b1034015c1e9010d009e0928f490fb601140fc80210002151c20680cb0bf2428c50e81e908c6009c027402180020fec0578021024a0274015824d009a096474280c1018a1f6c06c83b11c02024474440d9a15a42bc1bc40c5804200ac02680c104ba00040208df71dde10947e784cc81833a140928f491c990136015809d0042000402080d90b863b7c02690311dca1cdc7e784d10e863b547e38fdb018a) (ReplayFast.packedGroup 6 0xd740aa81a905a20e6c814403f807a00842f28eec804f0b1c01386fb0dea1c045e94027804e1be437f8be8804f2f3c3788bd0804300f4000805d11d6014401a8407090211ec20580191292027c1fd8d2104d608ec2f686ed00422aac5a38b4b169a06140be803f00d641a4038802716a201a405080e11e4901c601e800118ae2524475823b1696101c038871309522d140e18a6880e300f40009069129223ac11d80691e4101ae0008b4d168e12942518a6916a21d2c41787c108561044250811f03862d1201fc03d1f8600fa034c411168e12c45a48f9f0826160c5a740278e26128c17a87090e1a266c5964021807a25241358d2100ba101c240846300a223ac02b8edd1a82023c771802100022b1c5c2817d00f203145374021807a000447580571292348402e8d411eba1cfc39987370126101c2408edd047609ac205801900a201a4031818502fa14a4771819d023e009c03c802080d3000401e89491a42101c25290691dd23bac7698fa7042a16b2033c03d1dd9018e5558ac300f2294a02ec40709020a4a02cc03d073a090c1cf404f95ee2bec203848108c6252402888eb007a015c050823b156201e476e81e11a82111c6e6404b88a21b342959008809305340664041800206bc512403f80020bc417e819900d500f605d80008067000426a80ee805f0bbc3af402d95122a1c3798a7e804f2cac5bf81b714d9009660e82591b7d00865378a63037629aa00ec003000213440a1819d00ba054c62b86e102ae166c62d80db01c5001e0008003016e165c0f484c51142027c017400588ee0002001c09b0003009c00080070041000600080fb007e1a3c01e8051009e01040b3852d000a03a403940018006000400e85e90041007600e85e50041007600e8033017e00f4024802d004a42b2019c03d090a00cc4bc8049024a1c9c38687d50be218e200ec5dd00410006000804b00b100060018027007a05d424280510b7e1624000905906fe0c341c3868b003a03944208063007a168402882a7044e02b200ec03d061a1aec242837f20b201240928273005900062c485bf0006009c2d0803d02ea1214028809f0002021434589f712f2140422284b5098e052400e8049024a1c9c05e85f9217617b405286630e7e25c439985ab0a8e02ac0e9811300d209b4073401d8b12024c07280710e6e007403380cd012900762c483ef0ea6114400e4085804e00f40ba80511fce20443a0905b068d01c645c805680c7069c048807103da3bb201ec0630006021401e80330097178c002403d800e03ec01e808b011200fc027852d010e11ac27887e70e82409c013403d807a02f404b403d80961e8c475864108c6027c0428087017a11ec01385ed007a409c0ad873d0fca1cec3ac87371eb23f2c09e80a28097021404e804b0a5a02a43d188eb0c82118c04f80bd08f6009c2f68145207212f4046408782da009a042c02701820214043804e810b021400e40c180c6000a042c063000602142318027018202f44aa80968183015c047c0370181021603187a3011e0214001408f8f460fe2044c03f0d1e0082031c08b00c6001c00285eb0bc60a9c013805902be008407e801d0a5600e436682490212023c044831902ee2c6a003c5e9000e0fca031c0630626013a031c02700c6040602b80f5817a001a031c0750066103c0458c3d00c503366d68a0e810f00745c8808a806702140198313000500ce0428057004e02fc001804f053e00cc0314085820203f402c80f500ae009c01b80cd1ffe059c39f873d0e661f946158fcb010e118c2a38085009e1ca405040cd80b203d4347858900ae0334013410180b203d4013828301fb00fc07dc5eb000903e63df842a81eb0fcc01040f383420d52078c35d068503a62c58259117a1cfc39e87330fca03a2077c59901d5015e66080bb00ad03b60aa878081d7026c098402f805e1ac487040e989e202142d740e5808200dc66640e3898a22847cd845b1eed00be0e0809f098a04c401781d881c3406c2a7882f0f8210aa06fc16102ca3442065c0cb0dfe1be45b540dd81360c2427c40db82ee0aea06cd0b91efe241a06bc119120503461b38fb881972d7c3788b5c810f096404340c987ce08ac16040c5894a315a060c5a9189102e63208384816f026c0a940af8a5222cc0c6834e800300046c140ad800235f2055c001157902a60008c0c814700046bd409d800235c204bc0011ad902560008d74812300046b9408f800235da046c0011af1022e0008d6e811300046c8408780023602039c0011b0901c60008d8a80cf00046c940638002365a02cc0011b3d015e0008c84809f00046ca404b8002368a01cc6cd08a214ac28a40178072005a01fc0011b41009e0008cfe804300046ce401d8002366a003c0b9000b00046c640039b3200060008d41000e00046b1803f003a00840018001098a02f40198c79004e001463e842908e2343424781751a9a346c1238d34800b00fc1898004804f00040018027007d00462a78f851fb9001e008804f00ae012c02c8021000e00040288d4f02ea345c49687490fda10f46ab85df1a92091c6984057800600040288d54809f000c0008d6700420fbc02580590b12200400380011aba004400081751a35012e00380011aba004402884530042000c000809502ea012c63b8c7f18e631c41f785890982))) (q (q (ReplayFast.packedGroup 6 0x5c03a83fb0026007603980a90852007a009c5e5003602240098221001e013c800873b01fe30e40384013801e013c00d801300e210a410287310e724004044401380e2013c00d801302ce0222009c067009e006c00b8089001e10a44db846520421cec07f83ad062e1cf43f2876d1b1e18b42a3873700be004c2d0809300760fbc13881170a5a007407381e30176076c05087170446152c3f485ff0ea217f41e9818b039100760b390010e7a1f9413887370f72017c21481f110320a5c20b85330609006e0388017001e00ec214805f005e1cc43dd807d00fe045408e8117009e088400d8175001e10a4110801b090a024c02f84d907de007405284fb09f2161c0a481790d1626dc18390211b1e039c316873f0e6e1e7c0198489188e106c3e6864b041a20143bc8799044a0f44833401d898a088400d800f085200942a3801d209626dc12681df029205346178090804b003c1bd8d8f0f6e05240b2874101ee1404073905b059e1af4075401d801e017c21484d9007618b4059844b211e105c10684730f9e276429980ad0ff202dc024858f0571006e02f800f0852136402c809b003a025c086906b136e363c39b84630a8e18b47ac801b098a027422585f31836105c29a86750571006e02c800f09f613e40bd839507261af400d80b5103a01aa00ec05f001e10a400e87b70e82408482d816501ce306401280b4803b0fdc2c384cb001e024c04d842909b20fbc84a837b137618b439b8033013a122400e8c47013100ce316805f0896423c20b87530a6612fc15c402f801e10a400b8739005e01648358e55012d00be3d78739001e10a401d8175009e41ac810905b212a0dec0a48165049a118c2a380e70ef604e404a881d0121005e038800f187a013a00ac00f01423dec015400f8002022a003c0e1000d002e2c48048801305e423c85df017e02f2001c0cb056d00060278051001225f463480150012157c2ac805303ae03d402b809f12ba11ec0518119001600d410f80ed0082000c267800d017a0f6c00082f901e2018c06784a3094a05f40648a5514ba297c30c8a568017014c4ae8463011203d40058056801303d402b8037002a027c00480ab0146020439d8759001e118c05c8875011202b4047833d06ea02ca007c0f500ae00dc004801501021cdc05180ab013e003c044895d0032005c05984e100d9005e055809f01ea015c0498015015e02b4019822d01a2161c4248070801f002404f805a801303d402b802b005e1cf43f2873b0eb21cfc3b88737006e0054051800908c6275443a853b015a0fdc03280890017023c059400981ea015c00a854701420464015825d037e039c7ac800b00123fdc03880e30a723eac007808912f2256405988b30159003e0af8093000a02cc293901300ce17840584009801203d402b80150a8e028408c802b04ba057c01b809300ee010c00780c303ce02b40698e7f0112023c7e580b300ce039460f8064801700ac050825d02be00542a384390eed002607a8057006e00542a38051007a028c015815f0232202439d80ff0eb201ec004801708c6257402980a104ba002a01ec05101ea015c01b80150abe00f4040c0a30142057c0538251010900f601e8051013e022402dc0150ab6155407a803512e202e406e403d81ea014402b83fb0bca019c29681670e7a1db439d80ff006e02ec05b80a302323d8c06b808100f60ea41eb805f00b603e2012c03d0049000e001835c800303cc00040ed800603b205cc0030171037606e8000801b000c006401f807a007a088c0030711043e01e875e820f000c083410d807a0f12084c003021d041600183188207066c00040fd83ee000207dc03d03a9011e001804681e30f2400040ef807a19ea075c03d1a4103a6001818280db000c03640e7807a3afa072c8c50001038e74c800081c3000c0bf40db986a0002066d06900010326001816e818b213400040c18986000205fd09d000102f601e85ec817700f462140b7807a30fa05ac03d1b9d02ce01e8ee2816300f477540ad807a3862055c03d188902a601e8dc8814b000c09840a3807a373204ec03d1b95026e01e8c0e813300f46e84097807a369a04ac03d1c35024601e8df6811b00f4689408b807a3b22044c03d1db9021e01e826c810b00f47474073807a371a038c03d1da501be01e823c80d700f46da4069833a0002031c0b100010176059800080b300f4682404f807a350201fc06f0001002e39f800b0e7500be01e9005101236d2016c02d005e2a4437f8a82805f1bc437c8a80805700f47744021807a34f40b48ebe802b000c000803d11d6027c02889490816101c00a848708f6120401085e100560e2401f815b034605f404c826b000600f411d80571a4203c403180591d7e0994064402b8bba00860018001081600542038051013e23ac01085e5006a28a4075802b20660c62015c001007a027c203802111d6014401a8a2901d6179423d8487081600547b0802b007e3f34267861b02b2151405a802f0b0500fe20388eb0902118c01f402b813e101c01088eb00a200d4514848108c600ac0be8065007f00f4771803d1a8200f402b808f1db900ae0008003013e101c01088eb00a200d451480eb0bca120423d8487081600547b08949007e31a402783af094612a417a903507ca0bc417782ed0b0615145128a3b0056) (ReplayFast.packedGroup 5 0x2600c8bc500122f1a00cc01917ae1be45ef40198de60132006c047001a1b9200ac3290f05002e17182cc80131bc45e14007800e002400580118dda02f2004c011000e008c04f81010026013c0558005005e00240f780b3030e028c42e80ac8023002c0808007001e013c0738085007600ac34890ce8017003c005801102ea00542ef88e2802b002c0a48011090a1404345802902ea040401d8d69029a433c7074011800e002c04f8101004a004406f8f03002a0b7c0f780bc802b002c0a6814b1a19004608080250052002c0a48011021a00546864011800e027c08584cb07ee1ad427d84fd0b0e150c29d8023010e3f44231868b0032004418f80a08053001c0058035005200dc35a8719006500de8508d0f02963472014c00702ea00a201ac0071ad6057c0a68df502ea3922005c00b000e00aa019c0071ac9007e00981008017007c0ba81010076004c03380050bc202cc02780ad001602c200fc3ef0202004c03380e3000a17842b780b30146013c05884510232024c81085890e7e1cdc39e88170ea61db428240158202046401d83ef1a36007c6ac83ad0e62020c3b188751166118c00a8d62803f00142f08d6307ba359a00ac97922263e6a003c101002a1374327860d000e00942429076802b003c0278033002a05242ee80070bca132c81087370f92019c05680b1009602ca00ac033099600542ee80070bca019c05680b1007202ca00ac01501ce01840514015868a04042f280330996041c1a28015015a007c19980848067027c02280a4805f038c06280bf0435009618182f3125217e2011c04f005609640424021842e0cb400e401f9f5203ec574401d80ea01ba00dc16701b1005e00b85dd0161005e009804f20021cdc3e48005019a179405984930a22019a00ac01301c600540a484dd007e01d400783fb013e01143b2801b01ce018400b81090046015200dc14f02ca023200ac013019a12640a484dd007e027c2bb857b002a005c445810318d20ce4090827e802f137404f8460802b004c06684990292137404f80e7002a053c0b28f770eca023200ac02102ca039a009c0170036013c009801d00e2022402f800f0852024c01d83ef2002059c39b873b0e7a0c1c4db8d8f0f721f2407f87e508ca11a461c83ad062e045c00a844b0a52212448381b9052e14d42d1866f080a08341b081db0f8e1e6436787172012031a00ac00f20021cec07f83ad187210a40b38d8f136e118c05981150442151c800873d0fca1cec3d8873f0f3e059c0078429002a00ac83182bd059e039c87e869506da0dbc19881c301b60844056401d8036005c03a800f07f60072009c00f0036)) (q (ReplayFast.packedGroup 4 0x1c0078013011202c41f7803b009e00ac00280931ffe0bdc0594001800e002437680010d92000c0804009801600242ee80228013002c004800700021bb42ee81108013000435c8008801704040088003800e005c04440018002002c19286ed0f06000c080400b803e040400086ed007e002c013800d01fa115c023400d820a0304006400b8042038a001c2fb05da0072000c1010002000c013800b0dda0054082400180020404005c00500250006000801502021bb400540158bba001c015804f011202cc011868f0035002e00981590189000608086ed021e0c9c18e80030002002c03c8019077a1bb400a80250de21bec5ee402597b61bd45ef40198dda043c18e8327001601e45eb86ed021e0c74193800b00f22f54376810f063a0c9c00580790dde2f6437683bd002b00c437680e8801701740058a8714e629dc542829b0dde29bc06a8a8880170ef402e86ed00162a3437a8a91006203a2005c6f10df629d45478a7901aa0a6c53840018006002c00386ed077a00c4087832701de3ea4000801500d21b7432e8c31048212ca00ac1a90a3a12c2001c0030bba008c004c0070202004c044802b009e0014347801b0165000e00181010dda0024071801280130bb417d82ff0afd000e08086ed002a003400180130012033403c84a70059) (ReplayFast.packedGroup 0 0x2019c08085e10bca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25872 : (runProg 6 (evenMask 217) (s25872,get4 s25872 0) p25872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h70 h72 h80 h85 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨(R Z1734 u38 38),(R (R (R Z6085 u52 52) u70 70) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z7320 u24 24) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z166 u8 8),Z4114,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1195 u85 85),Z5010,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2154 108),(R Z6730 u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3143 121),(R (R Z7563 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4282,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1390 91),(R (R Z5150 u100 100) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z6901 u70 70),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3283,(R (R Z7728 u52 52) u116 116),Z3283,Z3283⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4460,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1536,Z5458,Z1536,Z1536⟩,⟨(R Z2644 u116 116),(R (R Z7095 u24 24) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z4662 u112 112),Z989,Z989⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6280 u52 52) u116 116),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2948 57),Z7343,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4146,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u120 (R u72 Z1243 72) 120),(R Z5066 u112 112),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2222,Z6778,Z2222,Z2222⟩,⟨Z3184,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u108 Z595 108),Z4324,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1423 91),Z5182,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6947 u24 24) u70 70),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3327,(R (R Z7787 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z768,Z4504,Z768,Z768⟩,⟨Z1552,Z5521,Z1552,Z1552⟩,⟨Z2753,(R (R Z7169 u52 52) u116 116),Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z4706,Z1044,Z1044⟩,⟨(R u101 Z1899 101),(R (R (R Z6478 u24 24) u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2980 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨Z1324,Z5091,Z1324,Z1324⟩,⟨(R u37 Z2291 37),(R (R (R Z6825 u24 24) u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3206,(R Z7640 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z666,Z4368,Z666,Z666⟩,⟨(R Z1498 u85 85),Z5262,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),(R (R (R (R Z6978 u24 24) u52 52) u70 70) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3380,Z7848,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z793 16),Z4536,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),(R Z5690 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2819,(R Z7217 u85 85),Z2819,Z2819⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,Z4920,Z1132,Z1132⟩,⟨Z2112,Z6678,Z2112,Z2112⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7507 u24 24),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z484,Z4232,Z484,Z484⟩,⟨(R u27 Z1364 27),Z5114,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2336,Z6871,Z2336,Z2336⟩,⟨Z3257,(R Z7676 u24 24),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z683 16),Z4422,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1514,(R Z5400 u112 112),Z1514,Z1514⟩,⟨Z2587,(R Z7026 u70 70),Z2587,Z2587⟩,Z3441⟩,⟨⟨Z898,(R Z4580 u100 100),Z898,Z898⟩,⟨(R Z1653 u80 80),Z5829,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7255,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z938 27),(R Z4624 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6153 u52 52) u116 116),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2934 121),(R Z7327 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z178 72),Z4122,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1199,(R Z5041 u112 112),Z1199,Z1199⟩,⟨(R u108 Z2158 108),Z6750,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3155,(R (R Z7569 u24 24) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z541 91),Z4292,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5159,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z6907 u70 70),Z2389,Z2389⟩,⟨(R u120 Z3295 120),Z7757,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u16 Z726 16),Z4468,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1540,Z5479,Z1540,Z1540⟩,⟨(R u37 Z2703 37),(R Z7112 u24 24),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1013 u52 52),(R Z4670 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1822,(R (R Z6386 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u57 Z2952 57),Z7350,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z300,Z4154,Z300,Z300⟩,⟨(R u120 (R u72 Z1247 72) 120),Z5072,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u108 Z2265 108),Z6801,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3193,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u108 Z611 108),Z4334,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),Z5194,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2439 16),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3337,(R (R Z7793 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z773 u80 80),Z4512,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1559 27),Z5540,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7177,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z4726,Z1067,Z1067⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6517 u52 52) u116 116),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7396,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1331,Z5096,Z1331,Z1331⟩,⟨(R u101 Z2310 101),Z6842,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3210,(R (R (R Z7648 u24 24) u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z671,Z4378,Z671,Z671⟩,⟨Z1502,Z5319,Z1502,Z1502⟩,⟨Z2547,(R Z6982 u70 70),Z2547,Z2547⟩,Z3386⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4548,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1597 91),(R Z5735 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2829 u56 56),(R Z7232 u24 24),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4937,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2134,(R (R Z6691 u52 52) u116 116),Z2134,Z2134⟩,⟨(R Z3100 u116 116),Z7516,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z497,Z4248,Z497,Z497⟩,⟨(R u27 Z1377 27),Z5127,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z6875,Z2348,Z2348⟩,⟨Z3262,(R (R (R Z7682 u24 24) u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z687 16),(R Z4430 u100 100),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨(R Z2591 u116 116),(R (R (R Z7033 u52 52) u70 70) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3469⟩,⟨⟨Z911,(R Z4588 u100 100),Z911,Z911⟩,⟨(R Z1657 u80 80),Z5872,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7283 u52 52) u116 116),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,(R Z6188 u24 24),Z1765,Z1765⟩,⟨(R u121 Z2939 121),(R Z7333 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z194,Z4131,Z194,Z194⟩,⟨(R u72 Z1233 72),Z5056,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2168,(R (R Z6760 u52 52) u116 116),Z2168,Z2168⟩,⟨Z3173,(R (R Z7575 u24 24) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z557 91),Z4306,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z5165 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,(R Z6916 u70 70),Z2403,Z2403⟩,⟨(R u120 Z3305 120),(R (R Z7764 u52 52) u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4476 u100 100),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1544,(R Z5493 u112 112),Z1544,Z1544⟩,⟨(R u37 Z2716 37),(R (R Z7124 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1026,Z4684,Z1026,Z1026⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z6433 u52 52) u85 85) u116 116),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2956 57),Z7360,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4164 u112 112),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5077,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),(R Z6809 u85 85),(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3198,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z622,Z4346,Z622,Z622⟩,⟨Z1447,Z5216,Z1447,Z1447⟩,⟨Z2488,(R (R Z6961 u70 70) u85 85),Z2488,Z2488⟩,⟨Z3352,Z7836,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z778 16),Z4520,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),Z5579,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2780 120),(R (R Z7184 u52 52) u116 116),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,Z4904,Z1101,Z1101⟩,⟨(R u37 Z1972 37),(R (R Z6585 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7491 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z459,(R Z4214 u100 100),Z459,Z459⟩,⟨Z1351,Z5103,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z6846,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3232,(R Z7655 u24 24),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z675 16),(R Z4394 u112 112),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1506,Z5324,Z1506,Z1506⟩,⟨(R Z2563 u52 52),(R (R (R Z6997 u52 52) u70 70) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3408⟩,⟨⟨(R u65 Z859 65),(R Z4556 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1609 16),Z5751,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u120 Z2837 120),(R Z7236 u24 24),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4094 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u70 70),Z4963,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2139 u44 44),(R Z6715 u70 70),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z3112 57),(R (R Z7527 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z504,Z4256,Z504,Z504⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),(R (R Z6879 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3267,(R Z7686 u24 24),Z3267,Z3267⟩⟩,⟨⟨Z691,Z4438,Z691,Z691⟩,⟨Z1527,Z5428,Z1527,Z1527⟩,⟨Z2606,Z7050,Z2606,Z2606⟩,Z3495⟩,⟨⟨Z922,(R Z4596 u112 112),Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5986,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2916 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R Z4650 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,(R Z6241 u85 85),Z1788,Z1788⟩,⟨(R u121 Z2943 121),(R (R (R Z7339 u24 24) u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4138,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5062,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u108 Z2198 108),Z6774,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3180,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z576 16),Z4316,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1403 27),(R Z5176 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,(R Z6926 u70 70),Z2420,Z2420⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨Z761,(R Z4488 u112 112),Z761,Z761⟩,⟨Z1548,Z5509,Z1548,Z1548⟩,⟨(R u101 Z2734 101),(R (R Z7159 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u116 116),Z4692,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1883 37),(R Z6457 u24 24),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2976 121),Z7386,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4178,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5087,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6819 u24 24),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3202,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z642,Z4360,Z642,Z642⟩,⟨Z1483,(R Z5251 u112 112),Z1483,Z1483⟩,⟨(R u121 Z2516 121),(R (R Z6972 u24 24) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R (R Z7844 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z784 16),(R Z4528 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 Z2794 120),Z7205,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,Z4910,Z1105,Z1105⟩,⟨(R u57 Z2074 57),(R (R Z6660 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7501 u24 24),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨Z1355,(R Z5108 u112 112),Z1355,Z1355⟩,⟨Z2329,Z6853,Z2329,Z2329⟩,⟨Z3240,(R Z7659 u24 24),Z3240,Z3240⟩⟩,⟨⟨Z679,Z4410,Z679,Z679⟩,⟨Z1510,Z5341,Z1510,Z1510⟩,⟨Z2577,(R (R (R Z7005 u52 52) u70 70) u116 116),Z2577,Z2577⟩,Z3415⟩,⟨⟨Z885,(R Z4566 u100 100),Z885,Z885⟩,⟨(R Z1628 u24 24),(R (R Z5773 u100 100) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2858 u103 103),Z7245,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3719⟩⟩,⟨⟨⟨Z161,Z4102,Z161,Z161⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨(R u108 Z2144 108),(R Z6722 u70 70),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3136 121),(R (R Z7557 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z509,Z4270,Z509,Z509⟩,⟨(R u91 Z1385 91),(R Z5141 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6883,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3274,(R (R Z7701 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z716,Z4446,Z716,Z716⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨Z2636,Z7065,Z2636,Z2636⟩,Z3515⟩,⟨⟨Z929,Z4604,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6014 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2926 57),Z7309,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z4618,Z934,Z934⟩,⟨(R Z1735 u38 38),(R (R (R Z6086 u52 52) u70 70) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2931 121),(R Z7322 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z167 u8 8),Z4116,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1196 u85 85),Z5011,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2155 108),Z6731,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3144 121),Z7565,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4286 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),(R Z5155 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R Z6903 u70 70),Z2382,Z2382⟩,⟨Z3291,(R (R Z7729 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R Z722 u70 70),Z4462,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1537,Z5462,Z1537,Z1537⟩,⟨(R Z2645 u116 116),(R Z7096 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z4664 u112 112),Z992,Z992⟩,⟨(R (R Z1814 u100 100) u103 103),Z6362,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2949 57),Z7347,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4148,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1244 72),Z5067,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2252 108),(R Z6793 u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3187,(R Z7595 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z605,Z4326,Z605,Z605⟩,⟨(R u91 Z1424 91),Z5190,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6948 u70 70),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3331,Z7789,Z3331,Z3331⟩⟩,⟨⟨Z770,Z4506,Z770,Z770⟩,⟨Z1553,Z5529,Z1553,Z1553⟩,⟨Z2758,Z7171,Z2758,Z2758⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z4708,Z1046,Z1046⟩,⟨(R u101 Z1901 101),(R (R (R Z6479 u24 24) u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2981 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4188,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R Z5092 u100 100),Z1327,Z1327⟩,⟨Z2299,(R Z6826 u24 24),Z2299,Z2299⟩,⟨Z3207,(R Z7643 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z668,Z4370,Z668,Z668⟩,⟨(R Z1499 u85 85),(R Z5297 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2532 121),(R (R Z6979 u24 24) u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3382,(R (R Z7849 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z796 16),Z4542,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),(R (R Z5710 u100 100) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2821,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2821,Z2821⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,Z4922,Z1134,Z1134⟩,⟨Z2117,Z6680,Z2117,Z2117⟩,⟨(R u108 Z3090 108),(R (R (R Z7508 u24 24) u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z485,Z4242,Z485,Z485⟩,⟨(R u27 Z1365 27),Z5115,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2341,Z6872,Z2341,Z2341⟩,⟨Z3258,(R (R (R Z7678 u24 24) u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z684 16),Z4424,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1515,(R Z5401 u112 112),Z1515,Z1515⟩,⟨(R Z2588 u116 116),(R (R (R Z7027 u52 52) u70 70) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3443⟩,⟨⟨Z901,(R Z4582 u100 100),Z901,Z901⟩,⟨Z1654,(R Z5850 u112 112),Z1654,Z1654⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7261 u52 52) u116 116),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4626,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6154 u52 52) u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2935 121),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u72 Z179 72),Z4126,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1200 u85 85),Z5044,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2159 108),(R Z6751 u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3158,(R (R Z7572 u24 24) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z544 91),Z4294,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5162,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R Z6911 u70 70),Z2392,Z2392⟩,⟨(R u120 Z3299 120),(R (R Z7759 u52 52) u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u16 Z727 16),Z4470,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1541,(R Z5481 u112 112),Z1541,Z1541⟩,⟨(R u37 Z2710 37),(R Z7113 u24 24),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4672 u112 112),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6387 u52 52) u116 116),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2953 57),Z7351,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4156,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1254,Z5073,Z1254,Z1254⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R Z6802 u52 52) u116 116),(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3194,(R Z7618 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z612 u80 80),Z4336,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1428 91),(R Z5212 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2445 16),(R Z6958 u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3339,(R (R Z7833 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),(R Z4514 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),Z5574,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7178,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1068,Z4728,Z1068,Z1068⟩,⟨(R u37 Z1969 37),(R (R Z6518 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7397,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5099,Z1345,Z1345⟩,⟨(R u101 Z2311 101),Z6843,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3211,(R Z7649 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z672 16),(R Z4384 u100 100),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1503,(R Z5320 u112 112),Z1503,Z1503⟩,⟨Z2551,(R Z6986 u70 70),Z2551,Z2551⟩,Z3388⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4550,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1598 91),(R Z5736 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2830 u56 56),(R Z7233 u24 24),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4955,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2135,(R (R Z6693 u52 52) u116 116),Z2135,Z2135⟩,⟨Z3105,(R (R Z7518 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z498,Z4250,Z498,Z498⟩,⟨(R u91 Z1378 91),Z5129,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6876,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3263,(R (R (R Z7683 u24 24) u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z688,(R Z4432 u100 100),Z688,Z688⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2592,(R Z7035 u70 70),Z2592,Z2592⟩,Z3470⟩,⟨⟨Z914,Z4590,Z914,Z914⟩,⟨(R Z1658 u80 80),Z5958,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7284,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),Z4642,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,(R (R Z6217 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u121 Z2940 121),(R Z7334 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4132,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u120 Z1234 120),Z5057,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2170,Z6761,Z2170,Z2170⟩,⟨Z3174,(R (R Z7576 u24 24) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5171,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R Z6920 u24 24) u70 70),Z2404,Z2404⟩,⟨(R u120 Z3308 120),(R (R Z7765 u52 52) u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4478,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1545,Z5494,Z1545,Z1545⟩,⟨Z2722,Z7132,Z2722,Z2722⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,Z4686,Z1027,Z1027⟩,⟨(R u37 Z1879 37),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2973 121),Z7367,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4166,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5079,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R Z6812 u85 85),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3199,(R Z7624 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z628,Z4348,Z628,Z628⟩,⟨Z1455,Z5221,Z1455,Z1455⟩,⟨(R u57 Z2490 57),(R (R Z6965 u70 70) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,(R (R Z7837 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z780 16),Z4522,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1570 27),Z5584,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u120 Z2781 120),Z7187,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z4906,Z1102,Z1102⟩,⟨(R u37 Z1973 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7495 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z469,(R Z4216 u100 100),Z469,Z469⟩,⟨Z1352,Z5104,Z1352,Z1352⟩,⟨(R u101 Z2320 101),Z6850,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,(R (R (R Z7656 u24 24) u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z676,(R Z4396 u112 112),Z676,Z676⟩,⟨Z1507,Z5327,Z1507,Z1507⟩,⟨(R Z2565 u52 52),(R Z6998 u70 70),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3410⟩,⟨⟨(R u65 Z866 65),(R Z4560 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1616 16),Z5752,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u120 Z2839 120),Z7238,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4096 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R Z4972 u112 112),Z1160,Z1160⟩,⟨(R Z2140 u44 44),(R (R Z6719 u24 24) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z7535 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z506,Z4262,Z506,Z506⟩,⟨(R u91 Z1382 91),Z5136,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,(R (R Z6880 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3268,(R Z7687 u24 24),Z3268,Z3268⟩⟩,⟨⟨Z703,(R Z4442 u112 112),Z703,Z703⟩,⟨Z1528,Z5430,Z1528,Z1528⟩,⟨(R Z2616 u52 52),(R Z7056 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3508⟩,⟨⟨Z924,Z4598,Z924,Z924⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5995,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2917 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R Z4652 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,(R Z6245 u24 24),Z1789,Z1789⟩,⟨(R u121 Z2945 121),(R Z7340 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4140,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 Z1240 120),(R Z5063 u100 100),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2201 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3181,(R Z7585 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z577 16),Z4318,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1404 27),(R Z5177 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R (R (R Z6928 u52 52) u70 70) u116 116),Z2424,Z2424⟩,⟨Z3321,(R (R Z7783 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z764,Z4490,Z764,Z764⟩,⟨Z1549,Z5510,Z1549,Z1549⟩,⟨(R u101 Z2738 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u116 116),Z4698,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1885 37),(R Z6460 u24 24),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2977 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4180,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5088,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6820 u24 24),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3203,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z643,Z4362,Z643,Z643⟩,⟨(R Z1494 u85 85),(R Z5258 u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2519 121),(R (R Z6973 u24 24) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3375,(R (R Z7845 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z787 16),Z4530,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,Z7209,Z2797,Z2797⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,(R Z4914 u112 112),Z1112,Z1112⟩,⟨(R u121 Z2093 121),(R (R Z6673 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3074 u52 52),(R Z7502 u24 24),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z480,(R Z4226 u112 112),Z480,Z480⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2330,Z6854,Z2330,Z2330⟩,⟨Z3245,(R Z7673 u24 24),Z3245,Z3245⟩⟩,⟨⟨Z680,Z4412,Z680,Z680⟩,⟨Z1511,(R Z5366 u112 112),Z1511,Z1511⟩,⟨Z2584,(R Z7022 u70 70),Z2584,Z2584⟩,Z3417⟩,⟨⟨Z887,(R Z4570 u100 100),Z887,Z887⟩,⟨Z1634,(R Z5786 u100 100),Z1634,Z1634⟩,⟨(R u120 Z2887 120),Z7251,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4104,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R Z4995 u112 112),Z1168,Z1168⟩,⟨(R u108 Z2145 108),(R Z6725 u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3137 121),Z7559,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z510,Z4272,Z510,Z510⟩,⟨(R u91 Z1387 91),Z5142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z6889 u24 24) u70 70),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3276,(R (R Z7719 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4448,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1533,Z5443,Z1533,Z1533⟩,⟨Z2639,Z7067,Z2639,Z2639⟩,Z3517⟩,⟨⟨Z930,Z4610,Z930,Z930⟩,⟨Z1712,(R (R Z6016 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u57 Z2927 57),Z7310,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨(R Z1737 u38 38),(R (R (R Z6088 u52 52) u70 70) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2932 121),(R Z7323 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z172 72),Z4118,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1197 u85 85),(R Z5039 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2156 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3149 121),(R (R Z7567 u24 24) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4288 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),(R Z5156 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2385,(R (R Z6905 u24 24) u70 70),Z2385,Z2385⟩,⟨(R u120 Z3292 120),(R (R Z7737 u52 52) u116 116),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4464,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1538,(R (R Z5466 u100 100) u112 112),Z1538,Z1538⟩,⟨Z2646,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2646,Z2646⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4666 u112 112),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R Z1815 u100 100),Z6364,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2950 57),Z7348,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4150 u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u120 Z1245 120),Z5070,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2253 108),Z6796,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3188,(R Z7599 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u108 Z606 108),Z4328,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1425 91),Z5191,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z6949 u70 70),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3333,(R (R Z7791 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z771 u80 80),Z4508,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1554 27),Z5530,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2760,Z7174,Z2760,Z2760⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,Z4722,Z1065,Z1065⟩,⟨(R u101 Z1902 101),(R (R (R Z6480 u24 24) u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2982 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4194,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨(R u101 Z2304 101),(R (R Z6835 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3208,(R Z7646 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4372,Z669,Z669⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨Z2537,(R (R Z6980 u24 24) u70 70),Z2537,Z2537⟩,⟨Z3384,(R (R Z7851 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4544,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1592 91),(R Z5715 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2824,(R Z7228 u24 24),Z2824,Z2824⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4082 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,Z4925,Z1136,Z1136⟩,⟨Z2122,(R (R Z6689 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u108 Z3094 108),(R Z7509 u24 24),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z488,Z4244,Z488,Z488⟩,⟨(R u27 Z1368 27),Z5116,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,⟨Z3259,(R Z7679 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z685 16),Z4426,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1516,(R Z5402 u112 112),Z1516,Z1516⟩,⟨(R Z2589 u116 116),(R (R (R Z7031 u52 52) u70 70) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3446⟩,⟨⟨Z906,(R Z4584 u100 100),Z906,Z906⟩,⟨(R Z1655 u80 80),(R Z5851 u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7262,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3814,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1762 u100 100),Z6160,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2937 121),(R Z7330 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z184 72),Z4128,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u120 Z1231 120),Z5054,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2161,Z6758,Z2161,Z2161⟩,⟨Z3161,(R (R Z7573 u24 24) u85 85),Z3161,Z3161⟩⟩,⟨⟨(R u91 Z548 91),Z4302,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),Z5163,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R (R (R Z6913 u52 52) u70 70) u116 116),Z2398,Z2398⟩,⟨(R u120 Z3301 120),Z7761,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u16 Z728 16),Z4472,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1542,Z5487,Z1542,Z1542⟩,⟨(R u37 Z2712 37),(R (R (R Z7114 u24 24) u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4676,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6401 u24 24) u85 85),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2954 57),Z7357,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4160,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5074,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),(R Z6807 u85 85),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3196,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z618,(R Z4342 u112 112),Z618,Z618⟩,⟨(R u91 Z1429 91),Z5214,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2451 16),(R (R (R Z6959 u24 24) u70 70) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3341,Z7834,Z3341,Z3341⟩⟩,⟨⟨(R Z775 u80 80),(R Z4516 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z5576,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7182,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R Z6554 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7489 u24 24) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R u101 Z2313 101),(R (R Z6844 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,(R Z7650 u24 24),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z673 16),Z4388,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1504,Z5321,Z1504,Z1504⟩,⟨Z2558,(R (R (R Z6988 u52 52) u70 70) u116 116),Z2558,Z2558⟩,Z3390⟩,⟨⟨(R u1 Z836 1),Z4552,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1603,(R Z5737 u112 112),Z1603,Z1603⟩,⟨(R u120 Z2833 120),(R (R (R Z7234 u24 24) u52 52) u116 116),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4956 u100 100),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2136,(R (R Z6694 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u57 Z3106 57),Z7522,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z499,Z4252,Z499,Z499⟩,⟨(R u91 Z1379 91),(R Z5131 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z6877,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3264,(R (R (R Z7684 u24 24) u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4434,Z689,Z689⟩,⟨Z1525,Z5420,Z1525,Z1525⟩,⟨(R Z2593 u116 116),(R Z7041 u24 24),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3472⟩,⟨⟨Z918,Z4592,Z918,Z918⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨(R u120 (R Z2907 u116 116) 120),Z7285,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1786,(R (R Z6219 u52 52) u116 116),Z1786,Z1786⟩,⟨(R u121 Z2941 121),(R Z7337 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4134,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1235 72),Z5059,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2193 u44 44),(R Z6766 u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3178,(R (R Z7577 u24 24) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z565,Z4310,Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z5172 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R Z6921 u70 70),Z2406,Z2406⟩,⟨(R Z3313 u112 112),Z7766,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u16 Z733 16),Z4480,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1546,Z5496,Z1546,Z1546⟩,⟨(R u101 Z2729 101),(R (R Z7133 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1029,Z4688,Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R (R (R Z6435 u52 52) u85 85) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2974 121),Z7383,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4168,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5081 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z6813 u85 85),Z2276,Z2276⟩,⟨Z3200,(R Z7626 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z639,Z4352,Z639,Z639⟩,⟨Z1469,Z5222,Z1469,Z1469⟩,⟨(R u57 Z2493 57),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3359,(R (R Z7838 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z781 16),Z4524,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2790 120),(R Z7203 u24 24),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4058,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1103,Z4908,Z1103,Z1103⟩,⟨(R u37 Z1974 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z471,Z4218,Z471,Z471⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨(R u101 Z2322 101),Z6851,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R Z7657 u24 24),Z3234,Z3234⟩⟩,⟨⟨Z677,Z4398,Z677,Z677⟩,⟨Z1508,Z5337,Z1508,Z1508⟩,⟨Z2573,(R Z6999 u70 70),Z2573,Z2573⟩,Z3412⟩,⟨⟨(R Z878 u85 85),(R (R Z4562 u100 100) u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),(R (R Z5771 u100 100) u112 112),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u120 Z2841 120),Z7242,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,⟨Z1162,Z4976,Z1162,Z1162⟩,⟨(R Z2141 u44 44),(R Z6720 u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3123 57),Z7552,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z507,Z4264,Z507,Z507⟩,⟨(R u91 Z1383 91),Z5137,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6881,Z2362,Z2362⟩,⟨Z3270,(R (R Z7693 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨Z704,(R Z4443 u112 112),Z704,Z704⟩,⟨Z1529,Z5431,Z1529,Z1529⟩,⟨(R Z2618 u52 52),Z7058,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3509⟩,⟨⟨Z926,Z4600,Z926,Z926⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6011,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2918 57),Z7291,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),(R Z4654 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1791,Z6276,Z1791,Z1791⟩,⟨Z2946,(R Z7341 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4142,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1241 72),Z5064,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2203 108),Z6776,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3182,(R Z7591 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z582 16),Z4320,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R Z6929 u70 70),Z2427,Z2427⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩,⟨⟨Z765,Z4492,Z765,Z765⟩,⟨Z1550,Z5518,Z1550,Z1550⟩,⟨(R u101 Z2740 101),(R (R Z7167 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u116 116),Z4700,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6473 u24 24),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2978 121),Z7390,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4182,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z6823 u24 24),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3204,(R Z7633 u24 24),Z3204,Z3204⟩⟩,⟨⟨Z647,Z4364,Z647,Z647⟩,⟨(R Z1495 u85 85),Z5259,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R (R Z6976 u24 24) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3376,Z7846,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z789 16),Z4532,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1585 91),(R Z5636 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2804 u102 102),(R (R Z7211 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4918,Z1114,Z1114⟩,⟨(R u121 Z2100 121),(R (R Z6674 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3075 u44 44),(R Z7503 u24 24),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z481,(R Z4228 u112 112),Z481,Z481⟩,⟨Z1357,Z5112,Z1357,Z1357⟩,⟨Z2332,Z6869,Z2332,Z2332⟩,⟨Z3247,(R (R (R Z7674 u24 24) u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z681,Z4414,Z681,Z681⟩,⟨Z1512,Z5371,Z1512,Z1512⟩,⟨Z2585,(R (R (R Z7023 u52 52) u70 70) u116 116),Z2585,Z2585⟩,Z3432⟩,⟨⟨Z894,(R Z4572 u100 100),Z894,Z894⟩,⟨Z1636,(R Z5787 u100 100),Z1636,Z1636⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7253 u52 52) u116 116),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3724⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4110,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1170 u24 24),Z4999,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z2147 108),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3138 121),(R (R Z7561 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z511,(R Z4276 u100 100),Z511,Z511⟩,⟨(R u91 Z1388 91),Z5146,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6895 u70 70),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3277,(R (R Z7723 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4450,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1534,Z5452,Z1534,Z1534⟩,⟨(R Z2641 u116 116),(R Z7082 u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3519⟩,⟨⟨Z931,Z4612,Z931,Z931⟩,⟨Z1726,Z6026,Z1726,Z1726⟩,⟨(R u57 Z2928 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,(R Z4622 u112 112),Z936,Z936⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6090 u70 70),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2933 121),(R Z7326 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z175,Z4120,Z175,Z175⟩,⟨(R Z1198 u85 85),(R Z5040 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2157 108),Z6748,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3150 121),(R (R Z7568 u24 24) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4290,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R Z5158 u112 112),Z1394,Z1394⟩,⟨Z2388,(R Z6906 u70 70),Z2388,Z2388⟩,⟨Z3294,(R (R Z7755 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨Z724,Z4466,Z724,Z724⟩,⟨Z1539,(R Z5474 u112 112),Z1539,Z1539⟩,⟨Z2700,(R Z7108 u24 24),Z2700,Z2700⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1012 u24 24) u52 52),(R Z4668 u112 112),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R Z1817 u103 103),(R (R Z6385 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2951 57),(R (R Z7349 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4152 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5071,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u108 Z2259 108),Z6797,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3192,(R Z7600 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u108 Z607 108),(R Z4332 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1426 91),Z5192,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,(R Z6953 u70 70),Z2438,Z2438⟩,⟨Z3335,(R (R Z7792 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z772 u80 80),Z4510,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1558 27),Z5536,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2771,(R Z7176 u24 24),Z2771,Z2771⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1066,Z4724,Z1066,Z1066⟩,⟨(R u101 Z1903 101),Z6516,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7395,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z429,Z4198,Z429,Z429⟩,⟨Z1330,(R Z5095 u112 112),Z1330,Z1330⟩,⟨(R u101 Z2307 101),Z6837,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3209,(R Z7647 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z670,Z4374,Z670,Z670⟩,⟨Z1501,(R Z5317 u100 100),Z1501,Z1501⟩,⟨Z2541,(R (R Z6981 u24 24) u70 70),Z2541,Z2541⟩,Z3385⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4546,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1596 91),(R Z5716 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2827 u56 56),(R Z7229 u24 24),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R Z4930 u112 112),Z1139,Z1139⟩,⟨Z2124,(R (R Z6690 u52 52) u116 116),Z2124,Z2124⟩,⟨(R u108 Z3097 108),Z7512,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z491,Z4246,Z491,Z491⟩,⟨(R u27 Z1371 27),Z5125,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2345,(R (R Z6874 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3260,(R Z7680 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z686 16),Z4428,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨(R Z2590 u116 116),(R (R (R Z7032 u52 52) u70 70) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3449⟩,⟨⟨Z908,(R Z4586 u100 100),Z908,Z908⟩,⟨(R Z1656 u80 80),(R Z5852 u112 112),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u120 Z2900 120),(R (R Z7279 u52 52) u116 116),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4638,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1763 u102 102),(R Z6185 u24 24),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2938 121),(R Z7331 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z191 u100 100),Z4130,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1232,Z5055,Z1232,Z1232⟩,⟨Z2162,Z6759,Z2162,Z2162⟩,⟨Z3172,(R (R (R (R Z7574 u24 24) u52 52) u85 85) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z554 91),Z4304,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5164,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R Z6914 u70 70),Z2401,Z2401⟩,⟨Z3303,(R (R Z7763 u52 52) u116 116),Z3303,Z3303⟩⟩,⟨⟨(R u16 Z729 16),(R Z4474 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1543,(R Z5492 u112 112),Z1543,Z1543⟩,⟨(R u37 Z2714 37),(R Z7117 u24 24),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z4682,Z1018,Z1018⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6432 u85 85),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2955 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4162 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5076,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6808 u85 85),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3197,(R Z7622 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z621,(R Z4344 u112 112),Z621,Z621⟩,⟨(R u91 Z1430 91),(R Z5215 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z6960 u70 70) u85 85),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨Z776,Z4518,Z776,Z776⟩,⟨(R u27 Z1565 27),Z5578,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2778 u38 38),Z7183,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,Z4732,Z1100,Z1100⟩,⟨(R u37 Z1971 37),(R (R Z6556 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7490 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z455,Z4212,Z455,Z455⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z6845,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3231,(R Z7654 u24 24),Z3231,Z3231⟩⟩,⟨⟨(R u16 Z674 16),Z4392,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1505,Z5322,Z1505,Z1505⟩,⟨Z2560,(R Z6995 u70 70),Z2560,Z2560⟩,Z3403⟩,⟨⟨(R u1 Z842 1),(R Z4554 u100 100),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R u120 Z2834 120),(R Z7235 u24 24),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4959 u112 112),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z2138 u44 44),(R (R Z6698 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z3110 57),Z7525,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z501,Z4254,Z501,Z501⟩,⟨(R u91 Z1380 91),Z5132,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R (R Z6878 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3265,(R Z7685 u24 24),Z3265,Z3265⟩⟩,⟨⟨Z690,Z4436,Z690,Z690⟩,⟨Z1526,Z5425,Z1526,Z1526⟩,⟨Z2594,(R (R Z7049 u52 52) u116 116),Z2594,Z2594⟩,Z3491⟩,⟨⟨Z920,(R Z4594 u112 112),Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5978 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2915 57),Z7286,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,(R (R Z6220 u52 52) u116 116),Z1787,Z1787⟩,⟨(R u121 Z2942 121),(R Z7338 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4136,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u120 Z1236 120),Z5061,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2197 108),Z6769,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3179,(R Z7582 u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z570 16),Z4312,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1402 27),(R Z5175 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,(R Z6922 u70 70),Z2407,Z2407⟩,⟨Z3317,Z7768,Z3317,Z3317⟩⟩,⟨⟨Z739,(R Z4486 u112 112),Z739,Z739⟩,⟨Z1547,Z5498,Z1547,Z1547⟩,⟨(R u101 Z2732 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z4690,Z1036,Z1036⟩,⟨(R u37 Z1881 37),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2975 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z385 72),Z4172,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5086,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3201,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z640,Z4358,Z640,Z640⟩,⟨Z1470,Z5229,Z1470,Z1470⟩,⟨(R u57 Z2497 57),(R (R Z6970 u70 70) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3372,(R (R Z7843 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z783 16),(R Z4526 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1572 27),(R Z5591 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 Z2792 120),Z7204,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z1104,Z4909,Z1104,Z1104⟩,⟨(R u57 Z2067 57),(R (R Z6657 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3052,(R Z7500 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z475,Z4220,Z475,Z475⟩,⟨Z1354,Z5107,Z1354,Z1354⟩,⟨Z2325,(R (R Z6852 u52 52) u116 116),Z2325,Z2325⟩,⟨Z3236,(R Z7658 u24 24),Z3236,Z3236⟩⟩,⟨⟨Z678,Z4400,Z678,Z678⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨Z2574,(R Z7000 u70 70),Z2574,Z2574⟩,Z3413⟩,⟨⟨Z883,(R (R Z4564 u100 100) u112 112),Z883,Z883⟩,⟨(R u16 Z1625 16),(R (R Z5772 u100 100) u112 112),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2847,(R (R Z7244 u52 52) u116 116),Z2847,Z2847⟩,Z3718⟩⟩,⟨⟨⟨Z151,Z4100,Z151,Z151⟩,⟨Z1164,(R Z4984 u112 112),Z1164,Z1164⟩,⟨(R Z2143 u44 44),(R Z6721 u70 70),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z7553 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z508,Z4266,Z508,Z508⟩,⟨(R u91 Z1384 91),(R Z5138 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z6882,Z2374,Z2374⟩,⟨Z3271,Z7695,Z3271,Z3271⟩⟩,⟨⟨Z707,(R Z4444 u112 112),Z707,Z707⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2632,(R (R Z7064 u52 52) u116 116),Z2632,Z2632⟩,Z3512⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6013 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2925 57),(R Z7308 u24 24),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3839,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z4656 u112 112),Z985,Z985⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6277 u52 52) u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7342 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u8 8),Z4144,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u120 Z1242 120),Z5065,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2205 108),Z6777,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3183,(R Z7592 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R Z589 u44 44),Z4322,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1422 91),Z5181,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z6931 u70 70),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3326,Z7785,Z3326,Z3326⟩⟩,⟨⟨Z766,Z4502,Z766,Z766⟩,⟨Z1551,Z5519,Z1551,Z1551⟩,⟨(R Z2748 u85 85),(R (R Z7168 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u116 116),Z4704,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1898 101),(R (R (R Z6477 u24 24) u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2979 121),Z7391,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z4184,(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1323,Z5090,Z1323,Z1323⟩,⟨(R u37 Z2290 37),(R Z6824 u24 24),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3205,(R (R (R Z7639 u24 24) u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨Z665,Z4366,Z665,Z665⟩,⟨Z1496,(R Z5261 u112 112),Z1496,Z1496⟩,⟨(R u121 Z2525 121),(R (R Z6977 u24 24) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3378,Z7847,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z790 16),Z4534,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1586 91),Z5661,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2806,(R (R Z7215 u24 24) u85 85),Z2806,Z2806⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,Z4919,Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R (R Z6676 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7506 u24 24),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z482,Z4230,Z482,Z482⟩,⟨Z1358,Z5113,Z1358,Z1358⟩,⟨Z2335,(R (R Z6870 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3251,(R Z7675 u24 24),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z682 16),Z4418,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1513,Z5372,Z1513,Z1513⟩,⟨Z2586,(R Z7024 u70 70),Z2586,Z2586⟩,Z3433⟩,⟨⟨Z896,(R Z4578 u100 100),Z896,Z896⟩,⟨Z1647,(R Z5788 u100 100),Z1647,Z1647⟩,⟨(R u120 Z2889 120),Z7254,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4112,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,(R Z5005 u112 112),Z1194,Z1194⟩,⟨Z2148,(R Z6729 u70 70),Z2148,Z2148⟩,⟨(R u121 Z3142 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z512,Z4278,Z512,Z512⟩,⟨(R u91 Z1389 91),(R Z5148 u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2380 u102 102),(R (R (R Z6897 u52 52) u70 70) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3280,(R (R Z7727 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨(R Z720 u80 80),Z4458,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1535,(R Z5454 u100 100),Z1535,Z1535⟩,⟨(R Z2642 u116 116),(R (R Z7091 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3521⟩,⟨⟨Z932,Z4614,Z932,Z932⟩,⟨Z1728,(R (R Z6050 u70 70) u85 85),Z1728,Z1728⟩,⟨(R u57 Z2929 57),Z7318,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25872 ok25872)
