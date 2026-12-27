import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211553) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 1080950781652107294) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 9530433550) (lf 1630403) (lf 1630403)) (lf 68727060930605)) (node (node (lf 13691388045) (lf 3391845) (lf 13691388045) (lf 13691388045)) (node (lf 131403384938639) (lf 9150593950447406153752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 14764703795) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023669)) (node (node (lf 14429642899) (lf 13087604776) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 131956428636256) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520908) (lf 90169483231246) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 68727732019293)) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 8265006131814288850990) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132963) (lf 8707709969688055742500) (lf 130307766132963) (lf 130307766132963)) (lf 70926889525313))) (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637749927) (lf 954858788178526254) (lf 15637749927) (lf 15637749927)) (node (lf 1695949) (lf 12013748250) (lf 1695949) (lf 1695949)) (lf 1135037413930598604)) (node (node (lf 927837191354318991) (lf 3482023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11216124826914795126824) (lf 139649252048936) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 15972810803) (lf 8120967255) (lf 8120967255)) (lf 8389599349)) (node (node (lf 12416458905) (lf 1135014319085289502) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 1026907583170314270) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 96766955749396) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719085)) (node (node (lf 106113677861009) (lf 1144030866671910996) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 128108608643271) (lf 129754184122416) (lf 128108608643271) (lf 128108608643271)) (lf 141304358772929))) (node (node (node (lf 2617368583) (lf 3326269) (lf 2617368583) (lf 2617368583)) (node (lf 15704998062) (lf 1117009265485086804) (lf 15704998062) (lf 15704998062)) (node (lf 7449862223) (lf 792723697793630244) (lf 7449862223) (lf 7449862223)) (lf 140203773452463)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 131953073193006) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 78074720927756) (lf 1794139) (lf 1794139)) (lf 16443547829)) (node (node (lf 18144022454287) (lf 116561319460908) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 1080959575597105196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 8707601877799440515098) (lf 6510338081) (lf 6510338081)) (lf 2089087)) (node (node (lf 15235080355) (lf 1144039662764933220) (lf 15235080355) (lf 15235080355)) (node (lf 70922862583857) (lf 9150593984532266614870) (lf 70922862583857) (lf 70922862583857)) (node (lf 136905372803301) (lf 1900742) (lf 136905372803301) (lf 136905372803301)) (lf 9482761497348356702400))) (node (node (node (lf 83572548485252) (lf 3260747) (lf 83572548485252) (lf 83572548485252)) (node (lf 34637904994319) (lf 116558433779736) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 127555160399920) (lf 14698569875) (lf 14698569875)) (lf 141303419363565)) (node (node (lf 99516071190661) (lf 125357412974692) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 891816089708101644) (lf 16846119067) (lf 16846119067)) (lf 1121531563521933496)) (node (node (lf 122606352326807) (lf 1144021519413788718) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 1117009263874179116) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 103364830920736) (lf 7181475939) (lf 7181475939)) (lf 9408965512754617893054)) (node (node (lf 125906229436549) (lf 11678122030) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 135804450734131) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 15973810286) (lf 16040960235) (lf 16040960235)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 783718703803252776) (lf 1384489) (lf 1384489)) (node (lf 178127595274244) (lf 1112477078823108628) (lf 178127595274244) (lf 178127595274244)) (lf 13429788193594314407980)) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 116558836432926) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211661586583) (lf 14898937907) (lf 118211661586583) (lf 118211661586583)) (lf 2007219)) (node (node (lf 7895918115861830975622) (lf 13087801408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 136354743648356) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 13288718350) (lf 69825498701911) (lf 69825498701911)) (lf 68727329366109)) (node (node (lf 1297071879269629976) (lf 1035935129564659776) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1135012671898730676) (lf 9297996781644673400884) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 130307766132901) (lf 122056797306916) (lf 130307766132901) (lf 130307766132901)) (lf 70926620958785))) (node (node (node (lf 106501) (lf 3522869) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 864790094165835828) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 127553684004890) (lf 1695939) (lf 1695939)) (lf 69826572574823)) (node (node (lf 10805715087) (lf 3539315) (lf 10805715087) (lf 10805715087)) (node (lf 97318524493969) (lf 12885426220) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885273) (lf 17181335680) (lf 8120885273) (lf 8120885273)) (lf 8389566549)) (node (node (lf 10404368998033136959498) (lf 878300894658461736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3825541145) (lf 8265006123018195828766) (lf 3825541145) (lf 3825541145)) (node (lf 140202699514015) (lf 120956211920916) (lf 140202699514015) (lf 140202699514015)) (lf 141304224653501)) (node (node (lf 864779649745617040) (lf 1117010368419266646) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 1044957171152568368) (lf 131407143526599) (lf 131407143526599)) (lf 141304224686305))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1117015862554853472) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 11006828580) (lf 16040714439) (lf 16040714439)) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 105565196386356) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 8707556834106585333772) (lf 6241869851) (lf 6241869851)) (lf 974951)) (node (node (lf 52229017165839) (lf 136352529055788) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 1008905279020367916) (lf 12819341499) (lf 12819341499)) (node (lf 70925010313249) (lf 13288816666) (lf 70925010313249) (lf 70925010313249)) (lf 141304358985967)) (node (node (lf 55528357437477) (lf 1144040762276560998) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567457) (lf 9298276029010826690656) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664621465828) (lf 129757942956140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567))) (node (node (node (lf 92369178460292) (lf 3277139) (lf 92369178460292) (lf 92369178460292)) (node (lf 12819243183) (lf 810731499300421656) (lf 12819243183) (lf 12819243183)) (node (lf 5704933397) (lf 12617441340) (lf 5704933397) (lf 5704933397)) (lf 141303419363505)) (node (node (lf 810731505810817156) (lf 878297595049787416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 139650862661696) (lf 134702859460773) (lf 134702859460773)) (node (lf 1567305453124927572) (lf 120955675049996) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 8389615675)) (node (node (lf 87421577519247) (lf 1008913530995081268) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 1026943867054456876) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789603) (lf 1062958374448889888) (lf 15369789603) (lf 15369789603)) (lf 70927023841377)) (node (node (lf 8412526037914533249156) (lf 14362476630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 1112492471449255948) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040943843) (lf 140753461313646) (lf 16040943843) (lf 16040943843)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 105562780467244) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1035941177349128326) (lf 9933086740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104127639781)) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 136350046027806) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 1900595) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056419)) (node (node (lf 3825410069) (lf 15302418532) (lf 3825410069) (lf 3825410069)) (node (lf 1564823) (lf 138554572243056) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 129751902421006) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672121417788)) (node (node (lf 10625756967207516225560) (lf 1144021520621748288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138551351550132) (lf 8265096207105371308084) (lf 138551351550132) (lf 138551351550132)) (node (lf 9003074085041039229092) (lf 140748495257636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002361))) (node (node (node (lf 1155205) (lf 3473719) (lf 1155205) (lf 1155205)) (node (lf 128105521225897) (lf 1135009370343440442) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925315) (lf 12013797408) (lf 1925315) (lf 1925315)) (lf 61030076833839)) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 106114751733905) (lf 15301640236) (lf 106114751733905) (lf 106114751733905)) (node (lf 991317) (lf 127558113525811) (lf 991317) (lf 991317)) (lf 16980582645)) (node (node (lf 102815008776339) (lf 1026927928699289640) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 954855485616783400) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 130851816718356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104664395965)) (node (node (lf 8265006124671624741008) (lf 1080987068958376032) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 9372026958916594040896) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 120958896275516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956250817))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 1117024658647875696) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 108863462727728) (lf 16040714383) (lf 16040714383)) (lf 70926084202605)) (node (node (lf 10182981044251920580612) (lf 3211649) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1532083) (lf 131953475846196) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1044923083875680268) (lf 14967087323) (lf 14967087323)) (lf 2023639)) (node (node (lf 52228882882575) (lf 878304193596047406) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 954868679756480556) (lf 16845873339) (lf 16845873339)) (node (lf 141302345490593) (lf 129752707727386) (lf 141302345490593) (lf 141302345490593)) (lf 141304358887615)) (node (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288176160) (lf 9372063014101892137072) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621465768) (lf 129757136912476) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3244301))) (node (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 1080947480969183256) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820693) (lf 1622195) (lf 6241820693) (lf 6241820693)) (lf 141303419314353)) (node (node (lf 954862087049461892) (lf 963877532842246168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 131955623329876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 130851279847436) (lf 123709890978005) (lf 123709890978005)) (lf 16980599003)) (node (node (lf 122608365592731) (lf 1116999922052169780) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 1144037459110920236) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693667) (lf 129753110380576) (lf 7315693667) (lf 7315693667)) (lf 70927023808577)) (node (node (lf 3154452519) (lf 16644178040) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 16577036300) (lf 141300197695649) (lf 141300197695649)) (lf 2056427) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 136349106503724) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 738675004706947098) (lf 876623) (lf 876623)) (lf 9298240007368016167116)) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (node (lf 712789) (lf 15838576691) (lf 712789) (lf 712789)) (lf 1859763)) (node (node (lf 10805780631) (lf 17047249022) (lf 10805780631) (lf 10805780631)) (node (lf 2023575) (lf 139654889193596) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 8707556838504631844884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768189)) (node (node (lf 123705863954585) (lf 1035944475614822484) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 9372026952319524274228) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611172) (lf 13288996912) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304358969569))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 12550791331) (lf 1135012668878323776) (lf 12550791331) (lf 12550791331)) (node (lf 14832738445) (lf 1112510064977739808) (lf 14832738445) (lf 14832738445)) (lf 110621361578709332299202606)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 864788446912512144) (lf 17046683692) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 794649) (lf 1112518865231642718) (lf 794649) (lf 794649)) (lf 16980549861)) (node (node (lf 119859250970779) (lf 1144021519011135528) (lf 119859250970779) (lf 119859250970779)) (node (lf 16711688377) (lf 8855446054063609479208) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 6936696432321592819738) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345000124)) (node (node (lf 11208532131) (lf 1144037463741677664) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 8265105231896812109908) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659625) (lf 130854501072956) (lf 128108608659625) (lf 128108608659625)) (lf 9482770506747171700928))) (node (node (node (lf 10268844165) (lf 3342661) (lf 10268844165) (lf 10268844165)) (node (lf 59927477723149) (lf 1144050654458658936) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 16577331248) (lf 14698586323) (lf 14698586323)) (lf 1657395039200723052)) (node (node (lf 10182981059645284720644) (lf 107213659177000) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 116560715481146) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 1044925282898968588) (lf 14967070931) (lf 14967070931)) (lf 141303956185273)) (node (node (lf 88521357615247) (lf 1026927929101942830) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 1135012667535654956) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 6936714450018637217824) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881521099734106334)) (node (node (lf 125905424130211) (lf 954846693550620696) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744829) (lf 135800692301860) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315742819) (lf 129757271130206) (lf 7315742819) (lf 7315742819)) (lf 3162383))) (node (node (node (lf 1206988890263601156) (lf 3162463) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452263) (lf 8855392002071987912728) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283858) (lf 122059079008307) (lf 134155184283858) (lf 134155184283858)) (lf 1153054011731804336)) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 466983) (lf 123159664394326) (lf 466983) (lf 466983)) (node (lf 139103053717709) (lf 81373390077966) (lf 139103053717709) (lf 139103053717709)) (lf 17114816699)) (node (node (lf 8191075032088930599054) (lf 954870335869190202) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126696767532) (lf 1144046255204073516) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 64328745918501) (lf 96768029491236) (lf 64328745918501) (lf 64328745918501)) (lf 70926889590897)) (node (node (lf 11342766215) (lf 86871082631198) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 1112518859728715788) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 59930565189677) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1116979578671136798) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 16577052686) (lf 1728707) (lf 1728707)) (lf 68726792429613)) (node (node (lf 13691363460) (lf 3408231) (lf 13691363460) (lf 13691363460)) (node (lf 131404458745999) (lf 10603560990) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 14765416540) (lf 134155184283796) (lf 134155184283796)) (lf 2056437)) (node (node (lf 10671546503) (lf 1597484) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 136354475212896) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703500) (lf 96766553096206) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 70926889492573)) (node (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 8265096203806836424750) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474425509) (lf 13288898596) (lf 128108474425509) (lf 128108474425509)) (lf 70926889394241))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 1008901983707070510) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 10335739930) (lf 1679555) (lf 1679555)) (lf 1135039063399366860)) (node (node (lf 927837191354310790) (lf 3539313) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11216124835161333678124) (lf 11677319212) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 15973376110) (lf 6510272537) (lf 6510272537)) (lf 8121131093)) (node (node (lf 828750302635278484) (lf 1144021518340046878) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639541) (lf 1080950779504066590) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 8117360107336654782484) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719069)) (node (node (lf 123705863905425) (lf 1008923977362178134) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 8855446067257749012544) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 130853695766576) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751857))) (node (node (node (lf 1171591) (lf 3350935) (lf 1171591) (lf 1171591)) (node (lf 15704998050) (lf 1008923973939626070) (lf 15704998050) (lf 15704998050)) (node (lf 6375989263) (lf 108862657421348) (lf 6375989263) (lf 6375989263)) (lf 9372026984762366017742)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564830864) (lf 136351119769646) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6376104027) (lf 81373255860236) (lf 6376104027) (lf 6376104027)) (lf 16443416757)) (node (node (lf 52229017165851) (lf 125357412614188) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 837768490630152236) (lf 1531963) (lf 1531963)) (node (lf 70925010329633) (lf 96767358402586) (lf 70925010329633) (lf 70925010329633)) (lf 70927023726687)) (node (node (lf 1859747) (lf 1080990367493259366) (lf 1859747) (lf 1859747)) (node (lf 35738222010401) (lf 9150666047623862812768) (lf 35738222010401) (lf 35738222010401)) (node (lf 132506789388457) (lf 15839314028) (lf 132506789388457) (lf 132506789388457)) (lf 3162371))) (node (node (node (lf 92368641507460) (lf 3293515) (lf 92368641507460) (lf 92368641507460)) (node (lf 61027123601455) (lf 131951596797976) (lf 61027123601455) (lf 61027123601455)) (node (lf 8043744303020015894674) (lf 108864268107827) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192107185)) (node (node (lf 117108257235077) (lf 136352529252472) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (lf 1153058410315186360)) (node (node (lf 105014166282383) (lf 878304193998700596) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 1008923970718318636) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181492323) (lf 8191201133424225517600) (lf 7181492323) (lf 7181492323)) (lf 2105473)) (node (node (lf 810740302977712260) (lf 12483428410) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115557171361) (lf 16577790003) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726115) (lf 17181769856) (lf 15906726115) (lf 15906726115)) (lf 3178773)))) (node (node (node (node (lf 9518673074317735018500) (lf 3309861) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 26940786663461) (lf 864783497096069160) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 792714901700608020) (lf 127008023044231) (lf 127008023044231)) (lf 13429788191944845590572)) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976533143) (lf 14899634270) (lf 122609976533143) (lf 122609976533143)) (lf 2056439)) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 138553766936676) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 120955809267726) (lf 53332690001951) (lf 53332690001951)) (lf 68726792364093)) (node (node (lf 1297089471455674392) (lf 1080971125838446656) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1135012671898730676) (lf 8265006135112823734324) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134705812644005) (lf 15570599972) (lf 134705812644005) (lf 134705812644005)) (lf 70926084087873))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 1135006071808557108) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794255) (lf 1112492472791433248) (lf 1794255) (lf 1794255)) (lf 62129856897071)) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849705) (lf 14227767340) (lf 132503030849705) (lf 132503030849705)) (node (lf 794709) (lf 17180917879) (lf 794709) (lf 794709)) (lf 8389566517)) (node (node (lf 10404369013426501148682) (lf 878304193193394216) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8120639529) (lf 8265096195010743402526) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 122055723565076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224522429)) (node (node (lf 1008894837821472912) (lf 1135024766928781398) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953575583) (lf 9371981922920320254016) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 1062977067220303920) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 1135030261064368224) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165199) (lf 16577232932) (lf 13893165199) (lf 13893165199)) (lf 9372026984762097385646)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417827) (lf 116560312827956) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 6936696424625011425292) (lf 8255168603) (lf 8255168603)) (lf 2040055)) (node (node (lf 52228882915351) (lf 138551552344108) (lf 52228882915351) (lf 52228882915351)) (node (lf 105016045559963) (lf 1135006070465789996) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838113) (lf 120956614574106) (lf 8657838113) (lf 8657838113)) (lf 141304358985951)) (node (node (lf 55528894308389) (lf 1117024662070427760) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 9372063005305799114848) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150666052579048063144) (lf 1071986466974711916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3383707))) (node (node (node (lf 106507) (lf 3227993) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 864774695634173976) (lf 11879702671) (lf 11879702671)) (node (lf 761941) (lf 16577429564) (lf 761941) (lf 761941)) (lf 141303419347177)) (node (node (lf 954846693886673028) (lf 878300893584719896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460757) (lf 117661971955796) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846489067610) (lf 122055186694156) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8523833403)) (node (node (lf 122606218076311) (lf 1026927929504596020) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977645) (lf 1080987063388209196) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 120957017227296) (lf 15504007331) (lf 15504007331)) (lf 70927023841345)) (node (node (lf 1026919682161262724) (lf 15033565280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728417) (lf 9395658764) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846282987) (lf 1062977070173093980) (lf 16846282987) (lf 16846282987)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019300) (lf 123154966773804) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1035945575395639430) (lf 16577101844) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104396091621)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446959) (lf 138549069316126) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 1900723) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056403)) (node (node (lf 10330428900450345598996) (lf 16107724912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023615) (lf 139654083887216) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 130851414065166) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 114852675792886373586534460)) (node (node (lf 1297089473536073752) (lf 963886881576763476) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362592315) (lf 9371900851529957670964) (lf 4362592315) (lf 4362592315)) (node (lf 1062977070778040484) (lf 8707854084876131860516) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304359002353))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 1008911879311720512) (lf 15637815465) (lf 15637815465)) (node (lf 1925339) (lf 10738393120) (lf 1925339) (lf 1925339)) (lf 69826438291503)) (node (node (lf 97317584773261) (lf 3539321) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607913) (lf 16107044908) (lf 132504104607913) (lf 132504104607913)) (node (lf 696345) (lf 135805257089116) (lf 696345) (lf 696345)) (lf 16712114405)) (node (node (lf 120409073901723) (lf 1080971124227833896) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 1008898681950535720) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 140747421515796) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104127525053)) (node (node (lf 1008911880453030032) (lf 1117015865977405536) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 122058407919676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141303956119745))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 1135039057157390448) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998018190) (lf 11811577904) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946225)) (node (node (lf 10182981059645284720658) (lf 3309953) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466531) (lf 136351522422836) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 8707583855704349605900) (lf 14832853203) (lf 14832853203)) (lf 2039929)) (node (node (lf 86441664369572614550798358) (lf 878307492130979886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 1008911876090232876) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474209) (lf 130852219371546) (lf 141302345474209) (lf 141302345474209)) (lf 141304358756543)) (node (node (lf 88255274414894044026257412) (lf 1144050657881211000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 9372081028500401651824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664621449384) (lf 130856648556636) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260685))) (node (node (node (lf 147335430619140) (lf 3277149) (lf 147335430619140) (lf 147335430619140)) (node (lf 131404458762415) (lf 8265006119719660945432) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433429) (lf 1622135) (lf 7852433429) (lf 7852433429)) (lf 1153054011731837160)) (node (node (lf 954862087250813060) (lf 1008913529116033048) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 136353669906516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766869) (lf 140746884644876) (lf 139103053766869) (lf 139103053766869)) (lf 16980598971)) (node (node (lf 122606218043535) (lf 1135014320561684532) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658630518499585720364) (lf 1080989262411497516) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 59930162520101) (lf 130852622024736) (lf 59930162520101) (lf 59930162520101)) (lf 70927023743073)) (node (node (lf 6912548903) (lf 16912613500) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 1112510063635562508) (lf 141300197630113) (lf 141300197630113)) (lf 1941613) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 138548129792044) (lf 11342766245) (lf 11342766245)) (node (lf 647179) (lf 792718200235491354) (lf 647179) (lf 647179)) (lf 1135039063399416036)) (node (node (lf 783713206245908614) (lf 3309935) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62126769446953) (lf 123156577386536) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 15839158380) (lf 8120885333) (lf 8120885333)) (lf 1728691)) (node (node (lf 10805780629) (lf 963877533244899358) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361316282518) (lf 8264898036627138740254) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 87970862596116) (lf 123710025195679) (lf 123710025195679)) (lf 139105067180253)) (node (node (lf 106113677910161) (lf 1080980471888609364) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341807) (lf 8855301948771138011194) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 120958090969136) (lf 1892455) (lf 1892455)) (lf 141304358969537))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 15772115119) (lf 1144019868133081152) (lf 15772115119) (lf 15772115119)) (node (lf 15906480269) (lf 127554086658080) (lf 15906480269) (lf 15906480269)) (lf 140203907735783)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880040) (lf 102266258800686) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967193) (lf 1153057309192093790) (lf 8120967193) (lf 8120967193)) (lf 16980549845)) (node (node (lf 119859250946194) (lf 107214463729708) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416524441) (lf 9371954888128416448552) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 87971265249306) (lf 70925010329693) (lf 70925010329693)) (lf 9445872513899808129212)) (node (node (lf 1351843) (lf 1080989267981631588) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9150548947436481200212) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 140750105870396) (lf 136905372803303) (lf 136905372803303)) (lf 9482770506747171569856))) (node (node (node (lf 11342651525) (lf 3162443) (lf 11342651525) (lf 11342651525)) (node (lf 1433647) (lf 1144052853481914492) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 990888681219186736) (lf 14295916691) (lf 14295916691)) (lf 13577380161132323242032)) (node (node (lf 99516071190675) (lf 107215269789760) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 123157785346106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 96766418878476) (lf 16846151899) (lf 16846151899)) (lf 1153058410315284712)) (node (node (lf 105014166282395) (lf 1080971124630487086) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 1144019866924613676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 90170691190816) (lf 140752589668512) (lf 140752589668512)) (lf 9445881521099734106302)) (node (node (lf 125906229436579) (lf 10604380190) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 135801497608240) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 130856782774366) (lf 8255283307) (lf 8255283307)) (lf 3211535))) (node (node (node (lf 9664831620) (lf 3211615) (lf 9664831620) (lf 9664831620)) (node (lf 12819226767) (lf 9150539907251877609496) (lf 12819226767) (lf 12819226767)) (node (lf 120960574963860) (lf 15570878515) (lf 120960574963860) (lf 120960574963860)) (lf 1153054011597586608)) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 131955757547606) (lf 319511) (lf 319511)) (node (lf 9298167940976811344076) (lf 84671925010446) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16846119099)) (node (node (lf 8191210140627843104918) (lf 1116999922454822970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900734477227950124) (lf 1135043453861691436) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315693605) (lf 8117360116132747804708) (lf 7315693605) (lf 7315693605)) (lf 70926889590881)) (node (node (lf 15503532199) (lf 864777999537930270) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 1112492471583473678) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68726792478765) (lf 3326235))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 1134993977180651550) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 1112510063769780238) (lf 1859779) (lf 1859779)) (lf 13429788193594314408036)) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 98966650126366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 14764925020) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 138553498501216) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471756) (lf 1044931880103051278) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 70926889492541)) (node (node (lf 53328528793625) (lf 1008913531800387648) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 8855392014166615818286) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 1071965573972082724) (lf 130307497681061) (lf 130307497681061)) (lf 70926621089889))) (node (node (node (lf 1409392645) (lf 3473717) (lf 1409392645) (lf 1409392645)) (node (lf 11879653541) (lf 1080959577745129518) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 16577151002) (lf 1794253) (lf 1794253)) (lf 1957999)) (node (node (lf 9731956877) (lf 3391859) (lf 9731956877) (lf 9731956877)) (node (lf 11216124835161333661736) (lf 12080021548) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 991319) (lf 16577839214) (lf 991319) (lf 991319)) (lf 8121131061)) (node (node (lf 1269787) (lf 107213658357800) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1144001175226777630) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 103364025614356) (lf 140202699612319) (lf 140202699612319)) (lf 141304224719037)) (node (node (lf 123708011454617) (lf 1026938375871692886) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 140749300564016) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751841))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 128655344124066) (lf 1144031962760986710) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731087) (lf 11006271524) (lf 7449731087) (lf 7449731087)) (lf 9372026984762366017710)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 8117234002149041668108) (lf 6241869907) (lf 6241869907)) (lf 991351)) (node (node (lf 18144022421519) (lf 126456924258348) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091634) (lf 864790088797028396) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8657838173) (lf 1044931880908357658) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634747966)) (node (node (lf 1351717) (lf 1117019164512288870) (lf 1351717) (lf 1351717)) (node (lf 35738221944865) (lf 9298240000213807661152) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899561) (lf 15973531758) (lf 136904835899561) (lf 136904835899561)) (lf 3227907))) (node (node (node (lf 92369178378372) (lf 3342667) (lf 92369178378372) (lf 92369178378372)) (node (lf 61026184060943) (lf 136349643374616) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 12616958003) (lf 1744981) (lf 1744981)) (lf 141303419363561)) (node (node (lf 117110136316053) (lf 878294296514854936) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 13288701964) (lf 68725987057749) (lf 68725987057749)) (lf 2056315)) (node (node (lf 122606352326799) (lf 878307492533633076) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 1080981565829988396) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 13288865824) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 1026919682362613922) (lf 12886081600) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197728441) (lf 1112467182681440268) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846266603) (lf 130857722298476) (lf 16846266603) (lf 16846266603)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1008898685172187176) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575865442498) (lf 9932529684) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13429788193594314358828)) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688749) (lf 123155906297886) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951430) (lf 14899142750) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023651)) (node (node (lf 1677910037) (lf 14362894422) (lf 1677910037) (lf 1677910037)) (node (lf 1466519) (lf 136354877866086) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 122055320911886) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 10625756967207516225560) (lf 1116999922857476160) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138551351550138) (lf 8855301945472603127860) (lf 138551351550138) (lf 138551351550138)) (node (lf 134706081079461) (lf 129753378816036) (lf 134706081079461) (lf 134706081079461)) (lf 116061638510497148122693696))) (node (node (node (lf 172037) (lf 3408183) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 864793392700719162) (lf 15637749925) (lf 15637749925)) (node (lf 1925327) (lf 108862388985888) (lf 1925327) (lf 1925327)) (lf 69826572574799)) (node (node (lf 97317584773263) (lf 3408249) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783057) (lf 14362001452) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967253) (lf 17181892736) (lf 8120967253) (lf 8120967253)) (lf 7852564533)) (node (node (lf 10404369013426299748362) (lf 878307491728326696) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953526453) (lf 8265105202209998159902) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 15570468884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664527069)) (node (node (lf 1008911880453079192) (lf 1144031966183538774) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 9150666030031676768320) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 13289095228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 1144037460319125600) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 999889283538378788) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 117659824472116) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 891800696545083404) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 34636696870927) (lf 139651063988268) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528627387) (lf 864793387331960876) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490653) (lf 122056126218266) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985919)) (node (node (lf 55528894341157) (lf 1135039060579942512) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241712) (lf 9372081019704308629600) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1080992019110461608) (lf 122060555403356) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178765))) (node (node (node (lf 122891) (lf 3178845) (lf 122891) (lf 122891)) (node (lf 16040468655) (lf 954846689523761176) (lf 16040468655) (lf 16040468655)) (node (lf 6241820693) (lf 135805256826940) (lf 6241820693) (lf 6241820693)) (lf 132507057856689)) (node (node (lf 954862087250813074) (lf 878307490654584856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1567320846287716436) (lf 15570403340) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 17114833147)) (node (node (lf 105014032031887) (lf 1035935128759353396) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 1117015860944044076) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 122056528871456) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808625)) (node (node (lf 1026919682362613892) (lf 15302000740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115288670369) (lf 12013633548) (lf 106115288670369) (lf 106115288670369)) (lf 1958123) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 1333096279248805926) (lf 125353990062124) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8486466157489704943750) (lf 990890334245060628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507057823949)) (node (node (lf 96217938927759) (lf 3162479) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605737) (lf 139648580960286) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 1900663) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056371)) (node (node (lf 88520954929301) (lf 16644595832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 138555109113976) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 140747018862606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768237)) (node (node (lf 88521357598865) (lf 1008922877850550356) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592303) (lf 9298167918430513791028) (lf 4362592303) (lf 4362592303)) (node (lf 1099005867797004452) (lf 103365904662576) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304359002337))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 1080969473349779520) (lf 15637881001) (lf 15637881001)) (node (lf 1053962173398220994) (lf 16577200160) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 132503030800529) (lf 16643981356) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120868889) (lf 127558247759923) (lf 8120868889) (lf 8120868889)) (lf 16712114389)) (node (node (lf 102265185853586) (lf 1116999921246863400) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526441) (lf 8264925063722461151272) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 8707854076080038838292) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131228)) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404901) (lf 15570796604) (lf 132506789404901) (lf 132506789404901)) (lf 141303419248833))) (node (node (node (lf 10268844167) (lf 3260741) (lf 10268844167) (lf 10268844167)) (node (lf 59927477723173) (lf 1144046256412147824) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470404365078758055954) (lf 12013928496) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 70926084202545)) (node (node (lf 83418980840614172431630340) (lf 107212585435160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 139650057355316) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 90169349013516) (lf 16846135515) (lf 16846135515)) (lf 13872528070710259515448)) (node (node (lf 86441664369572614550765582) (lf 954870335063883822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 1080969471201902636) (lf 12819325083) (lf 12819325083)) (node (lf 140752589668572) (lf 140747824168986) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 88255274414894044227608580) (lf 1144052856904466556) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 9372081032898448162936) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925227) (lf 140752253354076) (lf 1925227) (lf 1925227)) (lf 3293453))) (node (node (node (lf 1206988890263601156) (lf 3293533) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221903) (lf 7896161310237346398232) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 2023622) (lf 121510330785941) (lf 121510330785941)) (lf 1085498367919587504)) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 138552693194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928845) (lf 8707854071681992327180) (lf 123709890928845) (lf 123709890928845)) (lf 17114816747)) (node (node (lf 122608365592719) (lf 1144021519816441908) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687724) (lf 1117024657037197356) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6778806309) (lf 140748226822176) (lf 6778806309) (lf 6778806309)) (lf 70927023743041)) (node (node (lf 11342766243) (lf 17046831230) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1112511163147206668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68727060930667) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 139647641436204) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 108861986332698) (lf 876635) (lf 876635)) (lf 1080994218402152652)) (node (node (lf 927828394321764486) (lf 3441009) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681343016) (lf 136350717116456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167513) (lf 15838666860) (lf 5839167513) (lf 5839167513)) (lf 9224480056518695862450)) (node (node (lf 101715631349909) (lf 1008913529518686238) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543157) (lf 963857187447603230) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 1044923084412551188) (lf 140202833862871) (lf 140202833862871)) (lf 139105067180221)) (node (node (lf 123705863954577) (lf 1117009268907638868) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228341791) (lf 9298023806540972556346) (lf 4228341791) (lf 4228341791)) (node (lf 1612353544697692198) (lf 122057602613296) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 12483674274) (lf 1008922874427998292) (lf 12483674274) (lf 12483674274)) (node (lf 129757137707148) (lf 127554087215136) (lf 129757137707148) (lf 129757137707148)) (lf 132507192058031)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 116559910174766) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 991257) (lf 135805525622892) (lf 991257) (lf 991257)) (lf 16980549813)) (node (node (lf 981886983952621714) (lf 107214866432044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 954858784151683116) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 6493992588950267789338) (lf 53332690051105) (lf 53332690051105)) (lf 9335178535360133824700)) (node (node (lf 15235063971) (lf 1117018065000661092) (lf 15235063971) (lf 15235063971)) (node (lf 35738356260913) (lf 8855446078252865290324) (lf 35738356260913) (lf 35738356260913)) (node (lf 132506789404841) (lf 14765572188) (lf 132506789404841) (lf 132506789404841)) (lf 9482770506746634698944))) (node (node (node (lf 11342651537) (lf 3195211) (lf 11342651537) (lf 11342651537)) (node (lf 26941189316623) (lf 86871619387416) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1112510066051481648) (lf 14698602707) (lf 14698602707)) (lf 1657395039200722992)) (node (node (lf 117108257235091) (lf 116561319952468) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 125356808634426) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 1044931879968833548) (lf 14967070875) (lf 14967070875)) (lf 9445854497302812360888)) (node (node (lf 122606352326811) (lf 1116999921649516590) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 1008922871206674476) (lf 1548349) (lf 1548349)) (node (lf 140752589652128) (lf 96767761055776) (lf 140752589652128) (lf 140752589652128)) (lf 9445881521099733975230)) (node (node (lf 125906229469349) (lf 11275468840) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 16577511475) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960547) (lf 140752387571806) (lf 7449960547) (lf 7449960547)) (lf 3244303))) (node (node (node (lf 112159850864772) (lf 3318163) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040583343) (lf 8265105198911463276568) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 16577790150) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1007733)) (node (node (lf 14429659287) (lf 1144021517937393688) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 139652339056726) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329612) (lf 6936696425724523053070) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104910) (lf 1135014320964337722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126696718380) (lf 1144050653250650156) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7852564517) (lf 8707655926492527198244) (lf 7852564517) (lf 7852564517)) (lf 70926889590849)) (node (node (lf 11745419427) (lf 963857191340261406) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 9529876494) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68727060930661) (lf 3440927))))) (node (node (node (node (node (lf 286727) (lf 3359011) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 1144001176435408926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 827477) (lf 1112518859862933518) (lf 827477) (lf 827477)) (lf 13429734148749317144620)) (node (node (lf 25840603750407) (lf 3539303) (lf 25840603750407) (lf 25840603750407)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 16577691740) (lf 122609976631495) (lf 122609976631495)) (lf 2007251)) (node (node (lf 14429642887) (lf 13087752250) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 139653010145376) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 103363622961166) (lf 1826911) (lf 1826911)) (lf 70926889361469)) (node (node (lf 53330676293663) (lf 1026927930309902400) (lf 53330676293663) (lf 53330676293663)) (node (lf 105565801365684) (lf 7084387492795500675124) (lf 105565801365684) (lf 105565801365684)) (node (lf 134706081112293) (lf 120957285662756) (lf 134706081112293) (lf 134706081112293)) (lf 70926621089857))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 837768496401563700) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925325) (lf 990876586591281178) (lf 1925325) (lf 1925325)) (lf 69826572574827)) (node (node (lf 88520417992845) (lf 3424627) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751783081) (lf 12482723884) (lf 106114751783081) (lf 106114751783081)) (node (lf 712729) (lf 17180917811) (lf 712729) (lf 712729)) (lf 8389566565)) (node (node (lf 10404224882845061103626) (lf 878297596123529256) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705081) (lf 8264925058224903012382) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 13288767508) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 123708011454609) (lf 1080981571400237142) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 8707854091473201627184) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751809))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 1080987065535823968) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 12013830180) (lf 14966972615) (lf 14966972615)) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 102266661453876) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 84671790792716) (lf 8255152219) (lf 8255152219)) (lf 1040503)) (node (node (lf 52229017165847) (lf 131954482479148) (lf 52229017165847) (lf 52229017165847)) (node (lf 11585104751532957909018) (lf 954862082686615596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321697) (lf 103364428267546) (lf 6510321697) (lf 6510321697)) (lf 115457138711704186634616894)) (node (node (lf 29140078370853) (lf 1135033563021803622) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567473) (lf 9372026976508780085344) (lf 70922862567473) (lf 70922862567473)) (node (lf 136905372803241) (lf 17181491328) (lf 136905372803241) (lf 136905372803241)) (lf 3514795))) (node (node (node (lf 92369178460294) (lf 3227987) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879702695) (lf 8264852997332330070040) (lf 11879702695) (lf 11879702695)) (node (lf 6241820755) (lf 12617932860) (lf 6241820755) (lf 6241820755)) (lf 132507192074417)) (node (node (lf 117110136283269) (lf 107212584615960) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441861204) (lf 1062958373106712588) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 954870335466537012) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 1144031961552699436) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 127556637687840) (lf 15772459235) (lf 15772459235)) (lf 70927023841393)) (node (node (lf 1026913085091496068) (lf 14228258900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557105825) (lf 1112477078286237708) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941739) (lf 140753327095916) (lf 1941739) (lf 1941739)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 1080956279210246184) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963883583311200390) (lf 12013699092) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104396091627)) (node (node (lf 9961593105864873598986) (lf 3260781) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 131951999451166) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 16577708126) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023635)) (node (node (lf 2214797333) (lf 15033983072) (lf 2214797333) (lf 2214797333)) (node (lf 1564839) (lf 136355548954736) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 15570419726) (lf 69825364451359) (lf 69825364451359)) (lf 114852675792889672658288700)) (node (node (lf 1297089473536073758) (lf 1135014321366990912) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 138551150198964) (lf 9298023803242437673012) (lf 138551150198964) (lf 138551150198964)) (node (lf 1099008067021611234) (lf 130852890460196) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 116061638510494949099438144))) (node (node (node (lf 303109) (lf 3424567) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 1008908580776837178) (lf 12416589993) (lf 12416589993)) (node (lf 1794243) (lf 10737836064) (lf 1794243) (lf 1794243)) (lf 69826572574767)) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 15033172012) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 1112511168515915868) (lf 6510256153) (lf 6510256153)) (lf 7852433461)) (node (node (lf 85232590957989897410068490) (lf 954870334661230632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622761) (lf 9150593953745941037086) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 129752305074196) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664527037)) (node (node (lf 1008911880453079184) (lf 1026943873429831776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819325103) (lf 9298239982621621616704) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 1062958376327938108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250849))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 1117018061578109028) (lf 59927477755949) (lf 59927477755949)) (node (lf 14966972559) (lf 127554355093540) (lf 14966972559) (lf 14966972559)) (lf 1974385)) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 123157382692916) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 87970325725196) (lf 8255135771) (lf 8255135771)) (lf 2023655)) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 1135009369000722476) (lf 12685107355) (lf 12685107355)) (node (lf 123710025212065) (lf 15570518042) (lf 123710025212065) (lf 123710025212065)) (lf 141304358887647)) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241696) (lf 9298276037806919712880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425576) (lf 15571058780) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195149))) (node (node (node (lf 221195) (lf 3195229) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 1008889885857513496) (lf 97318524477583) (lf 97318524477583)) (node (lf 696341) (lf 1622067) (lf 696341) (lf 696341)) (lf 141303419347121)) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 125358553464916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567320846489067604) (lf 129751768203276) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 16980599019)) (node (node (lf 122606218076303) (lf 1080971125033140276) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 1135030259721961516) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 15570567200) (lf 1876069) (lf 1876069)) (lf 70927023808609)) (node (node (lf 1368103) (lf 16107307120) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 9396215820) (lf 141300197695665) (lf 141300197695665)) (lf 1925347) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 1333096279248805924) (lf 131951059927084) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 745551) (lf 720660606197432346) (lf 745551) (lf 745551)) (lf 139104127590605)) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672361) (lf 11274649640) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272597) (lf 2023656) (lf 6510272597) (lf 6510272597)) (lf 1859795)) (node (node (lf 10268893333) (lf 16913031292) (lf 10268893333) (lf 10268893333)) (node (lf 2023591) (lf 139654620758136) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 84672327663636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768221)) (node (node (lf 106113677910169) (lf 1026937276360065108) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 9371954894725486215220) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 8707709976285125509168) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304359002305))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123428) (lf 1116998270368809024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906611405) (lf 990879885126164512) (lf 15906611405) (lf 15906611405)) (lf 110621361578709332567638062)) (node (node (lf 792721505079378060) (lf 3219847) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132504104607889) (lf 16912449580) (lf 132504104607889) (lf 132504104607889)) (node (lf 991329) (lf 135805257105502) (lf 991329) (lf 991329)) (lf 16712114357)) (node (node (lf 119857371898002) (lf 1135014319756378152) (lf 119857371898002) (lf 119857371898002)) (node (lf 12953526425) (lf 8265006128515753967656) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1062977065341255700) (lf 1843297) (lf 1843297)) (lf 9445872513900345131196)) (node (node (lf 10699552943005363372067) (lf 1144037459110920203) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 129754989428796) (lf 136904835916005) (lf 136904835916005)) (lf 9482770506747171700960))) (node (node (node (lf 11342651527) (lf 3293509) (lf 11342651527) (lf 11342651527)) (node (lf 59926403915789) (lf 1135043455203901560) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 11812134960) (lf 14430150867) (lf 14430150867)) (lf 70926084186161)) (node (node (lf 10182981059645083369476) (lf 1597584) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8117306059743079727116) (lf 14832853147) (lf 14832853147)) (lf 141303956283625)) (node (node (lf 88521357615255) (lf 1008913530592428078) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528610971) (lf 1116998268757737516) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709958095008) (lf 6493992592248802672672) (lf 123709958095008) (lf 123709958095008)) (lf 140203773386943)) (node (node (lf 99517145063587) (lf 10201727000) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421857) (lf 135800423866400) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449976939) (lf 15571075166) (lf 7449976939) (lf 7449976939)) (lf 3326221))) (node (node (node (lf 147337511018506) (lf 3342685) (lf 147337511018506) (lf 147337511018506)) (node (lf 11745419407) (lf 8265096191712208519192) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 120959567364147) (lf 134705007206549) (lf 134705007206549)) (lf 1153054011731837104)) (node (node (lf 10268893331) (lf 1080971123154092056) (lf 10268893331) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 139652204838996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218709) (lf 1062977064804384780) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 7010483411371519295630) (lf 878307492936286266) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126696767540) (lf 1135039055815114796) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852630117) (lf 1062977066146562080) (lf 7852630117) (lf 7852630117)) (lf 70927023611969)) (node (node (lf 11745435815) (lf 756691608480841758) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 135805256433676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792478821) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 864786795630952494) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188972554) (lf 10335182874) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1135039063399416012)) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 91882494649641645491191848) (lf 138549740404776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 794711) (lf 16577822828) (lf 794711) (lf 794711)) (lf 2007157)) (node (node (lf 12416393365) (lf 1116999920575774750) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 1008893184392396830) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 90169885884436) (lf 123710025162911) (lf 123710025162911)) (lf 139105067049149)) (node (node (lf 123708011454623) (lf 1135023667417153620) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 8855446063959214129210) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777123) (lf 15570698288) (lf 131407277777123) (lf 131407277777123)) (lf 141304358904001))) (node (node (node (lf 1543626759) (lf 3309885) (lf 1543626759) (lf 1543626759)) (node (lf 15704899746) (lf 1080980468466057300) (lf 15704899746) (lf 15704899746)) (node (lf 1695823) (lf 1112518861070893088) (lf 1695823) (lf 1695823)) (lf 140203907735727)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880016) (lf 123156980039726) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900407449786155032) (lf 140753058660403) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16443547861)) (node (node (lf 1302559) (lf 107215269134380) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 1008901980485435436) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 90170288537626) (lf 8657838175) (lf 8657838175)) (lf 9445872510601273245884)) (node (node (lf 1368227) (lf 1135032463510175844) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915945) (lf 14899789918) (lf 136904835915945) (lf 136904835915945)) (lf 9482770504547611443392))) (node (node (node (lf 756688309946728580) (lf 3244363) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 61026184060967) (lf 10200907800) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 999895880608145456) (lf 14430134419) (lf 14430134419)) (lf 132507192107241)) (node (node (lf 117110136283283) (lf 123158389719136) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568007182266614972436) (lf 131953878499386) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 8707655913298387664908) (lf 14698569883) (lf 14698569883)) (lf 1153058410315284664)) (node (node (lf 88521357582479) (lf 1135014320159031342) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 1080980466318344236) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 1044931881311010848) (lf 6913040483) (lf 6913040483)) (lf 9445881518900173848766)) (node (node (lf 125905424130181) (lf 1179692) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744801) (lf 2023475) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255299691) (lf 15839592556) (lf 8255299691) (lf 8255299691)) (lf 3260687))) (node (node (node (lf 112159850864772) (lf 3342687) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040452239) (lf 9150548914451132366872) (lf 16040452239) (lf 16040452239)) (node (lf 134154714497172) (lf 140750776959027) (lf 134154714497172) (lf 134154714497172)) (lf 111830139851395718072385586)) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 125359358771296) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 87970459942926) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2072701)) (node (node (lf 8191210140627843072142) (lf 1144021520219095098) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 1144052852273938476) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418382426148) (lf 103365099356196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926889525345)) (node (node (lf 15503515811) (lf 1008893187614048286) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 12013649934) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129722662957) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p36145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10242bd8d829ecf3c3c057883c9ecb007421a4f6389ba04e27b0c1c304893be62a88ef89ebf1d5c2984f5d8e9e1922787cdc31e1e33927adc03901053d5e202869c907b3bbc670883d1ac9222e0dd823c907b0f1420c8dc31a121824222888b111e371445b88990bda206c41e82a306f2096c7ab4f59818203a27abc343048136be6d7807c9eab0cdc1fa4f3d8a7613aa0eac2d703a93ce608f831a99c333846d64daf884a04da670cce11dde3ce40538daf027e05940ac843f0836106420b8dc31b7e352430484411112371445a87f31e7a04aa7a9c043023601827a8c43f02ca3c627a7c25b07760a8a7a6c00f02753d0e2a0818e9b5f36bc6704f2d887e3cb2787c0291e1d3ce66d68ce11aca3bbc20c8f43078a10fc79c4f4b814a3d26021809e9e8f00e47a2c1bb03c53bbe1278dc29b5f10fc78e4ce1883610647a28daf19c209447774f4599ca339c20d841900ee1f5443e88911e8718246e14f41913220f2673c24f049a339a3ebc8430fad3cfe20d80769e7b0d0c79dc27f0bda091400b809e900722644014f3980860294445809f116e096c40d82a29e6f0d0c79ac5ed04813cce40d8f31916e21ba797c5ed0c913cb613f80a09e5738c42754f298bda10d2793c04301453c8e268874f1e453c962688f238a9a14c2790c27f1e3f17b47334f1d8086029404e4f1b81821cfa78cc0430152027278bc3431e2b17b41224f1381823c4626e81369e1f10647724f0d8da21b3429a4f0b884a1084784c6d10d9a14aa783c175076e028a782c1bb00413c0e11480649e030b5c0f44eff869e04e277ececd01763a9a3fcc8990ff13bee0dd82449df31d3c29847198e321c9434e4ef78092104277ac427084219942d186429de706ec0f34ee59dca01d2778c70b04b23bbe3048e0300ed3bb629988749dd70f7c1f8831a9dd3108c773c2d505a60082772ce030c113b8e7658df89dc3168c2084edf8f8218fc3dd4edd84fe027a76dc87d10393b663a787b69daf3b5c6ea85391bb93b5e29f85451b993b5621d80829da710046fe831b0822104c0fa84470042117c2474ed19d9e088418d4ecf846a047c0324e2f886e38ba766c06b004a01ca19dc06300c20cec0914ecb82be058c18d4ec9804a01e470186068a6721f4448452f8a6610ac2974ec78202123a415c6cd076620aa3aec6cd0eb93b1637386c70ece18bc3a24ec3860a0c040c04ec18a9e1402432c865083d3afe07881229d7b1f6c75dc8b71115387e3658e1e9cf339e416e4eb9867e387a75bc5c71d5d3ad61d6879f07f93ace182830102ed3ac642288c5918e2312757c6cb067a1b72756c4cd029e04a2755c31107f93aa674f807490a322dc4284ea782523a9670387cc9d470414750c45709213a7e3eb884310b1208e4588822906b231c41a4e9d8b7a3a6e0fd85b09d33160434e4e9782fa0b7273bc6cb067a39da74ac6cb0b8a1b72749c6570caa3792748c3ab07f920a61db864690431ae441047c98f9220a216ec2c705b93a3e36686ed0eb122861678385065a1af4179481591422052746c32d03d13a2e42488af916222ba744c6b90e710bde16782f69d0f0b3c19682f29043184c39b417d904222b20bcc179062205f2742c18b0f9e3a0e45b88009d031af439c484b8f92212a442c8a1110939fe36586b31cf60c0c36e4e7d8d961adc19986dc9cf715942d84e79908e208645e882090571be43ae47cb8f9620ac17e48139162204a73bc6b10db9227e450889e8d2b1a5418d4e758d820bd2739c27106351fc60f185968f8f1f1c3f84e7185a21b3437c869c9cdf1b242af859c85e30b3c17842f5859e0bd2736c6e9068b0b241a24e6b8dda1d6a734c5e71ccf06ec11f4e6581a2398e42a87e991321fa2730c45708fd1cfe26b813685df0b3c177473b8e7e1a0c39d4e5f8da203f422b848e9cbb1b2c3598e4097a31b2c5e84e438d761cf21e9c39507a6384e17e8e13108916663658e428b271b3c0ff856b0b5d0ffe2c986850b310fee1ff830107f52f4619e86b50dc12f3e5d48bc70f0e2f2a5d6cbad179e1dac5e84e5b82ba396606081369caf1afc2c74e558f420eb43ae43ef87de0f7418d4e53911a394645588529c9f0c3c1fb4e49887200dc03e441188021042371c6cb067a1b8a241ce4906221d7a23dc47b0d0e120a726c6830d2611e2725c2d501fe37f2724c6cd091e1a4c3ac4e41867a1b8253dce4114f629fc24b8a809c8f039423f4e45867e1b8a721c33f0dc1390653a8a7d093629da53ac4a1095a29d271fc6b30db538f6013824900ea38ee1508e398f9e22dc40d4e37813a027c0318061020a0ed419d8dfc9c6b09b43234e338fa638c644c88729c5f179c21a4e2d8bc210d2715c1c30d3938a608d80e8901721f44054e2788e213b2712c4d90d39388e132808c9c43137421a4e01804e380403ac06b00e9387e35886de811b01b40464e1d84d6027a70dc017002208cc0314e19866e0ff270bc8bd1149385632986069c27231c4154e11844a018a707c01f002e168c2084e0d845a018a705c7cd0fb322d43ec4e0982320c6a703c8b50fe538163fa88b70fb5380e448887d0fa938060e888098fa222ac4044dff889a192a6fec6cf03f60c6a6fdc3b30df20d6a6fcc451014537de0ec81df004137d636686411be7080c2d94df183f616ba6f7c0fd091d37b618e835f0799) (ReplayFast.packedGroup 6 0x1f0e3e1800a9d731b2c75c4ec587463b1274dc6cf1d353a763678e9c9d8f117c7634e6b8d9a39aa74ac33d1d2939fe2db8e7e9cf71b3c73d4e558d9a3952722c6cb1c8938fe3658e3e9c831b2c720441588021052206c40108191d6636687588ec31b343b0475b8d9a1d6a231c40308c51b8636586e08dbb1b2c36e46db8d961b6a3afc6cd0ebd032e16a80ca8dbf1b2c36f42f3859e0bca2d8c6cf0b6137ce3678df28b671b3c2d945ad8d9e16b26f8c6cf1be116be36785ae88271004209440f8802103a2b6c4050ad9383e2248e0e9bdf1b446f7448d8da2123224ac6d10929123e368848e89271b44249404d88a2013272ec5c51cb93fb6056826b02b202842168e669e7f36547f68f3f19c53fee0568ea7809e112c70e407980d602ec75380789fdb36b47f68d949ff316ac1034ff7816a01247fac0351c213fce63381bb03ce078c36082f29fe30c6c08e82e501d13fbe22484349dc713547714fed9b6e01ac02480b51fca3494012846f1b6a08cc03180351afe095c2bd80791fd73a7c2044fe9806a3c127f3c15b02ae0c6a7f2c0b500923f8e08d8fe1806601827efc3590d393f762b480209fb711bc0684fd9884210ac27e426f84de0c6a44dc87d11353f5e13581bb047a399c21685f106b602827eac7430c6d3f4e1f68fba9fa31bcc1214fbb808a3eea7e7c3db04e60b0279fc0b31e7d3ef60578f3e9f77011c18d4f859ca6181a79fc4391e7700c403e4f2d8376385a034c23300cf019c00680689c2f17b4136823e99c31c2c2754281850236b220dc2fd0cfe385c416428188363eec670864f087e3cfc7c28c710502056479d42819f7633847c28f2c83db08ac18d41e583da00440f2404d809a0a0404f4f8581523cfa79dcdfb1e753e0e1fa832d066e03a27b4c16906353cfe7c28fbb19c23e0c7b48f3e9f0b10fc7c28fbc9dc7134c34e4dfb9bf63b8a7c2cfbb1f0a33847c180a51e7f35946df813f19ca3cfc3e7c7cf116e20042a0881c9f0b3eec7c28ce09f7b028413f8fbc9f9b08d418d4fcb85b2363a7dfc2d901ad20ce17e884d10653eee20d8fbf0836193c21f8fbb0e9e3b8a3fac8b70fe93d862f78f609f930c6c026827701453a0e0c9886f9d0621ba7e3c5d30ba215942d94fc584120a727e1c6d70f813f0601a822d03d93efe6e186571b8d3ef620d8fbb9b86194c6e24fb9916e1f3a7dbc3cb14653ed620184349f670b446fd4fb1930a26443b7898c90e721cc44c88549f5f12bc2764fad8dee1d727d5c70b0c113ea671c82a29f4f09ec18d4fa580863e8e019805e9f370eac7cd817e86b70b441d8835a9f4309fc6fc4f9f8a9213aa7cec2d106b53e6e18283f489231b442484f998d3a339c20284349f2f0b5c0774f95878a0a8a7c9c3c706f13e460dd82429f1f1b643df4f8d84fe3cd240fc843103d3e0e1278f829f170cc40f448a5914a19fa7c4c037018203c27c3c01703cd3e1621f827f1e4d3e0e1238f211b193e062a384e89eff152c0c74f7d81f20cea7bdc16f1e253d3e3de8f4f0c913de623285028837106c6d647e5916e1f927bbc46b09d13dd618883f49d471b447514f73821e03427b8c0d70fcf22ac3f347f38fe622d44274f6f837607a27b6c4050bde10d27a4c5f11079223e0e18020907b17bc34e441b907a1bfc20d8dc3111e1c147a48dbf19c2110c6848f69887e09fc7a54f518fe622d43ff4f499b8e3bbe2a6843909a21402771c27f1e5d3b060528e489d43010c01880a500c5201642188049d1b1b447504ce78bd617a434e441b907a106c447cdc30e1636f240ec3c5031d106e41e841b103a339c6708dc31b7e110c68487051b8e154c7468433111d3a3637f850099cf1bfc448c4d11d81207620d883d084e20746708dc31b7e1c142218dc71a12154c447c7051b8e31c463a86ff087e3704332827f0c92191c3a885a510a60c140258ee290a73bac18d86d90f81207620d883d1b861c146e3881d1ea234242228dc51b8219944f7481d8e0a371c2a784250dfe10fc6e080a91a1211146e28ef90e9e19940cd87bc8837339c21f841b19ca35946df8f3f078a110c3ea8d0910fa2074151825b1dde3d2220dc41b107a1bfc2688dc30e0a371c2a685008837339c41e843f084e106c22284431b8633946b28dc51b7e1c1479f83c51b8e1f543a7887d103a0a8c4478dc08837214c2138ce7107a0a1c21f8419083633846e18ce51aca34243828f3f078a371c3ea887d1122207430382a3054a15bc2bd8dc104b608246c186650c9228d404f875107ea003400b8e8c8837214c673843f0836106463a8dc319ca35946848077078a1f5443e8891103a181c15182a50ade15ec12d82091b06028404f817502e6003400b804d1ed207a2447c25b111d3da6167831b065a28427b3c2e50635214e6738eef084e339c4298dc29e1f0a8c0c7825b027e028a777c287016e010c21f841b19ca35946df8077078a1f543e7887d116e207440082a304b6028c09f8f4299c337142208dbe911f19943244853850e02dc021843f0836106420b8ce51aca01dc1e287d50f9a21f445a8891103a1fcc30382a30af6096c6c180a3027e05bc0dd8d49048a0d0c095483d9b5a3bbc787883d19c210646e18d090c12110c446888f1b7e22ac44c885310e63d9c7b48dbd082e3dae23584ec9ed310e42a784d109fa01f423280230072)) (q (ReplayFast.packedGroup 6 0x40b629b902d1b66130c819c46d09d140be12b8d7f0f9a01ac7338433205e349472c90319f46351a817c7d31c621f34035900d205b14dc2a88dbb0e0640ae23684eea0531324813c0bb0259407612b8d7f044a019a80dc6090e0636ec2a8900d9b66130c4164fd3806a3f4a770c11d1b623b846db4fd3844a017a7d1c4c910593b8605a81af07e636ec39d87030a8a2c126fdc3db1fa52bae0278ee089eb046c7d1411d823a10fc57584f51a0e05946d984411b7236b402780a91db92bae27a8d07023a10fc78c44f5823a10fc2228db91b5a0124575411d9b6e13d46fd85531b76195c6ca8db5023a06640ce80689bf736dc6fd8fff023a13d46db900d023a13d43278db718ce31ac6dc86511b7636d41f9901a9bf7047427a864f1b6e319c3e687d9203a36e48138d0708a205646fd8f8ca04f04fc3278db5011e096c6d685ed204b1124811c5a30c8d403632788bb016a40340cb80691b69403605a8c6718d606cc07c811b024234948108ead2019408609f816702b636cc6a3901f899a22a280ec64f0ca2194c6dd8d951b6a0fcc6338c6b203702d411981b30582403e07c8121076a09d6133831a823b13d43278db718ce31ac13a811d0aa636ec32886571b6a36e46ca88bb016a08cc7e7900f203204840d281192019406605a81a91fa6017a807c02300e9047608e8fff9b2a06ae1288076823b04746dc88bb016a06ac08d8d251da3009403a48bb84ae3cb46bf411d8ca2194c6dd88bb1b29045608a811d063509d627a864f1b6e1f343ec88611da2154c6dd86510cae36d46dc8d9504ea153c6d9853718ce31ac7ff8d470e7e003c00a80c5016a08cc02f8fcf02420694806c31b04e20b027ffc14f099a14542428dad0892168c20a803d01153b4627a8db7201e194c6dc8ed1201a341a768c4f51b6e403c3298db90cae36ec4268db30f9a1f647688d470e7e006c2f6823f04b63ffa80bc5830b3e15b2768ce070fb23b440a7808f202b096c79a42759a0e0286056827508a20282807cdb709ea403c6ca8c6718d640546a3873f002a006c06280b5035606bc09083db06363ab413882070b4a36d280acd950fa21f9c05a81ab0216046c69280251fb702ec7ed500f9b2a36e43288dbb11770fcc05a81ae89eb319c63588bb09ea341c80781591a8e231c69280a902363e9480a8ecb046a36d280ac04303ee07d4809c09f085a08fa808c7cd00d620b2807c4f514eb29d4683500d88a23c62805c44b009e028a804c0c101d53ffe6d98c6b1ffd4016224840e9fff0234047803d1b5a053c2248d470e7e3b1c2074ed186863b44266808b000a04ba79fc5a5040d3bf63ed8e0f9f7201da575cee11b6913d679f88bb00ee1f343ec84f5027e023c12d82651b5a36e42f6823f1c1e36d227acf3f117636dc03b87d10fce1f54434889b18d63bf46a3873f09ae007405c80c1027234940128fff1b6640046dc90050bda0d641aa8435201213d42a98ec70eba11bc57b8aeb0a222a22804cefd1a8e135c39f90051b6e3cfc45d80770faa226c43487d10fce02e406280c90272030469280251ffe36cc8008db906aa3b6c1438c6718d636b4804825b04f20a8c18d83bb201940262f68db318ce31ac804900b0c9a168c2d5867b1dd60c6c806c12103594026547848f2011402e803882aa0132c042858afaa00f19946da50059b6e3cfc45d80770faa226c43487d10fce3bf46a384d70e7e02e40608d25004a3ffc6d990011b7211246d65003845a0192800c7cd0fb21f5444d806b0bae099477c808f0a1e20b27ffc54f1ffa14c43a08ef91b7221346dd846f01a2042c25c84bd035a0eec3c74ffd888e36b277ec8bb00ee1f3470387d91dfa36cc7afc14f112a3c8e002808a9dfb3cfc45d854f09a204946db80770faa226c6d684470a621d047d98ef91b7217b4120863f15653be62eb82650c6d3b4609f8125029e3ecc6d9854f09a211342984ecf809e217a764c0671d5b087c117831a9c8f112c027809c9c6f193c12b82511afe36540dd8e171b7219446dd8db507e6089c6f6c0b5058529d678c844b1b59234e02484011fd1231e09f8165115213346d94883910621e438748bd887e02b404e804f1b5922ee6db82511e7d22de0198ed0916b010c71b48b180de3bf2455c06b1d9122a60128078914f00cc76748a5889a3be244cc44d1ebd22560378eac8e8f1b0c72344838d9a120a36ac4bb14e91676364859c868f0b241a346c58d8a1b52363c6c70e8d1d163638744825f01bc097412780de049a096c06f025904ae037812a825301bc094408f80da023a16dc2c705b50b7e16382de811301b4044409180da0242045c06d011522061c98dec80e701ac039407780d601da42fc4491dc121362268f229077213441d4817909a205a421c8b110bd201e45888069083210c420480d908620323fdc8430ff51fb642187ec8fc3210c3f04831916e20c243ec8bd114921e645e88ba90d722f44404837917a20da0dbc8c7036d21a643e88d2907f21f441f44559132115242ec8ab10b9002e455800a90cf22ac435482d916a20b23e1c8b50f85218e45a889490c322d443c467f915219fa42fc8a70cfd1156434845490bb219c22a441f90c2107a42dc85f083d20c642e841e905f218c20f482d90b6107a17ec83105f9201e41782fc8f8b20b417e41b7900e06da005c7c50015) (q (ReplayFast.packedGroup 6 0x187281bc25b1cd140d61d78f9c9deb13442238e2e9c43388480b48a5914a36ec6da874f1de940c6116805e822b00b408a502f8e9e14aa816c6fb06b540ae18d901d81fe040c010501b8fb2022a80bc0bb0251403635f84809e6f02cc70b801100f538de01880af00f517ee2fb84ec8bf311c401685fb0bf213b44398ffe9c431fcc7ff4e13802a01826ffc031015e01fa634c44d1c412bae29c84e8917b012401048a58e06195c30445d9884201f21d0ce471b59047601c807a8047008c08e42819f76017a011c023015e338a08ec0230142338a08ac6071ca63ffa050c03100f5022633882270585008e6db811d1b62008c08a80a1050236e40448d071b5a013c6344089850236e42ec813f0832105c32784431b5a36cc0ae8d4700ee1f341d087d91c0e36540948657000a36ec6da80890e9e168c12d8dfe850311042228db302ca341a050c115004636dc45e8db90bb201dc6db8023022a22f46dc843f023a36c44528d07014236541408aeb1b69229645e8db9087e10642218dad1b6622941d08d94914b193c32b8dbb1b6a1d3c45285a30866190a1d0c7d50a66176432783a10c1615bc6da82330b46173245ec653088a365445e8d06822b36dc79b85d900ee3cdc08a813f023a36c43e68e131c6d3e3605a900c9f0f02d411982c29c6f341c0b281591b66351c2618f8c822b36dc0118e37022a01da632c1bd202d045679b8db7023a36c401187d31c6204542fa85d5083a193c27585391b6611346da8c651b2a195c6dd874f0c86168c6d64c6584da02d41198c651f0d406605a81b0822b1f4c71887cd1e6e36dc08e8db100d620b426084c9022a351c6dd8e590e0634942a2902a9e6f008c6db8db90ca636546da8e371e6e3b446929015816a08cc806c11b00cd3cde79b8f4f809236b279bcdb71b72175c0118e370faa14cc79b860b1b6a194c6ca80b5046615ec6bf803500c53cde6db811d1b62008c2fe87d11ca200a453ac46b08110b0605a82330581008e6db80231a0e3d3c806841714ea05946d984411b7201dc0ac8d47027e1f34703812b04fe3cda806cdb70046341c7a7811d1b6229d409f816502b236cc6a384c31f1a1f3403b4f4f84a23d3c6ca4f8d823a36c46db806b1c0e3e8c09585d706863e346dc4fed80863f960548fe294eb008c53a4fd78896013c12d80a29e9f02b412b8d7f1fda3f5a011c11d1b6236dc0118417088a110c6dc8db30bb23d3c09f815d1a8e01dc3e687d91c0e04ac0948343000a40540444f4f888a36e42ec8077083211146dc8dad088636cc7f28d950bb210fc3ea85331db6182437f87031b761544452874f08663d3a7f2c5d90742182444987d71da23f9469243a18e0640342a88dba804736dc01185d90742384c03b500783720082713c5d504b6399a709c13f0f9a1f64045803d1b5a31a642f8db498cb0fcc33482c0874336dc01185d9074201da45dc83b119d176612888bb1b290f4623584e6874336dc1d08d9504a21f4c71887d50a6604746d88e270a6e0f443048467883a13aa1e8ce270a6e0e846ca8db704a21f4c71887cd10c21f643ea8edb0fae008c312811d1b62060c6328c690e061c043848dbb1c2604542a8826109d236cc23383d10bb221f446487450932144a713c3a11b2a36dc12887d31c621f54299811d1b62389c304841d1ed53e1e2a28dba9c4f389c1d08d951b6e09443e68e070fb21f5476d8023023a36c40c18c6718ca31a463586ff0e0636ec709811504b617b479a8f87018239641ac8355085e137c019811b035a03ac07483f10d863eec447869c9f0f0d0c6a38fb30256053c6d98ffd1e9f401c7a74e27874236546db82510fa638c43ea8533023a36c46928f870c1210747134f879a4a00946db87d11ca204746d88f870bee3ffa808c4dd1149384e047808d05420a8c020803f072e0c9470983ce9fff11c42044f87823a36c40118db70e0636ec08a901087a301ac43243a1804604746db806b1b6222ec7c3826d0bb6176420e82870fa638c40c18c6518d23ffc29b84e909d61aa43818dbb07e619a45608a8f15ce0e841e88467109619fa7ffc06b11763e1c2ea826d1cce35fc3ea85331ffe15ec306500d8dfe1c0c6dd83f30cd240063a787bc9fff02d46338c6b0dfe1c0c6dd83f30cd21ef40d882c10ea23fc608c8eac9f0f1f5429987d70c121c0c6dd8865022b130426188a51b65008e08e8db11b6e36e408a900d00463ffa770c03b1fe1008e80685d700d602d480088891dc2181c03a856f004600940138d251afe046c1128f8700bd403e44d8634a01b175c03587cd200340c40ae900c9fe701240314ee1816a175c6338c6b04ae35fc01a82250376079c2b786050e0636ec1f9901d201e0ae208acdb71b7204746d88c6518d204546ca825100ee099412885d70faa1f3480085331db6226c3ec860905420a8c77c8635011a023c381870103e60e5c19286c7007e3a1e40388ca822b36dc6dc811d1b623b8408a8c6718d602d47438075004600940138d251afe046c1128ff29d0f02d46338c6b04ae35fc01a82251d0e046c7f9c1a907b64062743c2571afe06ec01a81e703c61b047f98e87024206a208ac5d700d61f543e685332036175c03582571afe40bc13382690fa638c429b85d718ce31ac8168d250076045481a8d470182396407584c108ca13a281acfa30f99) (ReplayFast.packedGroup 6 0x38c440187d10fce151c692846d021e13a40c584c1027e42ba867c233016d433608f8fbaa15f008c6b08db1215e3492865c01703d143263e5880f0429431e32485b50c9942be09b90a181723dce2368f72a0f30084832c4d7018204ec39f83b12152100471790790386111c34e817f08ea3fee244846298d33fec21b8dad0802008c6b08ce3005201cc3e687d10fa61f647038e511006419469290a1218e00f40029067215e31a2833c409095612cc0c550658052008c6b080730fa239443f387cd0fb210dc200846f217a10240029065009242bc833808ca18f10dc200906520ce022a079c40101e542be2b78db510be42ba862c1490315430e0a48541218342c40c590bf90061f7a7fdcdad19c636dc7fd8005007a00a40118d6100e61f343e887d31b6a1f643f3880310be36e422290bd1a4a00cc850808f04b609946ca823300ca042c0c4818b0776152c6dd8671057542f62378f72a17300d40308065044a02da7fdd0b91a4a00a403987cd0fb236d4024885f1b7211147fd50bb80a60c6a85cc0290046358476687d10fce3944237810f081203442bd80b9216f234c6bf50b5811636d422285a31b7142c622190b0a16702ec06850b18292022a857cdb904ca36542f390ad8cda1872855c08b1c1601ca854c4370e5a11dc2814c69811e105c2228443025236e46d98d470bc231a2850c0231ac204fc0a08f1b1a8d419e21f8445086a17846dc4ffb80463584832808b027e05048334fe78bda31a2532c23f048607dc1d78284804738dc01148c788763d6a1d0c43b01660202011c3a10046341c054804314ca04846da8c6718d608847048ecb04f6026a1d0c0231a0e02a40218a65023634946718063006a35fc7f38d950492231c1d04fe78046341c7fd8dac8047299408d8d2508de3f9c23d802300ba279a011c0231b6a2994671811b1b5a01246928db108f611bc0908a99215200d485080631b2a068c0d08aed15c6151414d8dbb0cd62bc2854cd25005235fc1778acb038e072c03a8ffd9d3e3ffa7f3ca65023634940908db51ffa08cc11682211b2a3f9c6bf4ffd9b5a299408d8d25004636d4237810b19c600a46338c6b1ffa351c05d80d1214f01cc810c7e90fa53ff6024843709ae3ff439f819902b6057427e8e091cbe169c2094ffd89ae10dc08d800f0192018c0d184fd0a021cb423f4f4f8fce1fda54dc24900e929966da8c6718d6299468380a900ce08d41108ecb074129967a78ce31b6a01a46ca8029153608b46bf824900ea1f4c71887cd1c0e08d48108033214e36c484780b90182351c26488951b663ff46d684110b7e11ac27484b709722992853d0210066338c0118db500d236540148a9b045a35fc12480750f9a1f643ea880b046a08246338c6b086e36b420090a708ee11d417885e501d2030405f8d472152103c21a84d1091d42a622484471b7236cc132909ea14f008c21b8d7f01da0b5c17881cf0e5a001c8328502a043338c6da80691b2a00a454d822d1afe092403a87d31c62088411a8d251b5a3f9c6d8847115d611ec6d98a61088e12f420885bf15e53f9e6718249005201d43e887e70f9a381c6338c6b2042429c6a38fe70e7d429e05d90a6a043338c124802900ea1f443f387cd1c0e319c63580b9214e351c26b80c506360d548108138a14f008c237843719c600a484480d11b6612e425e88910a9e2c0c3938e1ea12f070c2b64a9b953600cc8534a9b9e9e36d40348d9519c642a46bf82491a4a00a403a87d31c621f447288065153636c42388fff15d611ec6d98a61153212e425e81cb15da2bcc565855120ef1adc83b4a9b8026003c6718249004600a403a87d11ca21f9c3e68e070fb236b423784091536351c26b873f027e05746d984431c5e023c2249096953711bc67180290176422406b80d11b66072c25c854f153542a601a90a79e9e0192034c0b500d140c601a9030a14b0cd411b48c782b2231c6a350a384ce08fa850c0350242046c05a822500c6005c842509f8886053c047509d818203a484dc1d70041426607486c301d50d6e379835aa12f09946dc416582ca113c78c404d815211440268ecb1e31425605480431dbb114476e50938aa61402848c0c111a517962f285e30d3941f621b907ca11f03a4075908d8d860bc2845c1c71531422605d8894a10f070c2ca508583c6079c2c682f2a1071c9c30f40d5803602e40f182d701a90756232840703aa03b2840c7d710c941fe771869d0bca10d283ec61d0c421c9c33c507b8b5e1a5c247507989c20d6409d50238bc2112432f9022a0cb134426b8db31a8e110c832507786661b7a83ac01b03cd03ce2f08fee81db03cc00780eca0e7135426b8f9ca0e3179c11f506f89be1a72836c27f1cd141ae21b86191f6b1cb438d8ee31f6a1a72834c1591cb1419e72c8d46a0cb053c0454dff887637fa831c2330cda0af2830cfb900e9417e756805ea0bb1c8434e505b886e41663938618a0af0cbc36182f2a0ab13042688865088236ca829c3b30df21d8274cc5871d3141462b285ae910b1084216861c85fb221417e504f84b60a82025c09d00960c6a826c6ff09d9412e42a87e901ad41262b7861ca08f178432f861ca08b02e40965043899204b2820c4c309d138260908e08a07f122c0844aeb89862baa42cc859207b1f5c039503b84360a1281cc66d0b12)))) (q (q (ReplayFast.packedGroup 6 0x426434e4db18fb220626d6c4010ad2159401084130822111c7634d95823e3c0a6bfc5a70635358622384109a8f00540324d2589ba05fa635c56f1e0131a6058811c98cf178432440978856025c72c482fa01e20ba011c02318d2349401b8c671b6922962b786ff0c41106612585d7220214cc417402398d2008c6b09129087236c420c87db1e62444420c87db10a231a4894843b1b6e10e46d884250846349401b8c6718d622946a380c11cb204ec1d8816b1b2a047c7dd831b08d6008468381b91afd3656634803718ce31ac07580e908ca341c6bf82e51f76401c18d4d07805e15ec20448a588321f6c7988c69225210e46d8802320aa358220ccc69225210942118d25006e008c85a8d470182396409d83b1083205fc182810301f200840dd908e883331a489484391b62349401b8d071b6642d46a38425018236b42118049004239640b5843b1b6e008c6b0807b01623654897808f082e10642228f811b7221d429988a5049642da897cc690162365489484251a4a030409d8e59076210ec6db8427006e319c635825b1cce070c0df8d7f063615ec125811f156242642cb50b5a25234946838db3084244bc6d68049216a1042897cc69225210e46d884c91a4a341c6d980231ac200140948e0710da3e02896ce311f0136ce0118d610282351c0118d61027e052472c84dd1b6544ae01b80829a4b31a463380311a4a36d605288b51b5934966928c69004635846839129084210e46d884711b6a36cc2218149208214f426190af10da00f44308dad0a2a12142074db5a25636546928c69225210e46d884710842341c0118d611b5a0124208840f08f6122c0878db510be169c5308db9024609941808285157944ae6928c69225210e46d88471087636dc2138d0700da00b40118d61225636cc2219041098621b4438882d1ca2175c7ff8db90af609b47338d7ea25731a405884210062008c6d68049081e122c19d512998d200c40418c68a24f09940475125845a07a245ac44b0092104445a840ea24700c47084e23888a388a890c7030a9213ba409c3230d8908564098214a23f140427e86bb0dde1a7288ec0bb21b50ece37c83b30eb5446e26b817f22330ec409d511790f21c3288ac45708f9444e02985af08194346718841ea15f41048588f7d8fc221da7bbc0a5116938767be80609c2302c403f4ce3823e03aa634d0af006631a46838dad0896338c70880270086008c6b08c6718d638746d880730fa6200c718840f1eee36d445390d101463e9c24591119b66443e23590409eef338c70e8db11c22009c0118d6100e63ddc3e9505589923e062358f809c3b42bc6348d071b5a112c2008ce31c22009c0118d6100e61f443e98e51100638746a380c109ae04dc717813f1b6e15ec8334e1d98d2341c0218dad0896338c70e8d95081e121470880270046358403987d50f9a218429987d7049210040358db510be36e48808db71c5e130426890551b6610642a081430a2944062bd8e14a15f338c7088027215e338c6348d071b5a112c2008e11004e07140218e1d1b2a092403987d50a66440426b8e2f1b6e15ec70a8db910be0ffc5585105886e187287ac1751e4d38062b78e00a1d70c6c08f8fa4a1c304142494e158bae385270ecc691a0e010c70e50d198d2341c0218c6718d605a40b690e11f9a042c0324fcd84423f32848c0ab04d6418a708cd7f1b5a384484890ea9c23338c6928025215e31a46838dad089643ac20084d721a235fc01a8c691a0e010c8828065021636b46718ecd0fa21f9c3ea85331c22365401282511b6a217c6dc86530bae181c2b790f511a544168828d7ea1d7338c875910d8fa644260148072a1d743ac6d880231ac23dde2a38d47099238c47bb50eb99c6008c6b08d47005201cc3e988032212042c8758db3028615040c550eb98d2341c6d6844b080243ac6db910b89a238ba884cc691a0e010c6bf803500ca44161168db4a1d7338c6358c6718d2341c6bf8dad089644048758d951a8e00a403987d51db61f340218411006a01ac1288db510be08b445385a71b72019432985d7022e0c6c8828db3099a441e220882ca20b008c6b08c691a0e010c0ba80a304b60edc1518f2522070f2c6dd50ef8172234a875c043015643ac877510199c6008c6b08d471a4a43fe05d90f3804a43cc766426f813a09bc04f50fd9c6213a287dc33105e543e63f68876a1ef101c4c350f5803602e40f482d7019d43ce3e887e7217943c623a85e4a1df010c0558fd29f4f09dc7d350ed893a062a0b9c17302ea0c6a875c09d013e047c08b826f876a09ba708c035008602ac70850418a7a4102599c28f166542be6718db10046358403987d31c62200c3e887e70a8e3494236810f09d2062c26084c9027e42bc6a34e1d81563872874c00501a1439e060813aa1cb030c871c48708c543860118d61027e05bc0c5853d1b65437e0ed8020a1bb050c22085148cff20ec33f50db828643662668128a1af164c20a50d586aa04f27b4c16d1ed143467178db698d3338c0148ce3004635846348db1010a319c63580730fa638c42a38dad009211ac57584e91b66130426484471b6a351c207841121a2122c2d390d5063605c472c50cf80c2433c0324f51899205040948f510315435601990d3823e0184032822f016d43466718c691b62008c6b080730fa6) (ReplayFast.packedGroup 6 0x46f62648128a37714f42618ce0a37306ec1a782428c1f10dc219860f0a0546de1288074a32f0f2c8cb4f798dfe3de28dac8570a6618128d9c57b00ea1f4453ace5114e946c6082848ea35f162430d51ad89d646ae81e8876a353095c7548d06a34f459403a51a58e52186a6dbc4d10a9a36da8d1d16500ed42ee02890baa34303e4296519f80360044077519d9002466e7dc9108a33306ec0f551978a96064a8cac81505bd464e156823e9fdf10047f75191809e112c207518f866e0fe28c6c0fd0921462e2038a98a31307240e5837c9ecb3d9409d49e993e2279c24d89e8a30f0034865518593e212b44f55183803607a2830c46f01ad3f0e12980749ec3279c20389ec9ac313dc35d873499bf0adc05b855d169f10e404140e38922358424740dd81c603740104b4d837210bc01a804700412a9e5538aa506be2aa253fc0bb004a29fc09641038206337a5a5c7231f852d0e5a18b5916960d7c5a74b4396862d341b38b4496870d8c1b68b4281cf039c395872309aa135c219842b20c2005c44786d11ec141868c2823e9ec31b3c8ba84150cca31f26cbc3eb072113ce07284f281cf13fc7b0843301ce0fac3dd8edf0d9a365c447823e9b2f1b0c1c840e79ec2135c26a8d9701ce460c1ef84ff20c23cd413c811b226a382207dc0fb01ee00828c2c27d1f3a090a8c1cedf1e6946067dd8020a0c30b4c21990609ec3039c08d8f60a2ff09e413e831a9fd31cac27f4f619ec2134c7f4872b08fe13fa7f4cf6101ce0cfc37086650d96223c26b843308563fa42db86431f66090a7f4c88f08663fa4771906185a2090a7f4c59f212d3d8639186b509fd3d7e2178fe89cd7381c3ec84431ebd365e7d9913b0f7501e60a780789b0316047714d7da13e2eec3ed800320c133660808020911f0b4c0e18ee281cf223c0734bc18b52105253fc7f90fa601d2447c27f09a6135c219842b047e090400b82d30386027c6fc819b205a1cac1c884ff0d863b8c73886cb0f7513ce36182f48207040c6cb82531af9040e12682491b01039e07384f309ae13442198103205a090c12082d3038609f40c08319020a29fa081c4d709a210bc1f5872b07220e3427f82cf0d860ec40c08319020603fc4478ee281cf134426b84f31d8610cc0088243205a0fac395839109fe039c361803505e92a0666c857b19ed29fe771872309fe1ad452e4a7d8e461afc27f4a7b8dce39ac38788c990f2232252eca5d14f629f425b8a7e94f712f425c8bc094bb127c25284a715010f4e14781f107a513ce27984ff14f61ad47b0866509ae13446eb8d4f14ba053c687517d86ce2c1252eca91151a12ec52e4a85829e2a127b0c4f309fe29ec35a81ad09ae13541f5913b0f6e3d843208f349ec313cc27f8a7b0d7e1ad423b85c9086610ac323825b1ec145e6330913290271a9440947c98f92230a8bac43308562a1e36786cd0c8529ee27981ad09ae13541f5913b07e2134c2688433085e10ac53d8a870cca1e7c326827922ea00cc8be81bb22fe008446980e9008a0b3c8bc517f802a0b5405f8eeb091e105463e517da28a423a8bccc7d1dd52ee62198425010600441214a87835a29ec54384f309ae13541f5913b07be0fc4219842b0f6e191c3668bb922f2090a8bdc03b01d145d627f84d308fd2ee654387b70d9a135c26a83eb2276134c2688433177212541868ee30386090a5dcc4d309a210ac247810708212a1e219842b0f361ec43214a7b835a0fc427984d709aa0fac89d86cf177229ec5438ee30dc2168c6384a878d9e2ee453d859f0dc12a165498a8506ce2a1a7b0c4d709a2353c6878d2d1bae2efe05d8bbba13e381444a4bb99e2a3d841698ee294f7190431e87b689e706b4219842b09e61c8c3d387970f56190c8ba86d594f61b545dc84a3093a2efa5dccbbb095e2f0236ac4b50daa12a45dc5179885e006c00b801102121bc28bbcfbb00c945d636784d309a2123c1868ee30b5212328b9c46d22cd406e80d87cca2e309443298608a2df44b43e9516d805211c405d916722d712e406851699e4604a28b3cecd22cb38cc27445058092103a27fc4ff084a14128b1c10301f201828b0c80303153cae795841e9c2300c4708515f8e86145a8aec4dd02ba14b28adcfbb00c545662649016a2af179c121515588da2baa8a9c87309d945464208876a29f1fec43b514d823600cc1ed83e707da423c7dd80bf20bd452e08f82e301d1417e05a905ea293109c2129147869e04ec8a2c01b0485176601885d91e95450e0609141869e04ea708c43b1c21188e0f181e70b8239f230dc61b084e188a2d7c2030b5d395628e8e550d2637ba378c0211dce07f418d46ef8dde1bc421a513f832a02540bf513d87461d1242fc04910bd39063df87bd0d62390289dc3a71f3944e6027844b013d39ae37387448f271e4c1db863f1cd544de35e86f31f3a0c041d78e6905e144d6340868f08fd44ce2f0861ea2631bb43ae4f3d89863cf2897c4d1089a10d2894c02704ae01d288cc4630bc9209641688890c11205640a88249023446472c457f841e20442bf486b88661872408c86b1021444621984fca16f1534817c44d205d42d620f8e3109cd403e36585ca9e072bac26190d09e031c9c2a9850108661862701c3f3058536e60a0808a901b20344494db78e4e13ea6dace0300e920c626488309b67)) (q (ReplayFast.packedGroup 6 0x49cc452837a98b72f64011837721aa00a403682cd05962f846138c5b049a01d43ea87cd107e1f0c937803d186e31dc45bc401010a0b1445b8078a033234c0dd8035203203041839084a073179c7c881bb058a30745ee83592392100c064802097b32f646484cb1a1aa32c280cc0350bce234c0dd8f910192079c1ac91c898f308cc33680350b12079c30d8727002e019475c85d297b3318c21b866d00460ddc04282c50bce187481c861f0ade16042c3871b18f230646218bd90d3a01e406480490066100426b802120be419263cc02904a64a3c03a4c63a1aa32023fcc0f902fd0dde88487cd1cd60ddc64490d51ee232021bbc2cd059244243e68e07025a1304093813f1cd61f5441f90ad21aa0b1c6318c7718f210dc2a787f9181a046c0d6850107761bfc1bb47f9859a0b2488487cd1c0e04b42608127027e1f5441f82c70ff2429c232810b09f61bfc1bd8377049a0eec80c8c50a21b153c164910b0a623ecc48350ad859a0b246178f798282442475281269ee3111c200910a9deb11bc3fc4bdf89ae14024f0c1990e7d01e603c8c0c8ff300a416682c71ee2442203cc07918a6435464084010ff23bd464447f993c2307c84487f92219278686a8c81086e2f7c12d89e10fb63ee47664bdf8bce00a416582c7238e39a40118c4500e6094c3ea880b03a632442b790ac93c3110c5ef82c5011e04fc0a48c2f016a1cfc4f0800f04d23b2203cd0d5190210dc2008029059a0b241638079087e10ac2238449191232848cd82650fb6023c84f813f183e3bfc0118073049a1f543e8883f0fce0dec7bc80d680f343546408029221638bc64484d700f2466c60f87db213d01e612d8e2f1cd2130426b8c45183e092403c529b87960a8a94cc3a905094a5e3998ff0a52b179c3998620a527194c31a529195360924947c7d5101649ca946c5e70c3d4a2e3eb9108a513130c28a516fa2de44223eec06d059a0b2c3ee50d5a1aa4a22940c34f228a04d286ac085058a49f45ef8c1f018231bc20080491922229c45b8c2f22121f4c718924f1f02322426084470822103c2d3848b063605c486a48b78066396c08d91e300ca056c0ab8033018200840fa88b7250205fa944d27518191f7600587dd1c454a1e232927ea50b03f424491e0a4df093493752838d82163a940c03301823f8c08d80b500ca03a4197909d046d49f68848ea524f949fe019811b201149f616682c9208520a64148642a46f00d491b527b82b60f6c0d75279806a018293bc5650b7237c282fc0c1027639641d880330236475c82f527580520b341638ecd08e23dc28e9c03b23a53ff60148ffd1d9949ce16582c7004e074a7b8cf710fa149be16482c724dd49c63d28eb8a4df0f141b950a7859a0b1c01290a6a203092c8804ff189ae140a764cec900c23fc40314ec9808e01147048ec8a4db0d24134823ca4d7179c934c3490481499e29e84c322cd499600288010fca0342931c11b1fa549863e8925f9ca249762378d06a4b700d411681bb24b316240f3521584ca38f22ecc33f0dbd01f6021803100fa176421092151e39495e00f823ea4ab111c21a5253806202c403d4f4ba42a3d2a928c13708560272927c46b15d548f606d8020a20b040420a50078bce44127b3d0071ecd441e26184ea9eaf100c7ab4e5b89ba396a816c4c9234504ce099902ca183130c88348bb82924302325c39f0dd60d1445d87448c8b192c216864482fb48f40be8812a49b030409a50078802014c803524b81fa048a6b1c75f10560eb41c64d399a72053c6b152498d86039487d52478c061c32922c32b0d8906060828180a4871a84362420f83e2083a920c6ab05b948fe2e386e2a47b1a9416d523b865a48e635e82f08f4f1e9c19c8e1ea46f08940f35235876e1d7a919c3af0c9123160b0816720bd211642288c50e8948c601491a8901320240e9522f8a9e06b2916c5030ade1194204522b8e561402914c6eb0d8d489e19786c103ba0bd2910c6b72441022e0458128a44b00fc0208806a4470ccc179522186661b8290fc3330d6e0bc290ec07506f63d067a087d28117105c045521b8e66187a853d0a7019d216e728885aa4331004201918c91bf237c01052178f22387a6d7c1591b5e01f400a8421013948561da806100c6458c70e811f03ee0c6a909c2a51c7201da908c6b50b31483e1018284a41b1d4c0b38530a4171f8443f4db1811e36c41515209878e1c1c3c65207806a0b8411481e2a40b0a8419282a2a407091c7ca5201804e2a6a8a0c4d7228147fe398869c9dff135c77f51fd86363e9c1a4823ca3f7136429551f9809e00828fbc2e10456078a8facdb10541339e34e8ce7080a44ba8f9c439225547c6218864ca08b0d0c82251d9878e47628f7c33105dd47b6087818a9b2b00d46ca51eb86aa08f28f4c10b0325479e2138242a3cb10c40104145807e051404551e38182396426f873f23c3426423c80eaa3bf005c2c98410a3bb00d477951db847a006c09d51d98e0e0de28ebc0c502ae04da8eac32f05dd474e17381e2a3a3086c0dc81e2a39f02fc08b80eea39b38cc03b4ded844a37b28e5c5e7237147262c685850d3921ae212886a9cdf07cc73751c7869e09027b2c4e106a63d928e1d1c3238b0ebc12151c39d5a0a128e0c5e1086e44bc7d68434a37f079c0f281bd05d21a72040c43b0101) (q (ReplayFast.packedGroup 6 0xb641be41ed843a07b2406c02f0af6440440681d0a51f0d3c11e528585ca078a940c5330c153d360a184cd0a292ee61a7914917723d340414f8b818245ea7a5c4d702713c9e7a5844b009e10442d3840f194233bc793848b21ea08d44538cc324ba11bc0168cd5081200d40dd856f1f16019287ac31b1f4e43d2793cecf0896328467885d719b6194c02784110b4e166c9378ceb19aa1104880888910c618d412d8f2720de331c7b488a724ba330a837c06f20dd3e8e26e8fa2a4fb399c2138f5aa4eb162c34e52738af6092c303526f809e112c921c40f06ee234a7a5cf4b089637027a5cca119d93c761d583f482630ec4098817a9943010c05280311e963c7245ac04f0822103c45a8ca1006a335291dc53d237621bc40e52298c6a218c444521d89ae439a90dc549241b0f240c751d188de34c28e7c043006a3b9a86fc1e121bd41d60079074a3870b3c16981eaa29700a4275913f9c6601d2275c4c909d544de1f38390a21b1094219861e84df02b40278e4702be09ba86ac6cf0da2013c20a50bd82b204e2307c4370c36183c31050ad88ae11e2118c3ed04620b0a60ac46b08de30527d2c11b1f49429e2f3861ca13b1b3c20a50978802010c77388b4a0ff10dc83f42c588420b12837c4cd105941a626484c31a9904ae2668143025541962f3826b0481417e16782d1071d40e616a82d1027540d607f80f922f50b1e2f3861880f301e41638bfc9e83135c8a14ef580ea3d041b94e218452017a62fc7d31c62493a60dc6bf08fd1f76060803b05ce03c2166c4e120dd0b1e163856f1c42314c3ee8c450b123242163ce210052417c81c8437212e0b34011824d00ea1f5441f9065049a0b2416386ff06f5302e1219035047d0b3616682c90052302c60d80730f9a381c093812d027e13042668c5f089e4432605c12509ae3bd46055039a0be388484b8c530046320481c927d24ea1bfc60f8c0d207e41a284bd05f1c42314c0118c2f22123d04937505fa0f2417c640927d183e42460ac90878bce4a0282fd05f20f310dc94a50658bce188282fcc81185e49f493a9109183e30343e98e311ef6322429e84c309d61bfc8a1903f884a40ee2198620a0730b2416380292071302e60d9069181540e6126921ca03300ec1739198a02310dc3998502a01f004c00f81e29fff113c0514fd585c207927d1c0c102793de6210842d0c413dde36082f09e0f1a0c348859480973b2c0254f018ab6140277cc6d1020a0c6a778c6cf201d3b262f3824317ae421a448c4370e662242763c4411fa93a5608b8fa49c4301e45fe90911921381607c81229b5f15bc6d6c6ff0c35358e17381e4997f04049424cb5816a3b221e9c32507a532c63468dac994300c47bb4c7f805a388263dc03b213931de0378fa298cb3a3c6b14c63886e3c02630c02d217917e620e85f898b7194c77c4c5180d63bc20bec32302f9313e2a8920c989b1de49214c4384b201da620c0332295039e2a980e685970ed489f405180a240fa0dbc2cb036d30de0168ffe985b00cc8e74c29806a4742613c0a71b5d3076059807a98330e7c9144bc188922f0260bc5531fd12f8e1c1913697c305748084bdd889e3c1a5edc4391eb52f661c2923a97af179c7c84a9b8bde425a279c33109e51f0e07e8e8c8bd317a463243778da23b1a1bac6b31d290b16216861e80f30dd42f38085058a0ddc03c87c3086e1ccc30f86210ade31843ee8a9b00922f5c5ec8e691f22234c2c6858506a20d24142831723923b8c22d850297b301e43e183750bce1ccc21b86210ade0ddc63087dd189d2f5e21b85e7058a11247f784d309aa313c73491c90c7a1b4420a4a9b80f231ea3e1ccb100f30ddc1ba85e7059a0b2492d8c63086e1ccc30f86210cbe15bc2da8ca100f21f0c0248411088e314c13287dd189a053c266909f1c0a04ba3eec02925211f0e01482cb058e3144621824910122a6a03cc02906ee0dd42f38c63086e1ccc30f86210cbe32842da85c30b0e16043e187dd007a2f5c03c8411082600cc215844700ca397c2814bd7858a2f7460e8ee3228d1f0e1ba82c517b6314460d8ee3228601e21bbc3750bce0ddc5eb84370e66187c337866319422f6460f87c3197e30ec05a83e711220e4465a8d631cfa1d0c52dca5914761df452d4bd9869e471c157838c97af32c41bbc3750bce19b41bb88b7886e486a1bbc3750cda08cc45290d5186e31dc3e18376914b02d41f382c28f870b341648f7886ef012420090d517c208cc1ba85e7184e01e41a791c70066229c060924d04d2019407c86f086eb316c5ec8377010a0b141ba87c3183e39a42f38f91075e10dc26b901901e640ea3e1c375037639a401a85e718b62f640118377005201b404282cd058a0b2c60e8bdd18a2135c12680750faa1f3441f87c324de00f4616903903d6079c8eb832f043645fc8e1437586ea179c62d843717b2008c014806d059a0b2c4528c4100ea1f343e1803d18f60ddc6148be3116e30ea1bad25b0bce316c21b8bd900460ddc014806d010a0b3416582c7114a310403a87d50f9a202c41f87c3007a0dd403c8033114e2f5c08d8065211e082406081cf18312f5e20082c517ae305c060907886eb310416482c718a2310c939856f0c3a188433586ff18fe0f1c1ba4c41849a094c62048a585920b1c88487d5101620fc9378c4104a6) (ReplayFast.packedGroup 6 0x38542378fe525c234b442f91d09bf300a48db87cd015205942bd8ca11b12360c9558e4702b24c52650c0a902ca010c01a92f125e64ce408c8c9719263b2c6e0416d80fa00a40218f2102da3d9c6508c9b193e363490087cd0fa221847288409267a11942378dc31bbe3794697844b0822103c45385a721da402c95f8fa6994300a412891b70faa1f442998e511c2a10242378ca11a624b847678d2c994300a48db87d310061f447288043194200a413f8df9027e419a955cd8b10be360a650c029236e1f44728840908ca09443ea85331c2a1f4c4018043265237146508ca5114e419c95f813f25553d9e6b89341265905b60b6933d00fa3c847b3816d1b1a48043e98e3110061f443f38029263634bc237810f18c23f6c06c80b91aa20b64011834f263a3bfc09e92bd1ba14c7609f816f031615046ec531b82da01f47908d8d1ece48046f287d31c621f344308ddf193e326c0218407114e370c2258411081e169c24290ed20163e9c2458dd90a8211048208f4d1ba24ab46a850ed890a327c64d81051ed243d46a88dd90a82413e2208f4c9faf125c876416d80fa3c847b380290af64c7c8db87d50fa21f4c2998edb0fce200c718816d1a3e043c6308fdb0172360c69f8ecf1b1e194c7eb8023069e413c77f813d1b0e4af62608f80a09f04fc0b7818b0a824c6a0b6c07d1e4200cc01491b70faa3b6c29987cd263e15ec1288043114e360c2258ecf0822103c6c785a70ca605b408b810500ca402c104904e82db112c6258c4700863e9c87a8d7f20164c6c0b693149ecf35c42bd8d5a9e4301f401480351e424d14128931d265a46dc3ea87d10fa614cc72888031c2a10246518ca51b8a119423584b3095647446e98f671aa6419c0c98143078a0f2c6ed8023257a37a2996c25100524cb299fc22d006a234c06d8064a63b4c746b7822d0ade477298ec56f00fa4d141288f21006a010c01491b70faa3b6c41f933f0376406401183c5268e079416b931d06e6096c1a1824500ca10c491e5347841208b499382a4a67f01f49a2856f006a4d0c696846f267e37029a2c07d005235c49a28073193e326c01a804300521f443e98e5110061024232846f08d612cc2558dc31bbe34bc6e8844b1ece08b46a88065022e419c0c98d7f027e050c1e5900b1bb2379c1db8f24a68b00d42b78ddf268708b477953419ade217c6b2533f805246dc3e887e7021e43bc068533d9b863b3c6ef51078a7a441a99dc42723714ce602180a91169013602180a925e2013299bc46525ce182a99ad2ad1a854c7612883c5263a3e5285ec4d721794cce3818ee4a66334b46eb901f1a9d4cbe6ec8d2f1b1a3544124901ea65b35cc70a88930fae46da995cf6920154ca6623910119454c566c793151a7d4c9e3298de0a64b10140de8020a647150c1e58190a6430b3c077531f8af6362a98ec5fd06f94a6e32b929aa637376c8808d888997177c265882c9c7738ec8db46418c8214aa98cc5f1047d4c5e196831a9c1b16f433a48b5806a383203ec07d116a029c0504c7f899231fa613cf4f01ad22d603e8cef184e33c445a8cc702b233942258f18916b175c5f68ce5008605940548fe5089622d46758cc324ba4c4c4274c2799ca3b3c676400d801a309a98ac5d7262711048375311818611e2987c54f09a22262986d1b9069e4c2e2198138a61318fc32085caa4a34c1c8a79158801b003400780a702b24942983c4c920654c162488534a60738247e6805ea6031b44366852ea5ff093c385860ca5fb112c2088e470b4e058c0af92fb9f9a38240334f8f8aa21d3c7758f8ea5f3056439f52f7a4920bcc35e84fe9d97100422591391c8e058c76586f104064bd61bb8414a5e7010c0549278a5e300d40908e20a5df0ea41fb52ed8d1e032a7a9c03501523d4a975cbb91a854ba61e38d74a53f1c2c94f52e78dfe13fa741c53d1d0646ea972cbb91aa14b8e35f8478a5c311bc69352df85ce474c96ec01b22f54b6e3da83faa5b3043c0c94825849e1c2c41252d7875a1d7a96ad2b300454b4e8a8837c99cf1c5c3918ce6a5a316ac20a52cf9f4e08fa7ebc3c51f2a3f5c0c4478d87961d0c3c652cd8bae1822965c0391de54b263aa86fc9dcf006c05c8ee6a56b047c95a52c78a661832962c0c500414b0e16782d303d14b0601880a5087201fa95fc033022e02fc07552bd8e56153427f52bb823e0b8c07652b98452086c18d4b35852a0a2c59a52b781f20c6a95ac2e522f53e561278f94a56706ec8e952b1804202fc7d34131822e02fc08440ff81fe04c2957c14310394ab67b48f1a9aff229c6bf8410a5573e9c8055285806a08a49424fd7827e3f5a954c2e701d949be0ba82838506402a7b3cf1b018203c40b4816d1ecd435622590d480fb01f47d5c6cf0da2010c2098c749e4f093c7d54f1786ee0082650cd8b2202378203ecf17194231c403e4f1799423392773cf17025d3286021840108963c9c65080311dcd3c9e22580430822103c79388570a6633bc66d8bed19da3b3c2d38cf12202335401a822d24de06ec032848b21ea4a9e19881e2a54b13242744f279e4e2fb4021803125473b9c950c40118e14a7e0c9886f09dd20962eb8653104921064208892a53b1f9c0f582d701ad4a4607c80c50e7d3c9e7939290a52b0f2c2a1818ea51f06ec947529199ca01f6052807c843b))))) (q (q (q (ReplayFast.packedGroup 6 0x9c7e153c985b22e5a63bcc7710d94f1e01582d9019d4cbe07e84929083210499753c58ab62f1a9e1c2d903a5202616c880900e94f063468594a77f09ac83853bd806a4dca9ddc7f510f6145a662c46b19894ee68f78066a76f187c30d85e30b2943ae37f914a9d97057c7654e959d2a43aa9bacf772472186a8ffce750711404e8e3908e9d4f19bc9ba451f8a3e123a055c0ab20263a9c6e0471f8e3e47fa809c26b20254d4636586cf0d021a349a850138156010c70d9012a76b15246e646958d161a52556caaf1506142c55653b3866e048a9d8c475018603aa155c5e71cce06ec1554f7f87923dfa9d7ce570d2e11fa9d6cd25027547ae237846b1a6908661118219063546f613491ea9e47050479191bca75738c47b55399a2924e6430e53a9862a0c0c09153a7819204ea9d2c6f104020c6a8edc34f23b54a5694a8068907b0d3c09e473189ae0d3c1c6813b0e3e1cc400d80c9107a090a9ccc5e727314e8e7e88c0a914b08cc33688a4a27f00a489f93a18e0e3cf29cfc14319f54d162198502a29b046c9a2914c855710dc0f382ab214d4e762a2939b8e0e13ba9ccc34f0c3e1cbc7644db3838603e46d9539784d249aa9cac4dd22854e4e08b8280a72316246b14dfb9bf60b0a9c7c86b09be3a629c6c7150d394e2e39984370c414e2637f838ca70f0d0c1c653858d1e11e29c1c66d2703179c45b48858cda22128afc445099a053c8af460f8e66183a9bfc56f269543360198063219a019a9bed0770dbe1acc0f4537b875a19229bcc3b102fd4db638b87bc84e309c49b6532185aa4c829bbc6cf0d9617429bac3e905854dce16782d303c54dc6227816f013902261f48088857309a41ea82b89c6b17b471a536f827e096c047536d84e60c6a9b5ce1f0dbe1ad42815317859e4c5a9b4c26d1e293cbe3a7826d1e5d4d9e338934ea6cb450c21991c6a6c709ac805536187d241da9afc7a520ed4d3e1f482baa65f1c141e4837ca62b391c6e352c785a20b4c122507b82be41ea840c6ff071119a638286689f9f0f9c15c4f3f861e16ca74fced11d3e30da754c5d7210139ce98a860c8ccf1c0c33441b383663cb43338d8b016a37040248fe3269e00a475446678366199c05a885f00d2386c1198fcf023204846388c7506363eec7398f3e8ce7217c68441b38ce606cc7fb93591b8906ce33981b31fef3fdc6e041b38ce606cc997865100524d3c2eb8673258e15bc303888d1ca210249ac901525c14cbe9ac8dc6a58f4d2c3394f85800a035a6dac8550fd203626cad2c70fa919ce9a781b30be6365433983ff263e2dcc6f086511bc536569a780291f0a02d46da90151b2a34c26dac57b269e06cc01485d7265e36d430353518b2e173a997c64f0ca208c41199015114a34cc01182ef154b0b645524f85a69e06cc0148d8f1b2202d411985d70ca23e1401183e7265d4d3e12c8257269e4d447968d8aa6a3008c1f3866704da0b029a7c259269e008a87dc6c121f54d3e1f38257036617cc9a8934e883f107c9aece3109d94d469a881bb24da089c9ac803503c60b3c63a8cb4a6b70ddc2075359844e02d49abc0351fe54d560248412a6a7096c947535184ae0f9c05a8233265f4cbc15c534f8ce637b46c5534d8706090a54dc5a115354d2e11291dca69342ec2458414a68f099c15c5263816a498a9a2cdfb1fa54cf62eb86510c094cd600d801101e14cbe6258c47257b099c1348ff59c1201a2770c0c11dc13e1e32885d71f0b1c147724a158ade3bca334c651259906ce7c381b304ae02d46e080491fea362a0d9cf87036619a432780b5142a046c6e080491fea4c7c6c58de11a5a175c7c2925c942b02d42f98067044a0ffc98f8a1483670fcc6f681b3023600a46c58ea99b2a34b20d9cdc107e637b405a802900923f8c0d985531b163aa495e41b3816a0fcc0d9532d9f0e343a994c0b5006a089403180491a114c7636586cd0f7d4c6e0ae834f1ec54c560148db49ce73f3c73952f384da0afa96ac25b17753e1e1f986711f0d4af6683846b255b4974694529584ce38228e8c6ff21eb1d043de50ef859a04f2876c11b03653f9670482809f3f3d9c35c85d29f17162c35e81e49ecf174c2e885650b2d3d4e2c1869c9d9f013c2074df982864a52650c7031f3d2f761738f8a82db0f643a987be80fb05b403e8da081ab003c06a407d82da01f40148ca11af2095c5ee8d211b2b3aa492e4bdd80fa05b46508d7904ae010c62c8c5500523f946cc8d9f1aba112c767840f0822229c6d185a700ea175c3e687d11ca2341c2358bdd1b360c6c77c92ad022e02fc0288df8994305b403e8d95194137e66ce93131a8532866908029194236646ae80730fa21f9c8778c609b2b05b462c8c551ea600d4021807d1b2a36646cf844b045a019408b8d7f1bf23c8612c92d49bf305b46cf8d991d9e368c2eb844b0822169c6ae8c5918aa01f401480750f9a1f4c7188bdd1bf236748209313266a366a6fcc44b18b2315487a4bdd805201d43e988030fa239443ea85330f9a367c6cc8ecf1b46175c22584110b4e316462a840708d6181c6cd8651255a36946a1931320ce367409f8bdd1e4905b603e8df902da328405481651fda370c723813f02b24cba765c0a900864bc401a8165080243548e78eca9bf305b403e8251008600a48db87d50fa214cc7288df90812) (ReplayFast.packedGroup 6 0x30125fdcbfb117630fc5fa8c2a97f7301c5fd8bf584b21c2c55b446780462fd46578cb904b21c2c2334afd8d9a1b445458c8e952b39642178433247a08047334a8b95162a5457c8511160d2a56286850b15f92a2e5468a8b0a122a525a6c11b074e0cc417986830d0244ec36081bb059e2d3400e9402969b065c19882f3074e1a0498b868322762d3409b545f86620bcc3609236a857437c7bb523d81c248f20fcc1f928bd4f960fb809528554f2e08d93caa4cb050473593e4a3db21dc402818a9f5f0124207848b287a35fa275c4c91f5e13aa861c149218649948f654678292449aa32c26d1e69518e3798be30e6d51864f884b113cd517e0fa80208deb1bd43ac545d9ca2341aa2dc66b271951660fb8284a8af1b0c0f54e2d88a238b2888c42722211a963528813222f445c45654558bce09029c6d38d0bca1c842c3861aa71b187430f85870b024e32a29c6830d22165a69cc6970d0a11e267ecd3919f951462df8e9aa89f18a4a25440b86ee0084205810709255136317944b8e8a1974466c89f11993c660ac8f18a4cf39ac3e69108a29f050c7429108907b04fc41e4e97a04e453c9834e6d88e2499a389c01b02791c463488693092a0c542d9467d8e2219f43894bd3859e0cbc18d4b87873a39b25b3c37106d22e1a5b1c0df1ce92c963528e9710252c7658e8b63163e14445b84b1d96ce2c742848b2496cf142c2868b6697130d841b7836b17112eb65d98bad17a62ec279dc0a51e755126024806497671d045d951f58ee247d2849c437212509be86a826e98b7111462d41bd8b0a06f2a09c3392825204606088108dd70e7c3755125806a4492990c0332641439626c90e4a61f19bc8d252c382ce4c3a098c04502613e960548fa4989b0cac62642cb81f20b2a0eac02f03a93b4e85d8ed2a37f4b0c8df4cdf834e337a88fc433223d511e37a8434a88b18ec29554438a8e468aa20c0c110223c12a1fc44300da20b26bfc0491afd50f60b883551f453ffe13f816f1ffd4f9e02488b48bc700c476a45a98b024f9a0dec1bd0b52178a53ac02f220215ec53a888ca2e3175c8b853d788d644242a393d6a367095c01391b2a24f11148934e13801e384aa1dc47122ca3b42a1cc11b035150de72b86bf0d2e11e2a1ac63f076e1d6aa19c00f002a018aa18c0170022018aa17c4c3088601b420c4d93849209446c9542d8492362a662c46f198950a65e98bad17ab2f4c5ea4bb397662eb45e9942897671db43ba8767176550ae1da828497ab1e045ea4bd38f0e1dc45e954298eda1d945d74bd38efa2f4a8fac7650ede2e9a34dc30d0d36123a5bbcb5516ee1dac5bc4feb80523fac03a485980522164204408da3ea02329e5c03323c547b62a091ec98c3447405d87f70fce3182857d3cb1d9940f682090af10ee000481e435389c20d4a849c7272125509e7bb8618a84b113432686470e9e19ea92ac4dd08024952a11cf070c31508601b8ed4a83f1f64711537180864dc293bc049082249dc031541d805201ac264882d0f9a01caa0dc5e70bde1642793c5d70ca63c9aa0cc15d0e7d3cbe2268f2ea003154480051798e5245e2945d28b10ed505e2b7861aa82b15049574db7886e36da7ffc0431ffd15ae0ff856b0b61119e03b87d50fa614cc71884670c154ac60dd92b0a22b1ad488a54138f62170436e541183fe0082a07c3390d661ecc36f524b834a0cdc925540d85b620541095385858a1922782c47b01824ad456b8ac71c9a00d47dd8f0501ca045c18d92b9037207a401086bf1ead3c1623d80c115ae2b1c72690991eae3c1256bc68127092b1e34d868908f12a9e5538ad7158e0d845644ad786d60d9456b540ba81650345d28775179550363b9878b1769502e3c387850eda2ea2a04c03b05ce07aaa03ced71486292424d8a3ca05f1d9451c45e38bc615b2751c4d1205e3a8c426409d813e0ed404e50cb806a432c03246eb8dd60d12a02c2950799500e01a81e7065e4ae47dd92c484df112c1374a0f849a01d2080c45f0202032a505c6b50dbd28265078a0b05262822a00c3ad074e1bf29ffc04f08961042714c033059e0b5471453fd889a3d729fdc2270b1207928fcc2d305aa10048fc53f98bc210dc897532182364c82892c2d3059e162489253f7815601f29fac2d117ad4b1e2f392c6a7e7016c02b80209f8316247e053f1845a163a9f7c4271f2128b6185830905a60b4411e82430bda0a12514ca29145a0d9c51c53ed883a13b29e1c02b27854da601888bca0730b4c16893689a4b0c2418682d105aa04d46929038a2af0b4c1689156a77b08949de505f8e66417a9f5c43701e544b63e984c9225922f616982d5080222f273cc40105a60b5401988bc91030c741af8e7911014fa626b9038a7cf161c83f4f1786060c3c1fc4ecf809e112c2008ecf23be3c5a1f7c6710916121c2d085a707dd4f963ff818a86a703041a9813aa7c712fc3be8192a6db1f043de86d90ea60c6a1f7c3ef0a9a2d2c34e874b26d94f8612c8668a7bf1b0434e53dd9baa14f46ee5261a4c23b329edc54b03154f667e193d79c6613ba6c0c5871b014f4e01d822705ce4f4a9eac42b0a054f4e078801b23a54e461139390a5ef0cc497b53bb8286447426693baa7a3113c88553cf8e1613ba8edc4d723b53a1e2f2938a87870f0c74353cd9da24f2e71991549f87)) (q (ReplayFast.packedGroup 6 0x23243634a9f82060e140fa8bf3152a0b3c1988f79207e1a1c0bd88cd0c360adc54b83a9262e0ff4368866b153b2a2c65b417b87563be4295817a952f02dc02a80a2952b0b3c081838503ea2fcc343861b0f6a15724fec33101ca048a4f8c14f24a11a1e0d281a1032e0f5c70483eb119a119e36586d113fa27c465d41f582060e140fa861b06fe0abca2a41f5866207d40d0812303ea0cc408181a1070a186c18783fd062e0b3c7dd866b15223de410284111b8107d60fa846709e606e401a81e688cf040c1c2861b0d0e44ec198830f0d3e119a4f8c9f313d61dec4f84a93859e43340914a91884610c4310468786620c3c0fa8317059e1a1c8ad49078de20902466cf79148640ec298468782060dfc5eb86868eb73b3481080d88d0f040c1c28331061e186c33583fd032e038432f869f03ea13cc17a860f0d0e1a0c35b875b0b9e169c8c688cb8a5e501a0fac10303ee07d41bf823c8d3f06943da83fc857b2c2c57784e515fd040e34f82bd02060cc418783f503420694924846788ce27aa34fc331057a040c18783f50d6e046c1794695885247c2256c043013508ee3d683fa820708eca3681030662222c91c44678d3e279a146caf509622c52081c46728da2fcc15e823b0d2a15bc01188cb051a12b40d292db07f6186c3b188cd156e2c442ff8102919b233430181039116040a466cab9156618bc76285fd119a196a256d249152a13fc56d890709ca2a4c2568a9115692a4e30194551b4d241e2568a9116290a3611d946d08ce0af401188cb24922a54483824f049a0a341448a9325b613fc56d8a9709ca2a7c02e89f2952f515467a4a9396220da456f4907a49208ec15e946d00462a544658a93120e12b455792db15660a4454b805d13bd2a4e90f83310d6e0bcc4818aa315262a5c0eb805724792a4e1488ab313be1ec40d083fa8d2b1a540114a919116487a34ad46d04760cc49928694920f2b8458a83691569232e55d8ac506d22a8a354c6a30d522c52233c467119606940d08e4925ed232e23391f31699119e15e924908ce0fec0d281a113ce41dc8c2469f895a27c2233cafd0756119c9248a89096212ac54887b31519119e9ea80e100f62fcc98582cf15fa0c4c77593d5047651b45498763120e0cc402e805508ce50ac965924906620bc490f86870d3e2a7446585070a2214342ab8def15f12a7658b84b115ed232e60c88cb115e2c1454c84b115392c169228b09080e2bca483c0e1120d2b762588ae0920f241c9248ad9066201ec02a942b080e2b7256dcadb28be2c129eac2cf15fa0c4c7758b4ca6172bf41d5823b26164f52a38c01b04894b6e0d292daa8df27ac4ed850d13e94f56a36823b15fa0eac9268efb23dd291621093d494871084212853093fb290c5228a070a1227f2522c50b0a1a291257ec2bd24920cc41fa931703422bf2a36c2bd24920cc41d483f503420ea457e9316a8d7065ca34c3ab02f52a4e19880db15252f960cb8be4a8bf0da455753ad84ce06fc8f28244a5a3014c22492d096332c643bc876516254d161028bf2a64b222c7bb5319834a048a8c5c1b903cd44ee3d88e7ca23301246e042bd857a0acc15782b704764446a18823c9973109c9a24c05961e12c45784a9595562b641b48af4857b0af43609249152a1adc35e823b180a0ac42e98d8b195e1a540114caf995e101c5554caf8392462a602c2bd0d8249247b04bfb9d5a433254ac2bd0d824d2a15ec33105e208ec5eb833105e22fec0d082f307e641dc15e811d07b6036c0708caf0e7630141538cb9152a4c5a65cc1b90402079c992858e995f0cc41788bfb047606949248cae857b089c2e88be90579290e5268a430a2227fa657d1111f2131b69aa840f0892164a61fc6df0f4e1ecc27f4c398d961b343db4c078b12174a58ccb11162a1db458c4bfb97f6463c1d48c0584760cc444582f097f70cc4178822517f61b44367937726aa31f25fdc33105e20b3c1ee82f304764334156888a97f3187c886911897cb0eac5f24bf7884210ac5fac5030ab9118e23186fd0d392fce36683ad262d2fa61d486cf04064c5a5f3c9cb21bd2f9639e8176969b0cc40914a9385e61a1c065473da75a04d234acb0b15ba0da4558420583fe0812233c431003e091211dc3a7047647bc19882f10d024c5c34181bf2276119c1fa81971cb210bc219923d040208fa233c3a7066208ec1788681262e06fc13391ef059e3eec91e8431047d0816102923c84770cc41d38b4d07ea06ec11d869504ce4c6211dc3a7169a463c39e84670f6a0cc492481bb07ea517c54981dd0476399c1568afd8d961b444f44a9599662fdc65e8bf518d908ee218823b247a015415e473d86620e9c5a683f50376517c17682cf1eae3eec91e4467874e2d3419883f508ce1b3436581bb152644ec8c7873d0cde4efc2f385890f6e05fc30b925518f91cf692483a7169a0cc41fa846702662a5436686cb0376517c176918f0e7a1edc15780ab1cce05fc2168f08952b3f648888f091cce09ac0bf4a93a6960fd2233c46706620e9c5a683f50376099ca2f9319152a44ea233c331074e2d341fa918f0376042c98b86950d0244ec1798f1b1cb20384217842508661374733923d1eb60abc13582a7007a3bcc2b78afd0a6e1eb4886846717f62f9c5f98be917ca2fe40a4870b15252fee5fd8c391176) (q (ReplayFast.packedGroup 6 0xff41d4875b0756040c1c2805509e613fc5f981f50d2e038c4654205a76e0ffa02dc05700b6108c213802113c615a41fe82330b29015602c86c102060dfc1c28331034a27f4102805503ba489c07080db0d3e22e402e805717ea109c4f1842300420ff42b48e1b0b212306187821f07f922e634f805900aa489c06d81dd0d8210bc2cb856927e51a7e0818385034a27f41988059040a01540ee88af0d520dfc34f83fd054e5152457c2b30b860ff4187823680ab069419881230662069410288af051a27f4081837f070a038402a9110915f0cc40d2812302060694102838500b21b040fa89fd05ce157465c88b71ece0ffa44fc6790b1219da3cdc4230c3e165a3add26b0b2d01560d282b707fa0eac02a8bf70146337a354ccb9116d196ea1083fe87370ea415683fc851b0ea415783fc840b1ed40fa81a513fa30140fa81a513fa08141cd810306ba0e141bf81f5034a27f43b188c9051a1ba4300870d0d521a84579439b82060d741c2837f03ea06944fe87630f42232445f88b9118222bc41a889f0f3627b43ad86e9189a0e6c5618be90cb51d6e0818763034a27f40fa8385162a1d6c57a465b852e31343008b0d162e18a432d49ed956a313455b479b917220d4081835d06fe07d40d289fd0f4223243cd81f5034a27f402e946091932b7456c479b8dd62a821cdc39b06891d6e35192448d1f486434741f5820607d406d80e10d960dfc54090768def50842cb4691875a1d72347c40508462fe42cb4687875a1e6c1fe44e5805a30dc2388db488fb2bc458084e51621086e2f0938483ff1bdc71241f58662232409140598206016427980e50d8607d419882cf02f6048c1eb8e090d1e11f20bdc035043501ee3ec87e280b3040c1bf875b01c23d8402c8083084e01ec02e81ff0d2101ee03d81030eb60b9c0bd82bda63e377a03dc05902061d6c0708083084a10847b081a100f6036c0fa837f070a0af434f805d1d42155c5f28f0d0d0d1a7e1ec855c80b33d8403d875b02060b9c02c81f502f60e1419882cf13da0af454982bd07d20f643d9869f19ba33dc6c58a9584962ac2549c1a10ab92a061ec868693db05ec081875b05ce01645408f6100ba06840bd8ab9056e2a4c2e9407b8eb6038402c81f513da01ec67449ed80b207d44f680b119d127b6081837f03ea1d6c06d817b27ee015402e81a101c20b9c19880b70106108c213824113da4d44659490788e22aaa02cc331152a06840918a9500ba040c1738059152a07fc19882cf15760f5415b89071b1632bc5584abb952a06840bd807115734fdc05b4205956a12c45554059952a06840ff817b02060dfc19880590eb6038406d82e700ba2ae412882571b1608142e793511aae2fa4100910926ca4c5c3e98d3d07b238c42648ca11b492ae61bf8ab904022aec2e785d326a22fa498b8f3507b219da55dd42d1b552ae61bf82cf07aa0adc4838cbd0d0d1d6e54a81a116990bae012875a840b0b3c55c405983fe2a540fa817b02060cc4167805d00b20bac1288257040a2ae61ea82b7120e3bcc6c542eb80e237ac2e982b7040a3bcc1754a9f87560ea4256469f8d3e241a54ad46103ff07fc464c1a111912a4e9b0810283ff1adc081833124421b7c464812307b21ec43cd805d00aa07fc2e648c98d6e1b2c0818331059e488436f83eb07b2048c98b822121991a1e1009316840b369c12b8ef31af5080610281bf040208f2175cd9319ea092c66b4205837e479412141ff82060bac06d80e106fe0e1416786cf262e07fc23191e50dfa3d5c1024463885e00820fac10306620b3c34381a513fa07d446482eb187e118c3da83d9120f174c6fe85c888c70cc434381a513fa232408182eb187e036c231842f03ea0e1465c837f0d2208cc9f983fd0626223a464c33126321a1a348c6910b9d118e34381a502060dfc198846321ce048a231c103070a1a1c0d289fd0a06108c5228cb906fe0cc4231854d0246038406d88c91e1a241c02b8a9291930eac4648176920f040c34381a508c6153483b838513fa07d465c89070b9d2a4e12089ed87521bc2483c10306fe1a465f4824088c7040c1c28687034a27f40fa8a4519720cc4091855b0f421ed41ec87b308c61b3c2e4446382060bac06d80e106fe0e1419882cf0d2235fc997846283eb040c34381a513fa0e1465c837f228a07d2464c0ab07f907d61988103070a1a1c0d289fd03ea1b4490c924b01c20dfc65c88c913da4cbc2ad804907b2241a4f6c1a50a9a2a52464c33102061a1c0fa86d1249603841bf82cf07aa4c5c7dd93ac83eb325c081837f0d0e06940fa83ad06621e841fe82cf1d5a3eec5f988c906622a4a0fac1030d0e069419889ed03e92a564f183fc93eb00c45a749ed85d6048a464c059275907d608183850d0e06944fe8cb906fe0cc416788c903ea0bd4070869113c70ea41204691880a0b3c98b8fbb038200820fac691080a1a5c01a81f5237d232677184628d0f040c1c284ff09e60e141bf868727de1402343c4331f21086e10d918a88cf4c0423341f5806a015c84d417b82060e1416781f517e61a1c0bd89fd0c1d05ee2f1817b0662040c1c2837f03ea40fc873813907564c5c3408bd705e905ee54a82cf0662040c1c2837f03ea2fcc343903f1ef20d740bd8a9f13b651bc4f989e313da277c4fa89eb0dd20e743538769248e) (ReplayFast.packedGroup 6 0x48826f5c33505663ad2157c3850f560cb415792ee9b6b3a2c1ca4dab87520ab46d3c1a11ea9365e1dd864f053628226c9c1bb240d35ee35f93ae9ab34a1400d92b4904f08a401a806728624a9a3e3c0452589116622c84788d5b03f407c853485f70cdc1d488af063603f429a42df86421ab40e582df0d3e209c17d87c6902b0ea415383fc841f1aac0e382db102a083a6abc7b30bb134f63c0829b0799147e082851e99ef11242824395872a0f3267ac1c702f9337e1ba861a841f0a241074cd98d66504a5c3d0bb082920de3e28837170d335e35681cb28191f1e3e38112997b068470c42038d9e080c18d4cbb9d663c7265bc643040619222d8c56b0b6210140104cb3872a07c419290c8995f178432f8642994315249cd4c6381f251aa61fc47508ee3e6245dc541021e43cc00288ba969b0f149094b25969a2c92615c88910c6316a613c5a91c5930662358fea98131ca460246a98e6622dc55a86a8980b0b9c6cb4bfb86a247225fccbc3178a1df45d14bf78aa648aa5e6d0930cd62f325facc211a9210042258bb697e7068c0324be9949629243be8a3297cb18ec3dd4be387d640025e6cd8118c5119e23284669797175c416440d8da21b3c2064bb78bce38bc2d4938a96ff382c7114b7b97962f343be8ba896b71ca4335861a96af0c14180817e8c23184430b8434969b2d345ac876516ad2d363b8876b16f52c965bf8b5b0efa2df22d4c4d3085616a258acb090c3d0c8e1918b24961b3f4434e4b0b8e2a1c847ab4b098e3a1cbc7ab4b05837e09dc83840a78d7a0bca040c0a701012bfe75290288a47148c8d84afd875605fa57cc3c7048e0a8a57bc7431d8e18e420e859b0a2612149aa4af58986110485a4aef88e213a44368871105a39442ea9049186d2b861288e151112224c3ec87d71c4600048db4adf89ae3c6c408817e95bb4e8c30f4adb864a50123f9d0290fe630da56cc101081d04c608381308e37094438d8d708be34acc05f92b886a317c41a88f908e37092438d8d5b0b1235ba561c0c315852b162438414958700ec173847501e11c6e38d82491ab52a4601491ac8e3706ec38d803503d51c6e124824d0e36008c80c91cb1a762f5c2f38e67075e455c16b82e117c62a445eb8343037600d46b58d1b1586009405d8471184d2b0e8149043181202e48c04abba2c605fa55ac433215243c238dc4370bce455c310938b0e361cb46ac8c2b1eae06ec5eb93a306aa00d4a0181ea83fb07f4142440b8062102a550c44304ca1d0c31c4a9d80a616ac2084a938cd6420a540c43b1e7528c607d81229457178433188b693fb17842ab855d13db11343308f5c93bb27744f7829b13c9278e01d92b091971e4489848c986721b72460c3390f66282a45cc3b5205522be1da92b6911b1ad42ec475b8d6e488a17ac6b706660bd2083c10719b11bde35a8e608d3f1ab40e5919504251a6622b80e28d2f1bd4747861e8d1f00c4344c2331fe50f4620e853907a1119e2b78fea861713dc23c42d381763d42168c5d7088a21920fac22703c9038662a82d305a2038434c868918aa455c9de8597193607d4312807f06162fb46238467192615ec1198feb0b9a16cc73c846f181d07d60fa8ca288c7118c5f6468d8e864eea24dcbb328522eda03fd15700fe01f4516407fa2ae01fa233cc4704ae2fb203fcc9b277a01fc16982d1188e095c5f680e1a3ce448a03fc49b01c22fb4058803105a60b448f3807e81c3126c07093bd188d0386070849b22ae326c2eb864f05a60b4416780270d1a008c11e82af08cd1a3601380e10bae126c3278ee519261c143388ca881c3038465145918a7a4a22046c265088a02322b2c3c70545126e24d8bff22ae4fda24dc0e118aa328c24d830b0612021414292c70aca311c01a88bd18e1159664d910124be223224dcc0f1cf231c2233d0811dc9118e9b48c7081c3038464941f5a0723152081ca2b06be28c2070c85f18e1036e3ea8feb0a661194973860c80b3292452587651499015e5768af909362c0a02ac10300b2015402b81a107d6046c1988e7503c2489c1eb8197070a0b3c03180471f762fcc233405782060cc4231810300ae0f641f4805503ea0164360837f070a0cc416780e101b6005c02380431f762fcc34687b70b2a1994142823c81c3101421885950b2e19ac3cd40db80b20cc473a80db01c200842b486c10b2a159402c83311cea036c070802100aa040c02b81f506fe0e142c887b704022fca2c8c5c32861159602c83311cea036c07080210ad2015c360805d0b2a159433585968acb01540fa8103070a1edc9a285d080af0cc4081805708c70b9c091421b8806108c280848080b707840ed86c1059e437c8f284630409015e198805b051a016402b86c10206086c2b49431056e1d6c1fe421b8662040c1bf805b051a08f2102c6fd1ead016e19880591cea036c07084f300ae07d4360810306fe0e14167805b07aa08142e89377262e1a3c7dd9410840b040c1bf833100b239d406d83850d8207d402a805701c2016c0558be507aa39d436082cf040a0c5c0238bfb073616542b28569040d08165f993170da24c0454e405b87fa0eac1d683a900b6506c4f1405b861e0c4c2e885650dee165c162821b1f8e2a5c7f9405780b21b04081837f070a0cc40ee922700ba015c46088af01b6016c10285b90466)))) (q (q (ReplayFast.packedGroup 6 0x361419c86cb01ea14741ba90cf07f20c241d68f570d6615fa1bac8ed0abe361428e8375281e15fa1bac0f51b0a23b41ae83390d0e0dd42af83390026006403280631aae41dc1cd86b311ba101c4ac89311286239c4b548dd925e25544a088e712cd0dd62af837505622372476cf9911da39124d7c9af132923b66c283391b0a03d414691e091cf0c7c10748db841e239a46cc2b711b12236252898c85bf053c69d40f581ea3e642178423030627044da88db130a1dfc4c5888d0a0241dc16f488da1e2261c446840713010b7e4b28f990efe262c47682df095e260216fd0f1130e100c35a84811d6e033416f892c91b726d407a89c10abe14744c8913b1306236c4c0849d11d926d64da90b51cfd432620186b5090142d628e8431003e090c96589189cff3e64722c90f0efe244a4e0c9c11b0b03d448449c19f3224543bd890f136b069c46b48e1874e0cb41bf83f68bb3138c240451d8bb2238428e49a5856e238a4ccc32d074e0dfc1fc48e19f321d9448a405b86fe016a102c431085e0c4c1d382048e8f100c3a347838802370228ec783133e176428e89d08f17069c1fe47838bb21d0625889d08bb33e643c187410f16157c4708999281e17624cccf990e821e2c2af87670f06503c4dd48e1933e1d9c4cd478b8f161d9c3b489b08f1727343b989b48e8343c43a089bf0f060ce42038a0b133d1d0687887410abe265c3c59219254d1e2e878855f25b51d067cc87690f060ce42038741141626523a0c78306721d0400f80130802157c83b89670f160694722828d247e4df42dd869512aa24bc4cc8633039636123c5c013003248fc032478381ea3e644c787670abe262c4c090f121ed03d67cc80f50e821dac8ad90b50abe43c4301c99f0bb3101c4df451d880212f42ec88fa8393147416440f581ea07244e884bd094a23ec90c89aa8bb31f0c164c4a5135503d60e489d51f32101420184010c060dd43598e7f21e224dc73889c70f162734192829b03e625f4364913b0bb20b241c989ab11f603d48644603839226fc2af8407133d157e0098403003a49120e4cf990f06243c0e492c70abe180c470857f227650d434185d9134a23bc2538992934b101c47a849d134923863018f990f0226ea301cf990f021acc2ec90f1216a266c47b913b245515fe4e084071341072696388e1247e4b1c2af88e1120643c41b792e70b7607244ac8931064a083c83b896a83931a9c30184070391157e20186b5248e11e20e4c955125e2664145832503e207242af857ea5cf4b1c00980191c8a019296dc997096623d2878c3750b8243c2470cf990f02244a46ec8dd080e2382963cf990efa0eec849915b258e25ec965c6f9286a4782963c3431e1926be20389ae937726ec203899aa58b10bc21184030a063ec635a847e8f173ec44e6878b13693ec63c0878313611dde3bb8fb0a2b7456c3be877113a9236e0d188daa56f1aec20184788e6f1af437983830e6d4a0e2029282a1074adc84189b0a56f1e2c3c489ca8eef1ddc4dc877113651dde3c4877713a54ac64d3849913354a9e24c89a4a4bf12c44cf52598962260292bc4b1131944ee20184012275492e3608596a49310142c785970b8a403a923cf99085e108c0098403003a245c281877d122a491644690770d6a03a423f522b893a269a911c76f1395086e21786b50435484e2188429240f0ea49bd51f18bfa250a8f3c9490ef2251a8f2c0130032018c0d08064a3c310c492b51b18846004c04151958a4220aa8c6c9bb0c0627328c5c405003e004c1ff858f05d2078a8c2cf990862007c11f8243073618fc1c08339230346048c289b90eca26d28c2c76f0ef627528c0c9d113a61da44d95163850a08fa17cc01f0026496210bc405080218f46f94211842e0be4108430b8d760c2a8adc9d30ed627428a2c4310846171c2e286189d3710c421185c70b8a1872122c3a70489393e1818e4e9313101420089891d3624b289dc51d0919448e36686ed1ead44461bf8bd6a1e3101400f80130c461acc2ca509ba136273c4e587711315433e218842f067250041fc5093a12627344e5877d131542fe85f89b3136a1de44d850bfa17e27343c289d0a17f1dfc3bd89caa137426c3ba878713a542d685a87750f02275285ac9cf0ed6273284dc9910eda2632849d093131e1de44c650938f0e1e044e850838f0e26ca40ac335102926a625b849f1351420698390b3030a4562824c0130032433a81dc42f0852486429a503983f616ca815c6c305ed406e4b2836712ed3f7687b898086d30da41b0836312950da649f8369131d3c362188f0c9fa33f4449e837112f93f461b2836712953ece00481ce962b10c42118b149f3310046e344a1932a2674201840109761284477918d13253de60098403003a046c8f04f618052093480d8074811700240038e070fb2022a7aec12506863ecc093813f1e49014608b80509d570c147554f5189ae4faa79dc54f21d93c762f3834f0e26090a786c01f04853b1e1ac8bd69d8b42fc40e4ead81da4c44074408b8282022a752c2d501924722745c4c31d153a866768dcf1ffa34b2745c53b2359392626d91c896fb11bc6944b6d9c922df45b8876d16d92df63b9878516f939265ba8b790ede2daa71dc40f08ba03ca712c4051fb93866a38813a9bfb194c128808d04ca000471d45b78b6e) (q (ReplayFast.packedGroup 6 0xb2e3c981ef1352072492b8793059612c44e542cb83de1e4c4d481c90d221d04849879f09620c74357835d096623e41658849108e208c43c82dd08e20da433e42cb91ae0e541e6895d072e247c29082ca8f3f0a642588948872b0a4c1ca46918f2607bc4d481c9080a100c34889d1131e008c1af897d1ce21afc92f469183921a444c6836d00451c4620192e28d230b5c202840300460db44798e710d7e49621b4c9cb0c022522192c2a9047d07263d080f513a21e8407a88d7034e0eb416b84310846187c19281c90d210c96202868328a6163c807822b044e0ff20f7c91701ea07bc3d089690f26108c48b80f503de1b3446b84310026252c3a4879f065a1b0420280130032100417889bf03ba163c3bd831500aa01920f7c9170f261b34192896512961be44bb88fb06d207ba192c917064a1b344a586f90f2623ec0f7836f06c624f2362c303065e1dea192c917064a24ec1b78022864b1e4c48b832512ca25c44b7840508061b1437489631ce21afc25889668d8b0d7407a8763042a180449d432586ba1e4c0f788fa842b1a8419391170d8907be07a86cd12961d243b18405080237d424e81ef1316272c4ad8933051e32f20f7c0f50d9a252c3a4849d080210146fa86f903de254c4ae8951124e212c62641ef81ea1b344a58749093a07bc1498291125907be200840501ea1b344a587490b6607bc24e874b0e221be444680f50ec632f44bd8935064a258410a8848997b1a841938db50d8923ee36084310846101430f879b0b1e07742e8479f87d20fac30f8bd48f2739143cf80f511ae0adc1d68cbd0f2623ec25e89d08f2710c400f8793047d391603f89a90f3a36144e18d3d1c5326f4258890a935326a44874deb9a0e394c939496992d212dc4b84d579e0e19aca2944a1935e12ac25049119216101c48840f980260064338866b0b8601f40bf80f900c934f635c9122935312dc25c89a9243223e2636c8d70846004c39483eb17ab020c55c4b6781c20a1c1fe49bd933a101c4de48f5880e23d24bfc6b122460bfc90b46a38d8a1a8c726899a892f123495b849687330e641c9897e953b10143098596930b420c4c2898d0f0a262a4d9c24f1ae126c64d887730eda26ca4d8d22313610c2e201830a93871aec89145b18eda1e144dc45ad880a10042d885ac8c57270c31589ce938718bc31989c29393367c9938dde92af255c3da8952937f10c4211861e8bb303d43b184310846100c2f986190b0e176433e49a18862108c30f918a930f27344b7836d131525564aa893692d726fc4b5836d130d16c62188013003210a400e8401196e16c43214995927605f44a44983880a492a4a5c40508060b3c9ef48f39342406a446c88d130512be2e2894a893b10142009038892f1274478849711dd127624e84970946265224ec9a3095e264a246c42f080610a4200848d092204142984497893a125c47949c7875e2f5a4e0c40118f907de0fb9298936b15ec6d0451d81ea14744ea494b8862108c20286b30c3e163a2ffc5ff129647c44a345ffa31a18042ff89be935b273421884230c3e251c1ff9283038a25bc1b8817c934f03e457e49a58a1626b234fc31f0d3d18ae31589c8909722cc425896093430db41b1896292c30c941c983631a7925661cc944e92ab24a41b6892c9287101420083992896513c3128df3138d24c61d1944c901300ac40448db9c52236a46ac30d11a908161d68204925f1acc9244051817e014247ec5e7228d07fe36681fe91ef012463648ed8706518a475c36f16cd15fe3ba857e899700942654329821e0ca2343c3390d0d23a601b90088a470aa49f2445d88ba148a472c449153903d637f80f491c70b3ca0148dfa63a4db246ec4d31e012026129880891b702d48a64731a7d21cc246cc025266523561829348901b109c88f477ba6ee3f1a2bfc64f17a9157e2a68ea2899709647c344958882132a1bac049267d0ca60168fda8567092c406420f880a1004a2840f59b0a3e641ba820f217e03d415b82b281eb3e641ba820f217e46046c280f50862007c1fd8329230a0ecc12143299f320dd410782b3803e004c00c801d11c61dec46f420f86ea361407a851d1f32004c00c820f05660eb419483fd066a239a194c375041e0ca44e58f990862108c24a893523ce187c30082331bbd12566c28431003e082411f801300320ab403143299b0a3e6428e8375041e0acc3bc83291caa12944d343299f321de425e88f68567274c3bc89ce841f0dd46c280f50a3a10bc20184290802083c19a82b31bd63aac1fe89d307564c1424a8930841f0dd46c280f50afe083c49a88d91d6a0cdc25e88e4841f004c00c820f066e157a107c8d511f20ca44d28eb507f62374196835d12ba25c4107894891ab0cac47488d51d6a0fec25e835d065a236c47548d5856e2352474c8dd097a23a246ec431003e50d437c82428aff0dd46c280f50a3a274c2bf8961125e0a322bfc51d0afe0dd449c88dd12ea274c195807f1b0a03d4476833711fa0fe41ae820f129923f610286bf0962268246ec51d06ea274c03f8d8501ea10c421789990d821bf47ab831900aa23b22bfc3750a3a23744e9857f080212f447e87c3126312944d6492f866e23b625e88fc91bb004c00c8d8501ea2374473c33700c9235625e88d491bb004c00c855f9d6a0adc03143758abe) (ReplayFast.packedGroup 6 0x249449a893912661b0494193770ba21a7419387b9126e0ab43008649124e18bc1b443278dca24cc143876311ae1bcc4958327055a24c44934327873e2494143840508020aec4968df3064e0d8431288450799144646b840505621ee435c8597044e163a1c2c01f002624940f1893512520ffc7cf893706e20e12284c28d03d2072446b8431003e004c10481e307fe3e7c8c987b8855f235c2188405085210046d58f550c923cfa02dc28d03d20724157805b0f720fa41ae87630862108c214861f0a1205f41ff85b90c864784286d3f703ed0da62008dca82fb1b040e2858b084610c430f8763080226546e48369135a05f4300897286d30da44e84509884610c430f8405085210043cd858f038a07742dc89950c8614340be89d113a6272c4e283690a11143621484310c8610044b9897512de25b430085098c52372a02dc2af03d21424950805a8a134ddc4d0405b851a072415787b906ba1d8c0f48423080626849c6805b1306240c48a890119ea241224ec403080212c4252849113250e1649b8939124a24a449986e70c021a9202dc019003a016c80742af851a07a4202801f0026100435c87290b2e163c24e82af050e089c9b380e10ba24ddc8fb82711be50abe0e4828d055e0e540f486b9080a1ca42c783850b2d12762028403061a0c6438c43858e52235c0098019070a068c801438591ae108c7ad8ab8855f0fa4636428d83d2072446b84051f32147435c82af21360a340d382ff070a0ac419a878b07f60c4c58493f10b2d0e160e48f99055e426c14688d7034e0bfc0f4851d0d7210141c285950b1e403c4cc8bd6870b3e6414688d72136069c28e8431085210049bb838507f60ab48638f170ef50e1635c8405003e004c1c28b090fe10bfe17f830916cd0abe0f481c90a3a1ae47cc84050c262a742c785c3055e1274284430791ae004c00c8bf315710abe0f481c90a3a1ae420286130b1e10c454e82af0b860c1c41086f31f21142648c89150ee22422250c40119c90c1e28e84f700fe235c20280130806006438f8bdb06320c1c03281a315724f4c09142af83d2072428e86b9080a184c2c785c3153a3e6446b8431002610a43bb82b7113e431c1578f44893b1cec1c2900e8617066c10284a0851b26c44e985b1139d07a63c18e2903d21aec0e488d708060a3436785cf00ba142418586cf0b9e08b446b805d060e004c00e8777256e44d47cc872b211d0a369508e2903d21aec0e4840508061a7424e828d0eee3e6438b92b6851b12740f48e290d76101420192a10d3a1bcc3c181c911ae10bc211801308520074200850d0f8601740d083370a5604ec2e98c630f560adc1468083152d143671481e90d76100c284c47f03d21e0c009801900ca08b45ec801d01d11276714830b03d10e564c287bf1f310c3e2848dbe83d307a43c142c9934e09161028dbe842f0c7c66b4205840a26e44d28922840b081448e8509123508162868511134507a60e4851d042e1eec0f482050a3a0fac01142058392147410b87bb11ae1edc15b866b0409085e0e4851d1c52235c21884230026176410b87b5061e18645ea4217839238a428e87b90cd619c42ec88d7040b46c455c41e98392147471488d7085e100c214840106ba09143dc81e9042e0ad410287830cd61994116823500fa148c846945906220ebc746930511e636fc4ea89ab0a222482102c8d70392147412287b90cfa07a410b82b5080a100474e8209040a38a434a82c91bc2367c6b383c51312264431989528593235c15a853706ba1004335822d046a01f4846896b059634242bd8d791b1e09941ca895e842f004c00c806483d3072428e82450f72081429b8e2911ae007c00984010e8e1f0c4b58dc10cd6199433893f700ba0b2c68481e90b9e15ec10b8d7905920e541328d8e872b255c1b6894e848b081433e835d0392147446b8431084610043da8619061e091402e8394861f10c421181c90a3a1ed430c88d708020ac42e985ff1b9109160e48405002600642008065066a0fd418783a9242612742d98de1139218ac4ad42058392147433e87b711ae1eec15b835d1c5210c400f82051b5609146d34205885e108c280851d0f6e235c3dd82b700fe004c00c801d00ca0cd41fa8205213211ea33ec1c90a3a38a421784230bb2140429045d98aa614867bc847a894310046df449d8ba612742e441ef91ea23ba0e4c1c908621e4c21181ef0c320b2c0e4879303de17fa1cac5d31b810c8e7e685d285bb15ec95542cb8802370a164c2c913a107be16e81ef05ba1e547cc82cb03921e4c4dd878713790b760e492a113861282165c2cb05b907be0f789c285bb07243c984310846272c4de898d13861e5c0708f990cae187464d42cb83921e4c95089c313763f743cb8f990f0a26bc46b81a70f2e07243c986cd080a100c200855d1b821c7c2e9823307f507260e492a11a7907be27b8ac683931e4c202840303de0b5c4d481c90d220b2c16e899d0d7e39c41c542dd85961a441ae879303de26a40e4909308060c8c16e80cd1836267a16ec79303de26a40e490930d220d7416582dd02fa07141ca84310846187c1ff4395902622b443c8323019a05f40e28405072a165c35f890a872b101420185f30b0e176410a8e710dd225e216ec405131e260435f881302fa0c8c45681c5019a21e42cb85d90b29))) (q (ReplayFast.packedGroup 6 0x34e27b83908007036400180d283df122c6bf41c9865e07747bb41999c9e4a620c3c0131f5a511c3ae417da63e306207ac03d215503be5f287c080b73e9c0cc84ac803f0fac3e0401d8e1e1f2492040138026007200cc3051ee9004e077805b0026006400f8065067a1ac436592a11eae05f436f401f803e016c46b842f080610a42009271032a04642988491048903be02d897f003b10046e0801d01ea361400f805b085e108c009801901de0194116921f05ea2fdc7bc40ef80b603d400e86b7080a100c00f88d7085e10a4200811b032a068c90c875b0a5a36fc1028e710719007600f88d7085e10a4200801d032a068c90c852d01de36fa00ec4011b82004c00c806500b6007407492c5219217148a285c70596180c4dd81ef0bfa12cc4cb40f5803e016c46b842f0846004c00e81a70342140407a87b1030e03a446b805b034e086c8f284af1221061e00f83eb11ae068402d83390026007435b82f30a4203aa07ac0f5122d05f63d28717092d007e02d86cb085e1014201801d0802007c358817d0f221e94638869d16161bcc09d842f0852100424693f7030d05f60e4817c83d32a9c01141c99f32038417f8c31079624220bec05b003e1b2c358840508061a743798f0c803f016c36588d7003e05f428e8d85075a0ce434382ff056e2c541fc417d803e10c421184011b8203e6335861e803f10046e0801f01f2016c36588d7080a100c36c86d727ee05f40f48287016219c407090490d3a0724738820f042210bc0098429003a15343568e4d1d7d08462008d0900b6155c6df92c5022e4de4217801d080204dc6a4814f11fd083e90c842f0852100429582c90f7907a60be805b003e03e420088d727ee0b2c36b86d90d9610bc21184050026100c00c8429003a2ae403884630d3a072437c80231b3207a4280848d0a5639346df80f1040a3e6c70287bd0b8e01920f4c43108521ebc3d989870ca6242414d83c512aa35cc107864283931004684801f086210bc00e813b0dfa1d2c6df817900462a146a4417d91ae108c009817d17a9061e2958dbf02f208120bec01f01f20fa41c840f980b6101420180f50a3a36141d6833907f224bc1c786030d6a39c200fc05b0d960b3c2028403003e03e438c907681f346c446b80f91572016c35b83330dbe1b8416586710391007e8d8805b0eb6006446b80f927ee1adc19982f1217205f455c86df0b3219c43b192190596045c02a80e5044a0a1c36582cf080a100c34e86e5003e48dc15d85b7030e1e6410881e9128e25344a28959127d08464ea89cd1286263a0f4c6012561072648b89030c02244a0c3c05b0eb600648d888d701f24fdc35b833305e242e455c817d0dbe166433892190596045c02a86cb059e1014201869d085e007420087bd1ce21d2c09d81791b7e128447f8aad1212243c12c818719f905f690c805b0d6e1b2c167840508061a74217842908021bb49af852b12322434187890e81f3016c36582cf080a100c35b869d066610c421180f905e205f474d81dd1cfa1c54310417d8026006403282f90b3103e602d86cb059e101420186b70d3a10c42178423003e10a45848f650c42187c2b78cd921e217043d78d57071a14040ee91d3068603e2077c90d121e142c47f405b91ae108c00981e9051a016c0be80ef0c262f5402d828d03d203bc30984050d72163c2e187a90392235c0098019080201940ca848d207609120bec8d7056a19c433783ff2506403a07ccd2d1b9e1fcc6a740ef81de016c14686710f0503be02d828d03d207242118013080205f4077805b051a1ed41f583d9039210bc214848d0a56016c14681e9080237046df80f9040903be46b8431003e03bc1088dab047d084602d828d03d207242118013080205f63dd8dc10b8619ac041830681df016c0f48013003210046e085c300c9016e14681c911ae004c00c805b042205f407785d106161ee43db81a7055e0192185c01f086205f4077937703d21ae4202840300260c2c9b98b0c861705f40779377051a0c947cf40ef82fa084402d828d03d2072446b842f080a10a42dc8327046a3ddc19586b90b2e1c9c388836101de0e5424683f50a560c2a077c8d700ba004c00e80ef0e4e10a421886430f5a0da458580e1182a266c4c0829912810da61b488d70e4e10c4217801f08521b442ab85350a4608fa1b4c8d7086210bc00f801d033a04dc9d1436186260c24585432b83d205f42148431039216e43218211051a108c00f87b90c3e143411f4327845a05f6108805b051a07a40e488d70862108c202801f002616b419387b90f6e187c47d81a70b1e0ffc72b81e302fa0cd41fa8311074e3f4424e8970864f0a340f484050d72163c4e08325a2ae2c2a108c28d050e038421184310422187c585801f11ae0c94200937718f9084614380e1051a1d8c0f481c9080a100c2008511064e1424360928313064ddc2e881c50d3a1b941b487b905761c5c3798df30c4a0d841958385102e08421c2c8b311461974351436193a626344a4897b07320d843a28eb115b50da60f483270a121b0414380e1080a100c0e4828d0a224a0c9bb869d0dca260c2e8876311ae10c400c8429003a100415686490b660c5402a836917ce274c498895c86d3100c20084bd094a12444784327839207a41468511050e03843b188d7086210142018429070a) (q (ReplayFast.packedGroup 6 0x1456126913e857f373c6f1913f1bad06760ce885f00920afc41087ad1062362c51588911ea2217c22480491b3e324c6878c971bc6353c6eb8249088614fc266814f240219843e6803302361f6470388612762427c28a825b090a3b9c5e09099080520c642f8cec9043067415f8f5110be33b46c580231a1e353c7e187cd1cd60c1c6eb48179a1e19866eb8d4f029e4cc215fc661033a217c41082bf19da362c42f88171b3e373c6f1824908d6151498d902d1a9d0afe15f86609043217c3e382bf19da362c40bc85f1b3e373c6eb824908d6130c29c91a28cc3008c0ce885f0cc233b46c58dcf1bc611ac2a2870727b11986011819d10be112402485e10cc22a1c6768d8b1926373c129846b00ee1f4c718900511ca493c6eb8be10916353c77584c9209a40023d6c73311223d442ec86610aa60fac53e87bd0f8216542cc8751178206040d6472d9a8a499c6d44619a5a20c6a15fc0b507ce198c979419d8bc20afc30c8dc10cbe342445b8ce50bc2197c6cc879f060e36fc03b87cd033a39ac6a4419d8886141c01180770fa21f9c26b91d709261cb4019811b1cb23d6409f921f1ec2297401e819d00c11cb60118d831a4e09fc16c846f159a129c0014619857e37046c18ce51b32092403b87d31c6236f42358feb0ade186401187ad1b8e1514396902d1a911cb663a8c710e591eb66728d99049211ac7f5856f16b51866235924f1b7e18649ce8dc68c33113463a8c710cbe17845f0855127fa1d3c6a48cb7099213b437f827d10a618640b08a4283ab03ac0ea82090b611ade16c87ac857f02d415f80b50d6d204e12980228fe74a1c6a447f19f8638cc57546818d024f023eec49d06351f261f585548f8f19843948be28f8707e411b47b38992469a3d8c2d7230d10c621b84d708611eb67d980d68f5700d408d927f23c6056c782479380664e4a270c4e1271d1cb68a4879288a30f1c3838f3d22a214821eccdaf09dd0bde2a1920c855f009c0128d1e84ff10dc17b86c30e5a140a099c2af08a210dc2f0813304fe45e483c926b160a0f6473d864c8f4b33ac21b8ed500220ada16fc14905bd1e7e126879e88cf10dc30c846709f51e8616c8ef48f3f22dc011479b82b249323ccd125188d1e567e690cc8dd30304847447382ce22621b9c20d051e201c1b9837d10721ba41a3446988d211cc43e4549879615240c7479391fa411c26f84e11d311e2e29d8cf28f0742bc6ce423f847e18740da8e008eef0f2c787475d9cfa3d123a5c0c100411d1e3ca91308e8b008c2b692e91ab9118623080ca8e830964011452f8b12401a0ffc1ff0a5d1c6611287188e771c147c94719816a3f3a38bd41908a60d8238ad33523a51c4e1128f8c8e235024173811b25b91c3e01a80c10376008237ec437252d1be63b1855a8be30b9c01d81bb0bda3e446c98e6718520d248bf84971f7617c407d81070211176621b86610bb11bc601a81308ddf0d8c27646e58992338236fc64f200d1a1e00791828ad7154c335868687e7179c8e3426b816a09aa1edc66123490afe331826d1c2e519415f856b07b60fcc71a8645089a1be43ae46d78176035a35cc555148d1ade136906286b731047dd426b91b63cea04fc0ad20ca4efc1358017057e027c04d83e7058a05641ad46038c06401a357c7150f711ab638593ed18a1084613d816304210a6e104829b23d20192352c5e113d91a8e16c8ad08d2b00147b942b78bce22dc15b469183760ada343c72718722f32342c247004519f608e82e700ba03b232ed1d71dc107d62b782d703e9191e1448b808c6710f41cf462b9eb61f7421294408c5319ac2ae4611806a06ec6c9928f00263e9a157c4510bc2197c54382ae8c0736041b0460189ae23f22ffc4d706c117f62b790788bb3178482c43958bda0e522e8c3c525b115b62b68da50792008a2e7c30309211716268844f064d17061a791c70486025438945b99f9a3a522dbc009278516ce22691751e1116c60078d468b5b15bc2cf45a985b2000a2cfc43b214d163e95f92bb063515b61e291028a4b04fc78e4523a5a6441a290c24705b21c1c1be40f98e5203e228ec8e91f120cc491c451180de20c2286c34b2499142e36786cb0b9d142632480951485004e00987c6895f004c5db44a580261842250c01327e51276009901c892f004c45c449180264e92083c013020d12360098a308817004c20541f9802607e207dc01301f5118e009923c886b004ca154431802638b2217c01327a110a600988e28847004c86f44058026473a201c01320fd037600980dc8803004c88543d9802647021e6c0131e510e7e0098fe68733004c3774395802644ba1c2c0130de10da60098c7a86c3004c717432b802637da193c013086900860098020864b1d3c2ab4187869209ec12041338026178402184511c5a09fc7d081331e2a15ac323864d0cc20ee42928186861f004c02181bb1cd24a144f1430ba3aa4ee2157c0130cbe178421b8e2d055e16a4342859f111e15b2183c01327f10bfe00d80bf259d04c60098e6903764a1413c917f117204c20fec243076a07f217cc66b20b50b2e23091c885931f9c00142b78bce2b7215ac4d1216d0abe00985e108a210dc613906a851b1c5482e4245822e015210dc0a9042209dc9814211815212b2107c71b00ed0816235846f1a4503663b5877114ad) (ReplayFast.packedGroup 6 0x14ec6b544a1998e330c5df8cc088bf366c29d8d9c87731d243a891c921760084063845f0c3106761dc819c893b041c20743b986ae29543b48a5286af1e143b98a58833b067452540a786ca008a026c90f0892029c099858d006a0d5c24e804d0092241445f85e10772481c48e84a102324d5c8ab92b8894304cc02480350892241402f81d922ae4ae423d810713d10ee60538357009a0ee4349449d8b32012472e805e87730ee408c8133009212740ec90050942117c31d80ca893b04cc2c6804925e20bcc16743b98266012401a8449120a178402f81d922ae00d40d483b9093a4ae2349c357009a04cc01a80a7117e1a4c378822903b21232378c47b13ba2452349c04924f204ca31dc4490092241434942cb889201244828035117a008416580f286af0134053863b06ad1186211846101e518ee09980490b1a0bcc18281db0bc2108c31d84490092241409986939d8e3a9231dc0cb0d26302a1abc13306ae112431d4357826600d41ab805d1e890d5e02680a70266112402489050bc2455c378822906563bdc802813108be24341bb8101239213741ab81388de304cc167c0351e8904c62248049120a00d4032900503b2041c95c404d859e04c42248049120a04cc45f88f30892012448280350bc2481c48e804d145a1bc248ec03507ea3d5471042cf82660b3c2248049120a04cc4798131089204cc053858d117e17849038da7006a3ab2098c13102660b3e0248449120a0b3a48dd06d016d04c62248049120a04cc09888f380fe1bc2098c0a708920124482891b11e604cc01a91331dd204c248dc133006a029c2c681bd1d5a166408d891b064b1f0419287b89237185c34888798892012448288bd10f1240e01a82290662017a3bac90312361e1c3ba8a58923729443b88a5486df27944f9836f13bd24665298a510efa28d248bc0192765245610289e692270ddc802491197362e341b38bae921b0ee472548fba2e63482053c90d122223ec09980350452029c8cc49118c36243e22481330c7718ec77b490da3ba04ca484c07719e518f65fc863d17921e1c5d3463d8f021dfc3bc8ba48c7718f473440d994b603648178a368a6b112424384d9082a18ec29a436b92120daa485d17d159d136e26d92c891f704cc47d807f0892012448286f092132dec8fa8bc90ed62e92482c6d121390dae1b58dba8d5f1abc82e87b8809b47e40264903946a28dc3b68a3a83033be40c08527196d0afe15f8cec820728a4081836306da289a480c7c10e92417247fcdef200923ee22485e1150e04cc47d82cf859e1bc2396ccdd0e5a34121dcc3b9076a192247dc1330076466247cccf31baa3ff4699478b99d21e2c6754273889209ca09bc2cd026d0426856810891e7185c1cc8e8891d71d3c2a887be8d771aec85648d7a8162f3c5e18771174515fe581876d160d126e01d8015003602fc10c81e305ca0c6c1388ff884e704cc112827286cb23cc5a188eb171e0d945ce43719766126c5d6857f0ef22ed21b5c8d706e22e541b58ba686e30dc41b78b8a91af2d245b7836d16a509ce331827311ad23d68cf8c2d1e7123ce1dd8b89168523c6060803b288203c246bcc67075a0aea45fcf2d026522e61c7838d065a39d2459c72f0d3921e616680f28bb3343c7358dd685ef052417b4431825e0014048430787764e220ceca470ef22922099c19d15024aac45f83070266217c6eb88b91166235c90087d310061f447288029033a22fc218813310be353c0a18df91bc621e42ec48e390be367a45fd2ab0266217c6e788b91166067409988e3117e48043e98e3110be23be82a8d4e917f217c45f48e3917222cc099819d11ae238c6c391090fa638c48878fff1b11238e42f92010fa638c46e7910f1ffe375a46bc13310be067445fc0ab1b3d22e64188132916704cc42f819d212a35ba099c19d18e204cc6c1819d19ca009c6de90951aca01cc3e98e31116641546a448b399ca22cc7ff8dbe9167009c6de90951aca01cc3e98e31221d228e1048fa484db0eec87a419d8bc60674183826d114622b642f8d0e914709b40ce8f5110be2266676888d9a9e499c6eb419d8bc609b442f8dcf033a2234136885f1b1633b46a7802f225a01ca0cec26d10be373c446826d10be01240ce85f31b16324c6488c95192e33b401780730fa21f4c7288867100638c49278dd708d6151c7c0840909de131c262857d0aea210c80288e5117e121424588991a5a00cca1e90d3063522662a38899021e4f8c386489d8992510a44cc2d908da043c17548218fa638c440187cd10c20524221882120812236136819d10fb217c6b747cf90021ffc3fa87d922d11a96019874a8cb33a9c72e87b884db06746e08d830bc635946848ce50cb20c1c6df814924ce3524300802304da3f0c3e78d988cb333946b2865f1b7a196488487d31c62151c2358f81108e4a942608d272286352232ccce51aca36f488487d31c6221f432f802304a644243e98e310faa3b6c6398c6f0be618942358f811fd6328426384c50afa15d46e388431e5e1a9444e8d9904b61964901487d9b7a493c6df48798ade419a14dc29b053909b6a3282330cbe09b415d83a720e2004400b85e1086e2a4c8c7806490e7151c425c14124a1211e23883d91ff921160138feb03a611947cb48219fae16420cecdff03391eb661b88732065)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2952099ca4d14921db4523404d809a496c09943dba1aa4caa1dcc24d23b10e06127873a856f10dc15b430f880a0c3a10ac77d04290cce19986c486ff417c354436b9c7e1b8a1a6c43715250a9e22388d4832f065c4d341f7854e07da1a5c6bd11d90cfe2208af6864b30e442942fb805a4202174c06d17950b461478cb2859b09345a64283809a5092138c04d20f908ae8ab84ae8453195455041ff80da0b420f6c6d3163107769e68d2683b736fc2218d0883af08b401a91771f76382405b88b4837b0a4450f417b966a191c59b4137806a018c4138fba809b01346e041318d0e45ea084c8e11e8903f650c8a1b0eca2872079c3c7122101662aa8ed706d50136099804d00b24fd422485a3195e1bb432f85e110522a1c2c481bd01e623543a781ed0b9641dc3589187158a1a72079c65f089217842d18829195e2a1c2c49023037a44c43a388cb0f2e4c24480822b03da12245c34059809a197c8d78132809b04cc01a88bd089201244828133009a10dc0de85e11f6a3fbc26a84d32392188202bc3130d163e745eb404d826606f422485e1009a00d4024890500ae0f6c8e180590262157407986f1021208941fe83ad0756481c07e88cd0a6a22ca084c5e103ca358c83a88a106fe11ec81f84db21c646fa079c13307b6157401a91c30892012448281bd01e61d5c07e81090d3a121c8fd410985d21cbc1c483b1119903ce09983db0aba03cc1148035238605ec2248049120a06f418d848b11aa0424397871d03ba1a72084d03f288a186a079c133006a470c0bd8449009206f47ea81e51ac60ba408488c701e6017c0918e05091607fc13840f38892012448280b724de03ca084c133006a470c331886b021104c609984490092490a07ec5e10e3a0d3426d40f38636122c20740598266013402b803523861124024890500b203f41eb92b901e6012401a81d7093903f609981bd009a1124024890500ae0164098871101f904c601a91c302620ba40eb82cd08520d2c0ad8138826300d48e181eb07220e1c00d872f069604dc0ab92b881fb016409980350892012407981d715b20082079c133006a015c8cc4059826600d4779805780ae04c407981330b1a015c026917906ba11242f086250ab203f446482cb03b6089411481d9102a0ff41d383ad0756481c32682830c260164024840b081d016605b8058859718ec30c93b51ad909ce16f939f19fd03f6026805703b604cc0ec80fd04e604ca0edc04d00ae03cc8bc8e3f03b5077606388d283b704cc0de858d006a21e46c991790ab201247a282e703b61184083847b091a1b52079c05701e604c6099915708920124482876881fb1c7416540f3809a015c07e8131026607640ee82fb0c2603cc1c742fb8bc20e0430f41318266444416740fd809a015c8bc855501fa455c09840fd8266013402b861301fa09ce0ee81d9071203ce07986fb059503f6099804d00ae45e42c680fd0dba00d402481bd0b1a21e47a282e708f6108c230837702321b520f0c449009224144728e0900c904c6099804d00ae112402489050bc2187c38e91c900ae11240248e3a81fb38fc0f04057826616342248049120a00d402685e1084a185430b8ee900ae03f413989fd0aba1d3c65b833f0dc20c9490382fb02610cfe07e8133009a185430b803500923ba4139855d06020f94192833f026109ce2248049120a00d42f08273240e01540d3806084e723cc024803500c6012401a8bf283c308a417083e302420d0207ec0570c2e1854099858d009a11242f080fd0f0e1b840f09207117e3b641fe41e1826600d40248ee90c2e18542128449120a04240f088f326ad09c624591a083c3185421d8425089204cc2f080b70a121d548e4848725a205cc2964109889201244828133044a0aec13982710916190446a40fd806a01247748425089224143e384730d2638fc3aa91c9090e4b442968e0903c2058495c831b07c60d0202bc04d0ea2015c3e4855680af04cc2c6882b0dc2178422486150ea2481c01a80491dd2185c48288f900ae0ff43db83b90e9206e48e4831b091223da02bc8f91056178422486150ea2481c099803500923ba42c68905009a02ac112805705ce126c8e98c29063623d408b810917ba05e202bc133009a20ac3a883e91dae23e42c686e108f6243409180fd00ad24360998225006a512247cc133009a178422486150ea2481c01a80491dd210ec2b7890500aa239c19592b9018e2fea473d2df1d41015608c805518523822415c7510266012401a822911cd1d46099803500923ba430b8615084a16342248905009a1e1c370882b0aaa155c3dc8c0907721d243a8847b003606e48e48ffb063520ae099804d0c2e20ac479c1dd072120ae47981330b1a1e1c02686e10c2a185c3e0803500923ba421d8449120a178445f88f9121a0b9c08b8c2907120c6c4159232921b00d4091848d01fa23da47cc049026600d448d805e91e704cc2c687870dc2185430b87c11dae18f421d856f00921124479935b065523ce479811b11f123ce01a80648fbb2e8c5b5829516711e1e0268d9302651de648c87790f021e1c52b4779946e1de451c47698bc23fbc26cc4d91c911bc619a8fd48dc739f437181e483c30b840ed81e10fb91a4e7858425089214ac2438bfa87030e045eb4059949a28bc02c864a8c774f746ba46198a86) (ReplayFast.packedGroup 6 0x1f543e687d11db61f9c152820d017a33ec26b819d1c320ecc52a819b176102f603584951c0e110483785dd0226052c05e90d882272ff460081830f961f143f7842919f2044c08d8a62885300bc16c80bb08d2035a211c6552702008c2058cc0833b135c01181c5009a3c6c7a58cf904fe0672205cfc31c722be2196c23f05de069c15f865508821d0c3b1826502a24e0401183c7048e36c401181c5009a04fc0a78cc709ae3c6c7a5827f198606761d9819c857f19543b1840b04ca4e0401183c704522fb40238cd48453093415f41a785de08fc19682290046108c68581a71981108e32a87430ec60544674878b2412234479893a084530cb411f82ef0caa1d0c3b1804d045233041248b79081b1d7c91a926a84530cb4177823f0ec605443c58bf104522fb40998cc68453053c8af887f0fc2449a0a8c2650caa11043a180790492480490a87d50f9a08341058edb11361f6415182290c6e449c1e086c90ac616740a882fc865b0bbc3b1840b065a008c206804719aa14546c3440d990614545f6440b97fe011c680432d865a311c66a8c4b02660d969338d3e865b455c02342ef847e1d0c02a876301c2011c177938105e7336c6bc881318b2340c0708441009a01dc3e685e70fb239ac6a184d706c2114c024832d027e056c047875f04b638641ac82f324fe42a423a8e2b0d490bce0118d7905e63482196c4d7004635e40268f1b1e9609fc69083b306c90bbe02a876301c2011c6bc8cdb1a06366c0d3802305233164070813324ce350a11fc0550ec601346518da31a2633c402380290886363c12492010f9a1f6417784372702008c1e38e6b1aa6135c1b0845300920c2c09f808f04b608fc1488de1065a0fb6019811b114e1ba2196c023009a363c698827f0d4508fe2f3823e86173c6c7a58d3106861e82177c04d24021f341248ca5194606f401181331cd6354a160c43b0bce167c30f94550de63a2215fcfa900ed06965e392d7174504ce2f381df273101561d08054814f130c577405582662fc402a82c119d901560998ceb009a33c43a18763050e03840238cd500aa029c0118cc305b233b415f846f0a7e02d43b18069061604841778b971726282c0d2837085df14fc2378b9709ee2e4a161c2ef243e0cb4a0542c1846602d446d82c282670154160813286cb0b6456a434b9a620b3e2378fc3204216a2160c0b5046601a470d943305860adc0cb873e8267375c6878763050e03840238055009a029c16082cf0e8602d421b813306960d5e08d91191fc10d2e01182530cc234b4179c4d705b209fc56a42cf809a3782160c763050e03840238d8a833b0b645cc41338dea1d647479422814f1d8c39988b707ce44dc37a907706e1015614380e1016a01545f8819d04660b0202ac763050e038402380551b9a362405388a500463b5c383846b27b1029e6eb8055816a1d8c14380e1008e015401181331b0e029c76b8555202a0c2c694847b05b211bc5c840a78ec6029a099c02902650b1638391ac8583418c16183a925290afe96b92350581015614380e10ec6229402a41bd837a374a0fbd20b22bd077e27088fc834f094c89f419d850e03843b18055008e029c01141338e0e3a2a053c2bf1b16094c6764055809a015474783e703be015439786da80ab029c02a40fd83ee367a02ac04700aa01340d381330ef24b5c0ce819f210e0b1407e41a7808e015402681330c36443478388fd0eb20dc40d38b6d058b33b4a16872c8267011c02a804d0c361acc2ca86dd0ad2159c181830122c5015602683e70c363c1c3ac8e3f06e1011e02a804d026600d45eb8e69075e51641428f451de60c0c02386c10706108c1a580c105e50ab65318b0f096a2bc2154d4491b8107de32a8de0826704cc2978133044e01547c593fb17ae1bcc1c187388267378c02a82a90e6610dc0268e8f037639a43488035058a37b41f682ad03ee4214099819f1e350b1673b875c8553378c02680551d1e2f5c73486f305520f9c0fb8e811d120792154cbd70de639a41628e810e723a2435881e505521dd2162ce690bce06ec9a682c50eea0aa416742c58376179c9a68e77059d0a4e587876f1625088e2bf87850ee62c5a10ccdd30a76376a0efced70aaa235a02ad1af00a906f689f8dda820f28240838d970379041e51a828f1449015602a8059886e4a3202ac055020e01640ef41ed83da2c3a0efce4f009a4a647344059809a041c96b80590c36163446480b51b8e155409941d99cd207264e39458820f013430d858d020e414c764410783be37b4026861b0b1a1b7418083030445029e21d928c80b300d4026805500b20b1430d9277016a393c8288ef680b3016436586cd06e232b202cc055009a0b1430d85850b1a029c02481071be23abc0e4841509060162083c6db1dae155431e8da50fba041c0bd8b5305262cfa083c0490b5e4bd446940a78c3616342c282c500aa013410c81d91d5e0724083835706e2414c05343579b760d941d790708433013430d82bb246a163410c405580aa3702084c10917ad0cae08d92de80ab231c162840d00a9088e1428e6880ab443416283610c3616142b782c5009a088c1f183d7217601544738df10656441495c42238c36163436d8ed70aaa18f46f142198db6077e1b88de2820f07641118df10432077c0838b86826704cc1ab8a510ede)) (q (ReplayFast.packedGroup 6 0x1f4c4018d4d1efe35b409f81411a1a4d8c6df4081a7020156708800d0ec60b2c01c805501023734675802922121f4c4018e31014e008c383921b194246b409f84710982396469540a7814e375a056d1091c66211a053cc8f050e03840ef4081801a00e46b64055801a1d8c2ac82cb007201346b6805500460f245808ae525ae088c583833907f20ea455f862f1bb50156026800d00721d8c2ac82cb1bb63734675906900d600a404092d7160201545834081809a376c3b1808101fa02b43c091ac810301ac02a8ba30ed646b202ac7670c4e18b479540398bc601540408039001a1d8c053874327020fec2b684370ec6013434b8ae8814f0134678804d1b46024c6a98ca519460f2c3b180a700460fec1268aa8814f10dc39986fd116e186c46e86bf0bc9024e8ce8df880ab384401c8081001a1be40269381004601543a184370ec61a5c061405599e2015405e40818072150c0068763009a156404080230792029c04983fb033a1c1c0b193a1174e10ec43b8e8f100a2ea4a0587430d621ce41cc82f71a26112c6e2419d9ba619546cd41638792150c3b184c30e0e2e9c7478ba90e862a4467840a79c2200e40408023014e02ac67480551a15029e05384410e86150c26193a110da21dc43087d70a2e052405591091981029e2a1804d1ba633c426187071521020600687630ab200e42a1804d0102058c3a18441033a10eca108697178e26dc32a8d9b014e34820cec039001a1d8c2ac8081009a058c3a18543033a10345e3419d8ec615640b184410e86150c32a8d9b19b6130c026919b10f6144c28b8485027e319454541638a8601346e98da30986058c6788a9122e6442437f8d310fa6200c6fc85491aa604fc8868e5882c7130c02694211a6216b43d64081801a1d8c2ac80390102150c58040fd8ec606945e383bb1d1e48d431e8cdf05750206708808081e72ee41394081801a00e40268081009a4e5c3b1875f0ab2030e2a18b06817b02ac68940818a861d0c3b38dd319e2130c5484039801a1d8c0268d730e8602f421b80391aba19549c0802307f61d145d8875f20a61bd4747830101e62f5ca134039801a1d8c0268d730e8602f401c853f086e020201cc0bd2702030c29f8763009a35cc21b86970e861be48f98d6f01fa00e42c482aa81fb346c01180fd1ab5030e3b180bd009a35cc9c087430ab614fc3b180c281fb0b0c9e440c3804635bc6678437009a1a5c5b8825318f2356a05ec04d1ae61d0c3b182cb0ab202f46ae8655034a2f1c2068744817b1d8c2ac82cb009a35cc3a180bd034a2f1c3af90531d1e48d45cf8bc506c649ac01140bd9c2235ac26187630596333c0148163009a35cc6b584c30e86333c6b78d6b0ec6156416580c3017a1e0454840c3809a4b5c5b883e107aa333c61a8c3122e6293468d82b100664e447dd8b3b00ca356c12281c7172d02f62ac82cb015b01342068ba8813f10dc014861b221a48b2040c04d0101024e1fd856d1745020634b93c480ab467417b400d8ec6013402a80ad001a376c05e8d9d0caa020485e83b32702008c1e38ae7074e0fdc19c8337052607b415684f7160102063d28d4d009a376c6ce865500524e0401183c7049a01d43ea87cd1db6381c6df80a90896391c89c8361027e096c2609017053e228c695400d815a0154040800d1b9a33ac01490910046027c6ce83c7049a01d43ea883f07720d0c3cd8d2b0a422f5c6c44081815a01546a68093010233aa049cdcd0126008c3838763013e36741268ed72295024e6e6804d1bb60204675809f1b3a1954061804d1bb60204675809f1b3a19544f78bd70686323c645809322122bfc69540c39b12092455940ad818602b402a80fd004619543a18763009a2c4c3af905325ae1d64747830117ae1a0c17880f281fb19543a18763009a179c0c3875f162502b605e8055018603f40568d990e861d8c026844b06c213543ac8b12833341a42668d4a82c70b1401140fd80aa02b407e80bd1b3103f686a844b01c2013404f80fd0bce0d846c08a9b20d502b602a80ad013e3662056c0550ec60134056875f246a058c80540ad80aa0664070845f0a7602b46e7419981861d0c3b18555160d02b6056823104dd052e22e8360822702a43af923502c612b2061c055009a044c061814b1b1e06640408cf08333008c12383c7009a06f40118199005e3f0c16c87d11dea1f9c1a190bd1aa6066e05d906082970154026814a818701349c08219009a01540408cf10226030c6c782491ba6130ca1d81999fda34c2061c04d2702086402680550226374c26180c282974ce46f040c3809a374c0a5808119e21d8c8b98d310d7201346528ca3012700ec73481bb06a240640498021018647220a5c04d010233c414380fd235e1bfc548412d953e0fda089c055009a027c6d140bd813e01560268055017a376c6868d9d04ca19540898023078e08a46758fbd1b3a1d8c64580471b12008c12383c7009a376c32a82c103322d52089c0bd022637fc675411386ba02f43b18c8b008e36240268ddb00aa367432a8d0d04ca32246468c8f0492485403b820d0faa1f349c081331db61f647038dcd1a9a2d041518e2320d248d41e08005244a2de409688390dd502f66ff8763047e1d0c1778655034e0afc1968cc12702008c1e3842304b6098c12f93810046179c124804d1f86) (q (ReplayFast.packedGroup 6 0x234c698846f01a9039e128822d006a34241c5802904a201d43e6822d006a39ac6388c751b8a35242f480e705da349c2378feb0ade0ba47b742ed806a046c9d890e71eb20bb47ef42bf84a20afa1d2cc171cbe11fc28284d308422fda1c5cc1708ca0e1e50a8fea85d33bc42e985cd0eb616941c5428b847a02bc7de807d01ba0a2c42f82e919823354678806d0886106488088890fb2218c1d242e9847a0a2c42f80af1f7a071c03e80dd005201d43e687d11ca20ba43298d131b1e39ac6838d5308ca49fc92e8d3085d302bc7de81c7057f154c156cb6b0972127c2558a7116ca397c5af428b815e3ef406e8ce500fa34247de8029038e01d43e88e510f9a39ac6c18d491a0e4974232927f1a4d08f611e807d1a1d08f66e080af01e63ef46768223805246dc3e687d90faa226c76d8049192232540d288d312263782079c5531f7a071c1ff931f19da3fac2558b68815f02bc0798dd083b7000471140f381ba02bc079807d1a2235c40ed81490a7a370c2358ddf10be3794a3387db0fbe3cc440192a5103a0e1a0edcd7100fa3444677846b207903ce71b80f282fb39ac436924e81e703740578cef18be4422061c85f1bbd02f671883d0815f01f40be80dd057e03cc6858443015e35ac0a480bd03b6008c4698bb9017206646a580c31ba64b5478f41db83b635ac685824f078a36c446981bb04b62c8c07f823c817b076c03e8d0b015e35ac6c3857b017a217c6e983c11d7a519a05ec0bd1b0d076e3298dcf10be374a057c0af1b9e012442f8fe31ba634a423d865308de28fa079c2bf00fa05f406e8e3703b60ab4011828b01e6194c111428b855a008c018828b045a51240dd8d9325661232145c2ad004600c445e8d6f192e14f40a48bb90516353c99392510be234b2145cd6f029214f422184c311a62ee405c81791a9e2c8c3e7818f05162eea156c2e919fe46ec43a85331e4e088e4568d1283b738dc1118d0f10be344c32981da844738dc15684c300da110c111885f07c2092c20c8d730aae14e40a48bb902f22c7a1f0cd5b1b1e030e0619466844738dc11182ad898600c4011824f0e160f8467f8d010a7a0f1491d857b0f5a3a0c2918273055a33e21f0c02305d3130c03684430586209443e8d72857f36f403e817d01ba342471b8d650a7a05241618023057e360c63a8c7103762ee46a492511a4e0b067ad92b30be2109c53242bf84962ee40bc8a8281e72ee40798179151d09163e083ad0f6d088e1ff931f1b1635bc5dc824b029205e459041db898633fc680853d049615ec0ed8023177203cc16041db99c23bb497f417d82fa33940be8dbd02fa03740ed825108d60afa0edc0dd0986094403b87d31c6205f403e806b0f9a1f5c0ed81390fa239441118d831a12349c6838e6b0fe5088e261825100ee1f4c718813904a201dc3e68d091a4e39ac3d58d4883b7130c0ed886484333b2c723417d81ba086403e817d10be07b466a8cc119d250bc67841ed80fa071c03b87d50f9a1f443e985331ca238c41e084c3044607b422182e908d609121e0cd872202374a111c4c303da110c1748e6b287e363c6a981391a0e4a1c698417d99da08646e781c702f9086602480dd006a0f0442f822d116a512403e8ab90236068c23d821919d233c466285390ca62ef210cc25100ee1f543e6889b0fb2088c10c8441074a0ba21e0c0dd00fa33b40248dcf0773094403b87cd0772343c735870f1a9d0ee6261825100ee1f4c71887cd1a1e50fc69681399ffa11c42fd4135869e04e409a842b06ee14121d4c6a70e190076355801c874b316c28791268733129c289438b90221972136c6ff04d90e1e9728022866f012422d845711ee0082196cf4914c90bf6829838a85270ddc14980f085ef361c16c8d2885df48845e881e48597473467041dd99ca07746de401f8aa61cac00f42c59b9e4f3469642c3829248ea160c17916450afe6b282ab1b790ac68578d2c83d30e1c0f442ad82160b5c7ac42ab8986510a149ce5f01d109be1658a4684bf482c94442459ae641046e941ed80d6340468981ed240108fe6c38d0b242a374a111cdd3279a34c210cccf9279a342a0f9c74d0f7d07b62208ea8838f092c1288cd4837b050440e41a7815e4f9a0ced00d28ae12020b1c5b7278d03766eb80dd033a3ef403e8d0d1bb236746448c8d19d600a412880750faa1f3476d889b0fb2058c0d2c2510ca6175c132844515c237f47118c5b224e481431a81f31cde00fc1d282fc833b03744fa8d9d1bb233ac55c819d02c7058c6ed419d84a2194c50b40dd9b9a067471b81631bb636746ec86531b9a067401881a51b1208b46df8049289235b46e6855708d6151c5de847b037603720d2ca751bb1067603e8d0d1bb236746448c8d19d600a412891b70faa1f343eb85331db6226c3ec81631bb6194c96682651c462b840ff8c5b224e1c043849205007e01042b884c5074a106a0b1c85f1b7d03f63ed912681871f840ff40bd87fe092c5b940a7805209446ca91b681031f4c71884ab09d901562f1803980aa00e40068763009a376c6b68ceb1b3a19541e580810bce4e043cf83fb16a9020601c800d00aa36740268ddb0caa1d8c1658559160101567088055007200346b68ceb0102008c1e480a70a9644243e98803031e04fc78d92d91a55029e01c8ceb001a35b404080232212) (ReplayFast.packedGroup 6 0x11c04f809d015e3fb4054815f1a66026c6aa80c50bce1e7a062d01f027e4c5204dcca9195a010c05490bd25f2056400780c501360ebc10d415f8152057c202856a82bf154c21b87271872013417a82c7004615bc1268feb08ca11bc27d8c0f1b01027604f8047015202746e68fed1a5636fc2258e4727ce3c6409f8d891a9a41a412488a8813b027c0238fed2672010c05481dd21aa112c72393ff232202740af85a70d364bea0eec1dd0492360a04fcdd7008e027c0578437009a04d60548dc127fe464422591391c8e16bc22e8f6c813f011c0548fed013e08646e0409fa85a0b12023c0af009a027c6d28de91bba32a468a802904ca011c6c892010f9a1f446e387d90fce449c84f8e23027e355400293cb026a34cc6dd819988de3efa04fc09f18aa31646ce81991b362f346cf41999a06367c6cc8049215e3484019811b114e0afc14886e902fa350a04fc09f0332179c2a987271872416c3cf856f08ce3fac6c0846508de4c84607419987ee0664686925b1a1614e42618d010492342c23591a28333496c0cc8dcd1b1200a4235824924023fac3e687d10fa615bc3ec87e71c62449c711813f000a0a2c8348dad09d90a2e6e6846b191e322c9e581331a563efc011419984ca0a2c0cc83651b0e352c9008e0b213d0d962358539234609241b2428b85162b5c643927f215e304a145c0290516320c6c3920102661f343e880230fb21f9c8938e23027e00149e58d2905ee4182145d0af08d614e414587991b06347c024813307d90a2e261828a87ef01346e98ddb1b8a130c2358539215e34c4019811b057e363c145c2492345027e026828b1bc2343c6eb82650aa610dc3938bdf1a9e427c3ed8851013d0a2e6878dd7009a37846e7828b04ca0ac43d58c09004609346be8d4e8517373c1588d8b023600cc90087cd0fb239ac893813f23c6353a0f9c2211f9a3bac0f98e9905161a721e8c1d91de503766898d531cd6376a057c0af008a3682057c045015e03741d143c39772008a1d1c9f51b35037603e80dd008a02bc1e88d991aba340c024844318a6315c26183a300460fdc1e18485200a368a1e1cd0303fe1f843fd83c287ef0524221859110f621fc3fa87e107873c8c97543a3888614f426191bb074621b42eb943e8747052426191bb10da21dc3ec8861287e20148588145011e145c2ed818f008244f41d183c287a338dc05740bd8dee103a057c04501ba02bc66d8ab9017a357403e8d0324ce350c17488bb1a410ba626b82e8817b357466d8d9b0a7a130c03e80292212340c8d687cd287e17d44f740af808a02f46d280dd19b60fac1e8872b0aa6007c3de8d99071a02bc1c843e1884210ac5fb43d180fa340c6cd84c30a7245cc690803302360f4412b8d79180a0b9c3928eac87a311ac26180771fd61f343e9943f1c6217dc1e841a18d9e104a05ec045017a2ae466d874113bd02f606e80451b4a02f4011807d1a06336c0d08d430e8201dc3e88e510faa14cc2a98d991b3e217c6d185d707c235e401a93e701aa0afa1f0c9b5266e341a06dc0db00ed02f606e804500fa008c6cd8cdb1a06130c385806b00521d0422180750f9a1f4c05e882c87173b6c44d87d903490bf61288ed083c34ae40f042f58aa61cac1f5801f21da1ef417a82fc865b128c57d41a19cd61f346214195a55211dc95981bb0be20cb206ac0490236154c97b93e9006a065402e81a10e7e3d2c343931d019229f46588fde815f414c42f9220808b02bc06e804507c227d403e8d111ae205242218cef24ce35441c58d8d01aa0fdc01140d589ae34449a9808f0fb63ee47668d2f01aa3c6a1fbc029029209341e280750fa6200c7a1438b99de48043e68dc30fb2519c1c543e1808a02bc06e8de71f7a154c03e8d1119de00a41f08d5107ee36341fc824d00461cac1f587bd180a0e348298d2f1e3e02ec96a43f9829e110c03a87cd0fb241bc713808e87ef053c22192010f9a1f64837808f224e17546e1825b1bca40946ef43e189ae33bc03e8d1106760f8409f83f700464cec5fb43f78052093403a87cd1b861f64893838a87c33c6c39f80c907c2008c60b8fb1003d0f8639f80b900363c6c69780350052093476687d10fce377c116846f1fd631ac06b433b99de01f46888d8d24021f343ec833b027e449c1e0cdc30717030c6f2433b9b1a33bc2a9873f04920ddc55640d590221fe45ee404581ba02bc06a89f5008a01f455c833b1a124f9c687433b80fa3304014825100ea1f542998d012202344c4568d08857f08b4a2442979a5a217c698404593ea0112139c5d71bd5011615f807d157201140bc82731132280411689f7052e27e2022c0451b82012426b803506760ba470e433b89ae396439f80c5067501169f484d7045a0e2c5ab83c11c0a40c400a804522350f065ab881102fe0e9618c8792871708b426b80351cb21cfc00a801b018a40c4091890303c50bb69338d4885d300cc72c881115750afe0e38ab913bd0ab672c8811257e05fa145c5a10b91035603e80af1f7a03546798ca71956345401491b7047b1f543e68edb11361f640d28de91bc6217c6e340d5847a02bc2a98fbd01ba0a2c01a822d01aa039c42f8ff3289233c408d81a10ca62d2c1d28023049e0ab2073cfbd19c90356116803500fa094401480750fa21f9c15f865301ce217ca24810b0236)))) (q (q (ReplayFast.packedGroup 6 0x381c3ec8edb0092111c482811b006615440b284c908d613b437f8ef7081e0194245820903f604d45ff8eeb11be343a09ac2651c460a7400283632085032601480750fa638c40248447120a15446518dd308d613242768de10dfe3bdc20785a709163bac46f406b805201d43e687d90092111c4828e5b023600cc026816519f6354c6108d4b08d6449c7f58d4f027e15bc77b840f00ca014454d85a7090e16fc7e68eeb0ea61aba00fc165026a093401480750f9a1f647038dc51b7a132468482651c4600f40028156801f011c0078da519b6368407e806b01921cac60b801f07c2119435a92311af2301473085051b3103262688da50e8236642238c4f0192348476887d11ca2316462a846f1a0e367c6bc8ef7006a169c70482be8193111c62c8c550192367a035cda11b36366403581119b3605946818da3088a175c98d941d1a8501ae2238da11b46175c62c8c5500461d04385806b1a4211b476887d50fa6367c2998e310a0a182c2768ef7091615bc26085a7189e0c6c36c832280d7368438581651a06368c22285d700d6396c6a184c908d6107a07ec8e31b31003e023800f19e615440b28cc119de33940248447017a33c4329826502220fac07e84d10e56305c00f8c4f0f7a2b040f0920f0dee105207ec3eb19e2175c2a88ce901fa3314678865302c311ec57840fd82ca3304222811b1cb6331c0d68511027e03f2088c0bd19e233bc3298023049e2aca05ec83119c9020698d8cc6801f011c0b2800f1bce32ac6538d1504a208f4484400f808e0204007818100460fac6f28dc3088e01240b28d110aa205846978111017a3742088c0250046327464c8ecd08da1f343e887d30fb2381c3f38e312636388c8938d51000a010401f814d2052132406884ed022220da0b0c447193e326c08d81ad02c2059c0d741dda41e3bda0c0c24d1bca370c22381651a2215440c08dd109a2313c0ee8d2f004a01d43e687d91c46449c002813f0a5a122c01280750fa21f9c64f8c9b08de03447f580d71bbe042c2b782d705b23f348658d8c83bb093422381651a22327c64d80770f9a1f64893813f00a206be6bf8dde830309340b28d111bca01dc3e687d10fb21f9c7118001000a0604697846d01ae034416c810b1b1a00d415f8dde830337940b28d11049a01dc3e687d91c460014703804904ca00cc08d8e5b1aa205f62648157a086093403b87d31c621f5476d846b09da0d8c7e28064801f02040238165001e344c329809b84a22aca007c0470102055c04d800e817b305c05e801e81ab00cc08d944881370fac04d82510aa201dc3ea87d10a66226c98d87e71ca206042238dd31aa6134462780d4801f055c04d82510aa201dc3ea85331db6226c007865304ca45c462d826d0545003e03b87d11ca21f9c2238dd309a2313c0078d5301ab035469880bb004a11bc92e8de101a2363c0858155806a0afa06acca30092111c4828de1019307bc282400f888e13446278ca300460124482855102ba396ca0c8f4b23ae3c94698800f01920d0c01280d507761e5c1858ef509fe363c16b92b918363dba06ad4190172396c698815d0046154491781af021603547e580ce8137111c0b2817d1a26026c01183eb0ca605945fe8c0104a21544283818300ee1f543e687d10fa614cc70387e722e2385437f87090e021ef43e081dd19f613240f08cf9004a11b405d9159205245cc06b80d1073a0c84251810d02aa11543fe8823108615cc16d41e1823606b45318b010a4e0cb20eec4e31cb6457488a847c82fb026c01183eb04a2154403b87d50a66226c98d817d030345c48e88c5a82fb094403b87d10fce026c01183eb0aa2354c264817d22da34c20becca30092111c482811b035a05840b38d7f1bc1026e128870b00ee1f543e985331c623c9c0be809b1aa505f612880770faa14cc7938ca30fa638c43858049088e24142a884dd02ba396c8ae8c4f0a6234c4245846d0d5a13b4993841d0c163bdc2b7815f8b4e0c8c3c8832482af03cc0b28d08826b352472d8d2681e7094403b80c58faa1f3476d889b0fb237146378c730349020604080c38186370a040c081008e031442f80470aa216cc6498dcf109a4b0c0798161006a0782062c1651b822f843a785510b6611346388dbd109a0ad496181610bda32dc7c781808103011c3a785510102217c06283eb11d6400472092210e4a16646ef825108d63fac2b790cb263d0316023808110be377c011824d008e2f8403b87d31c621c2c040885f1a9e026e2648f6a8103370c5f0825101020fac80086ff1a92132403b87d31c6213ac276846d1a4e046c52f408184a22f84011870b1a9201dc26480810595011e0578dff008e026c66d409fa096102204dc09f008e02bc5f68cf317e22f340268ceb17da026c04e8ce4813733a429c846b19e23304036809b198611ec062925b19aa27c46638cc319d214e423584c308822fc45f681330046493c16c886d10e2218441687e70c4e0e6400140c599e233041328bf117da496c66a80c502661282062c023048e2d7a04dc11b006633a45f88ce52892088404d817d198d027e0238cec813b010c05490d525f9026e08d803327963d640ad815717a5011e057804d008e026c6d28c5518b2367404e8d9b179a10dc09a409d898614e47f688fa813702bc04f809d01363774645856a8137) (q (ReplayFast.packedGroup 6 0x27c0268ca303be186c8758d5283b7186c35d8b5e813f4e6c011406b80d63662043c265004609340cf881b10323ee43ec81db00e901ae000800b001a01ac4488023078e13442a78fbd02ca013404f8cc11a26093432a80770faa179c76d883f08ce0a8c37f825b1cd23404043821d1a4d021e2a7811b010d027e000800b001a01ac4488023078e3ef404f865504ca08a4672419f878e2be4151824d19a9027e0268dc480d7027c672800b000200340b2809f032a05740cf908700d5067e72d819599ca44246de87d31c6235240b0c4c908d61514274409f9bfe002a040c4c9010233aa005ce370016368400081e100160654690846f02c2336c0148da118b2315400081e31b3607bc12b8d79033e00d46a180bb1b3e08b47a28ef305ae15bc04f41ef8016336c0ca8d2108de367c0f78d79045a00d41c341ef9a4211bc66d89b51fd5078e23892311af200d438181e30bf207bc2b78ef3045a367a0f7d1b5186d078e3818ed111b21f4c20e935c832b002c66d8da1000205840f0800b023600cc9fb8da10002078c9d88195006605f46cf8d79057e36620cacc5918aa095c0ca8d7883c736843b18d9b0e0611ac2a28b1116022bc47268d6082c3002c66d8da10002008c3a0870502c2078632880c38186367a0b0ccdb0052367c77285d70187368c04dc85f1b3102362358b7c801738dc000800b011a030c749408d801633bc0148c9f193600040468d2f08de026c01180d10492363401a81bb02c2067c6a880bb00e621643e8856f25390586697846f02c1034623793f71a2200a403b8feb0faa1f343e88edb0fb21f9c6e18ddf10be37941328e2305420014020821701ad026e9fb8d11078e08a413283c0811b002c019811b19de011e9fb8d111b86377c15f885f289236346f282092429002e005809b008d002e000800b013602340688cc317e22fb40f08cd5006a06ec67288d3033e040467682bf045a14147f981e3084210ac21681a3269a14020cfc4d7261a0d3c9d391b90e6217bc0cf880c83c311bc32b8deb19da175c67881d590be3392068c65708f6330c2378af0811b026c00080330236002c06893b117e22fb40428657032a071c66a8ced19ca512442f820919e2023400382b281a3046c0198bf117da195c3b18ce90e0611ac2a280d1198e1324273887510e214cc7288d0719aa40642f8856f267a33c20d7c7cd0fb21f5444d8edb035d06963e687d90faa226c76d8c0d1822069414b41b784a201dc3e88e5125c2341a0d7cc4518924aac0d28d8e82fb01dc3e88e510faa202c0198d0708ca07520abc251190a320403b8dcf0faa1f3476d889b0fb206946e9814d90be36f204dc0010cae026a068ce5b01820d4c76b855521321cd45e2400b8002195c011824f0e0a002c67680d119d63394024885f088e1044678859b088a09942eb92292599034632b8ced19ca217c67892cd0e8630aa043cb1114c60344573400b8002008c382824f078e195c03b87d50f9a1f442998edb107e381c306860905460a941bc837d0ac210742ed9189063e098412e806d0052029c109880f106a06dc1a380bb0252021c00540d18f4e2c0425d8b0e814f1c1412783c70cae08a4053807704ba1f5476d883f054a1a7c1be404780fa330200fc1cb1f09003e1f183d70635000671b8047001e00046d2855118b231546cc84471b3e14140688ef68003011c000800f003e04d67b88ce4803f011c0008cf3001e007c394855107d62fb4672844719da141477b848b0b4e237a00fc02319d215442358ce5003e330c23d8aed096e33b4579925b0eb6335416c8aca803f111c024855117e22fb4019811b19da1414a2488a71dee122c2438ed30b7e07cc39082448003003c0238001003e03267b88dc6803f224421b87271b6e1194011824d1fd615bc1634001801e01342f9804702ca00041ae801f1a2a37a46ea931b1aaa13242229109283a1f343e985df0fb2381c7188e23224e00140a69043068a11ac41d885909da230c1d4401f803e00040078729026a34a423780c8826b1ca423580c9a82e216200fc0470002003c394855107d61ef40268165023606b409f85270a52141488487cd0fb237148938d088003003c026804702ca008c126801f1a2a37a46ea80770f9a1f443ec87e71c46000400280c91a6611b406b82d91bc6496c6c840c9809a37a40b28d15049a01dc3e687d91c46001401e8e0704ca00cc08d8e5b02fa355200fc047001e007c2a8802302ca01ac0248447120a03245ff8ef7081e343c068c48b090e168409a40c9808e0134064847b049a099403b87cd0fa21f643f38e23000200140688d2908de035c6e7925b05ed0346023804d08d6055c068815f888e15440b28ef7097250ec5c184c1189e483a0abc46b0092111c4828551181e3fac696856f0a0a3bdc54d848b090e04d62d38eeb051a237a064c049088e24142a8824d1946374c0648d311d3e354c6f0856f09ba05748ae8ef7189e14c4245815e80d7008c126804d1a4e009476887cd0fa21f643f38dc11b8a36f42368d091c46001492d80d705b2360a00fc0470046003c08d8033019a013400f8049088e241408d8033049a01340b2802900ea1f343ec806b019204d46418d0b224e04fc0288dcf0a0a51246bf8ef7090e1d4c1ef85a10b7e1aba09ac24d00d600a403a87d5009a03243e98e310f9a) (ReplayFast.packedGroup 6 0x449a007d09908b203aa005ce370002002c3b1808100fe003c03e80a9008605947f6801f19862fc46748ceb0f16130c108925b0bce33542288023160a3824030801104860d0c1a78e97198d007e026807f24b602a40b2809d0ec6044c3b18ed70aaa37145098a4d04921d0c6c4400f8002002c3b18081013e496c0078001003e002a04fc00f1982002c674809f009a33c41328cd517d62fbc000864f0a8a11ac071835d19ca04e466380a719d6111c2828ef7090a166c0f740e3809a33c4132816119d1029e0fb909e813f000400fc7630102075433b400f8002002c3b18081014e496c053804d00520004327800f1ba6342c6c3823f1b7a480410487cd0fa203543ec87e71ca202346948e23003e1022007c0a7009a002c007824d0492008c2a2846b1b0604e48848d3f0fa6132487e400f814e013400580770fa638c40078d090a8a11ac04f8139205a33ea007c0770fa638c4053800100161d8c040807f0c9e04cc0ab80e301aa11ec0468feb0ade142c08a84470a0a3bdc24585bb0b4e003c5b08b510efa1e2427741158ec6155476b8b5c81c7012403b87d51db61f3432782090b7a0a849aa8115090e122c071415780ee1f4c718854508d6027a099c04d1b0637140a8819504ca36fc98d81328273421c47e83f302b610ac0ee4115809a096c13283f301b90316132819e814f00040058763010219dc42f8dbd0002002c3b180810cee217c6e180010c9e002c3b180810cee031442f8d0904a200a43818ee500ea1f4c718841d027239cc2b78d272032029c01140c58002002c3b180810cee217c6de806b0002002c3b180810cee217c3278dc30e060b7473940818cf6013433c400d8faa0e2c3e6400b800201fc006800b00fa02743358dc680170034000864f001633cc6748cc10cd61994235806d19de33c42eb84451bd6335401a822d018a093c0dd802323a6079c661856f186e213c41690c101010316000866b19de199467280010c9e33a42358cf10bae37ac66a822d006a0afc08d8cc3142a0452005c00d001608b4062824d00460cac04680351de603ce2b78858818b002c006925b018a37440ab8d0a818b00340058035045a00a403b87d11ca211ac50a8408810f342403cc0c51b85002e006800100160924035866b1b21002e000800d03da193c005866b00f237546558d151bd236442228265242a11ac03b8feb041a082c3ea87cd0fa615d476d889b0fb238c41518e23224e00fc1cb8833119e221c2ce86350c722bac2ef86c68017000432780870016023403b804701a3034469740478fa2394468381af1a01002e0fd80010c9e00cc08d80f32892383477b846b008e111c00540f39a1203cc023408783f6000433b80290c9e01d43e98e31010e0234356924f03023762043c0010c9e00cc08d808683f737446e98d0b1b0e07ce2bd8ae083db217c3328dc6801b00340f0c0a902ca057e03e804d1b8244e48c893ff1c8e09dc83d400d99da0004006867502be07840f6824d0046370473488d32396271c080920f26a907b60f0808d001a057c01a80010cea3fac2b783d083c300340af80010cea046c01a81d90551057ea16800103c2023423d8dc11b9e378403b87d10fce1f343ec80010cf200a41588d0f1a5a375c711826502be43a20f0c64f285a046c0198dc1009203b603b87d51db6019410482a11a1e09946f0400d80520004026867b001a37040248ddf04a203b40468d0f02ae46dc1dc87d10fa61f9c7188dd71a5a2f846a780bb01df45ac98340ed801a3704000804d0cf6193c08d8449009200d402690051dee019410480770faa3b6c15283bb1b9e07841738ead052603b439286b50aa203ba0f0c023010f01dc3e98e310faa14cc02386ad080e4bfa006c04d1b8201ac006808d057a3faa035c1c704923632006c11b006611240248001009a19ec472900500ca3bdc11b90a5067a0cbc00685510525003607786bb01d9002e0e381ed1fd615ec6c4400180d6002c000800d088e10040058dff0002021c0058d9b0a8a11ac66d8859221215bc3e98e311b5a13ba084c53f067d021e035800b000200342238401001637fc0058001001a042404341dba4b633b2084c00b02ca00d4000806b0092111c482876302123f041169077180d0426026876306d61d8c8ab8e6917ae06ec0e483b303ce04241b884d9094904ce01183c70451021e00081e100d6002c006844702ca14140438d0119820924685846b0caa3fac2b781da810f01ac000800b03c2021c66a8655001a111c77b859b19d211ac2a28beb17de2fb41328505090a0124482816106ba04cc66381ef84ca01b422284c9105e177c2ee802f09d221d4436887111361f647038e510c72388c20480050afa410c42e867f0dd50586011809f1e662be2043c1e104ca1114035800100160134006816502c2111c77b85a70b3614142458655009224143b1808703de320c6c3800f049248045aa87d51682226c907863906020edc3b88b771c3e2dd20f7c1e100d6002c000800d088e3bdc2cd86550a8a11ac0148265088a44243ea87d10fa6226c7288e310c6a102420e856f1b5a139a0b0cced1a1e19540438dcf263644243e98e3102c2353a0f0c1e1001601340f1d25b1bc10786005804d00d600040068d8f1bfe012422389050802013467892010fa638c46f082491ba615142358feb0ade))) (q (ReplayFast.packedGroup 6 0xbf2005c0352572017a000c04b02ca02a4000807f013e002c6cc404b9c6e002c000805b0096021c04e80c9009a31640b0409d8016016c043804b1b3611ac000866b1b4a15140268cdb1b32026c09c8d42813713248b291088097021c02d800b01363664000885f009619da04dc00b1b36368466d808700b63664235885f013635e411680d502221e0c690409b805246a46d040878016000402d80870cd636940118cdb1b32026c6cd804d1b4600043358da524b63dc46ce874305e5026e383846b0a8a4a2c27740878016336c005800100b6021c04d8676810f00a40058da10e8201d43ea85330002008c0438d9b0c9e19942a98da30bae181c2b789b51af200d41168f6f1b320afc06a92f6810f00a4327870b00ea3b943e9841d2755016e0058d9e808f13340a784308017016c0058fbd008e000404e925b014e19dc043804b19c9021e0058001008e027492d80a70cee154c1168035010e234c15f80d502324bdc03c85b50d0d021e02d8086814f027402d800b1f7a075204ec00b0266016e02d804700fa02a40b2925b02bd01e60248ef726aa1a647ec406b849a008a02dc0470016000403c806b00b622b403c405b80f2011c005800100b601ae035925b0cee012c000803500d64f9c15f81a3045a035497b8f4480d701fc04086750aa601aa02dc0790092011c005800100fe193c026885f08920204482855300b63c7c60b83eb0e5617c46bd82ef1dbd016e42f804d1bbe016c03b87cd1c0e154c0248449120a217c2f688d3017206ec01a809d014e046c05f80db0ade353c2ec92c3109a3d7495c8efb026209e41728496814f040415a8660813b217c5f0822280f3342400080470016370492d809d0cee08b40dd803500f209340f380230ade305c232885880f302740238dc124b601e403b409d808e002c6e08fbd000202742f6925b045a00d403f824d04a2399c7a28023193e09f413c82e103ad027600080471b8219942f6822d037600d404e8f1f1f2218fc7a286231b8e23841c18b24813b01dc3ea8edb00023704332864f0046027412d85651b8d02760238dc124b6370c02385ed1df60d0c01180770faa20fc0008dc10cca0e046e3406b886e179c734872704e2271c142858d0b0a0c5c771850080b717b40268553037600d412682511cce008c64f827d04f2364c1f58e09092e06b2025c55307c2305c1f5872b0a0a3bdc22b838d072216ec2d086c31ce21eea023c00b000201fc02380a90086059476e821100b6435489c809d089609dc040867506c2012c70485530e4e13541f8806a80b7016c043c0e7001501ae3b087bb067a019a02dc087008e084405481650016000403f805b21aa44e404e844b1c8e09dc0408f19009604fc2a9806b07e2008c876824d2661016e0438047042202a4005800100fe029c02d90790b862c140338c751c11016e0238087014e0004011824d00fe19ac63a81651b7e02a40218edd1b8a044c06880dd0242046402d40dd82ca0004011824d001636fc01480a90c9e019c7098209046a16f497c812d00ea1f543e68edb1a924c4c6e383c70e860a7c3188baa81a30004335816501a24cbc05480431dba059433581131fda084403f8b05163a382409f8159184a407c60940d182ca02a40008067046a171c09681b121c22972053c1e1008d021e9fb804680d701240764047814e002c00080e3008e021c03540c580ce50cc4f040879f7a19ac6798cc119e209943278ce51ee203246758023033e20644308863021101ae7de8cf119aa0004327867700d633bc2a9827308de12ac2598cc3023629ba023c00101c6002c05380470cd6193c0438f710192008c0be80c5049a33e46898d011a2a343403b846f078e14fc3a187d50fa221a43f3878f097a16a2064c73320f2170c2c385b501aa4d5477b8e61148903167b8866b1f7a193c011817d049a01dc3ea8edb019236440628d8e8193008c12680770fa21f9c3e687d90faa3b6c01480c904ca388c0cf8005033234ca064c023049a01dc3e887e70faa20fc40587cd005234c406e8ddb069637a423782d909ae14fc25e83c71fd61adc8c48ef506c209fc56986ff121629144608ac8810f342400080e30016029c023866b010e008c4488161194a323c65681511895021e00080e30016029c023866b0c9e360c0ad80c9081609946e240479f7a01ac00086770c9e01dc3ea8533010e011c08a8d111a2634042eb9272808f3ef403580770c9e0d741f08c171dee11942de804701aa034208ac0491f7a01ac03b80010cee154c03f8023022a111c2688f090302103c62781af091635fc0ca41158f9a381c000817d022a06540d741159f7a34bc6ec811502ad06563e88e5124ba06920bec0490066046c45380d5211e16f41bb9354810f021c03b41619122114c115415b88a60d8426b82ed1b7d055e8448d5081c7029c00580010c9e020433a80e302673ef467640e38e4e154c21b8bdf1b8201247b880ed01c6008a076c4370e4e154c83c8bf7182e0fac3408a7d09a60e4423f888f01be00cc01040e3849a038c019811b01d9038e1268816814f002c053800110be02042a9804d1f7a193c0718dde822b0cec6ec40e380d64c7c06d8cec814f002c0268dc31f7a339405381b71b05029e7de804d00d6046c0be8d8280d7071c0358cee813f02740af406184a2003403a401f9c16) (q (ReplayFast.packedGroup 6 0x13043288d7503f635b483788111a7506de00081a9202a01e20d4cd6f00f200040acc0b506ad04860d4802280f3048427180b100f20abc113800104ca1c6c6198c2f1a3601846b8820f08de3fac3ea8d650ade179c7b88edb20f20be413080551ae901e609084e301620a1c07080791a36304c05a81590cda085c6934159836634ba03cc28701c2048412284370cda01e46b2803982b23dc401c8d7480f319b41198625016a4ddc70d9433056e01e40db4245848a0a1c070812109c602c413f92611ae109fe13f828b8366370a13fc04902ae031413ec023019f094c11980b500ce042c7689021019d091668f812109c602c413e84e30162009413f828701c208cc6258d5b08de019c6c1810b00f234fc1228f711b1109fe05a8d5a84fb356c13cc1b31b1906a62658d90824304840008d6e824304840d4860109c602c413b8d6e835304846c584e3016209f426b827f0046094c5528d2c8243362c13c827d1ade1ccc05a83e7112244dc14581a9024213cc73a860e85173b0c73a907884fb138c05882771a3a49846bb42799b16138c05880270046353c6968fc308de0b643e887e70dad09de0d98dde84eb096403a427393ea0392137cd1f00f634fa0f4cd791a42043c23782d903d2497212ed25d1cc60ca2120c1491a9907a6731800282bf05046a44135821e057a072c0e519d104ce153831a81f3179c1b08d8120d5039605980e501f233b40c180b727ce339207cccd50306336c05b8ced198204d4099912702261f7c6778803086e33940248f711fc233ac08585412646064467983c501f2008a09accd51986043c6608cdb04ca1114312846f00f609b46638cef022a008c16c80030fc61f64a33813519d503960728ced02c70754672407b82820ca403d808e81cb02cc6768cc104ba0392099c13f028204ca072c163006633541198bed17e2060c1378ce5009251244538119022e0c6c1ea926d069209a40e1824103d20e349b384270866039438f84fd21ca156a137c03304662fb45f88ce50092512445381190216045c18d826f04e30d5490e426f99de008c12a8bed17e2331c0a0826f1a0e12ac932818b19d620040fd8ebb0cd233ca137cbed17e2215c42785331cd619a467581fb19e5058e0b1825d8cda10dc0ac8cf3026a00e20b1ccc319aa1114677857b24ba215c427885510161f643f48329198e058c0118eff26de476a0b1c25502c5002e024803511a62f5c73480bf075e07240d1800a813f234c5eb8355013d04ce78d8cc6816704cc058825d1ad636f400080b30d1d097667480b1826609746678d6523e602c46ae8d1b03ca11bc0188d5b04da3b546b8426d8ca609ca058c0b10d1d09860118d5d0c9e19ac6ba8af924b6356a12ecfbd026633045f68bf1000202d480a8cc319ca4f9c03c8cd5198e0974452802302c23dc4675425d97e22fb40008ce500f2331c05a93e719aa4054661846f005a01a40858cef24ba21543f490b2848b02ec8598f4f112904ce6e781331add08fe22384d1064d08f60249262844f00046ae41d983b24aca111c243208a00820d1c1bb08c63d120bdc17b034508868ef86a4843b19bc701421b84d251541d382ba842b085425f4119837e046210cc3dd04d20aea10bc68900f2004415b421380663fca108d2bd20c5083612491411a81082e02e94370221033e16c80290006033c20380091011081e0188c1c83f7111c20883ef081d07de6738c3f09f5075601a82bf26b208940dd8f4503aa07820f7d1db22823bfc13385b116ae22ba0f6d26d091a45da0f2c031057e08b40dd8f4706ea0786198848c823710e45ef41198b4e099c10340c587ce08cc05a811a80f301a408c8233016a031403c927b0b4e3fd20eec25508e2036a0b1c10f02c50406238810083af11b49e741d5844a00d41ba8f4482cf089401a934b21f63d1208dc2b9268e3fd200ac0b507ce50e408d8167002a23120e3c1410315005600a835a836f135c38b41b184d232d20a9c1530aa906be9478d9304e906b62c990a320a105d60ba827b2015068e0d18b3e834b147c40641a396662d4a0d0c3c50451007e8848141003d067e5eb8e6906c20ebc83941998cda02b20a9c1530e5219bc32c930e832b13e467341818cda01520bec43702b105be1a89019158649d20b2cbd30721058605d802b05b222543fb87e720c1057e16c8a6882b719b430141598e4e19bc94641578da206820a9d05318ca1ca41c6415182de42847884017869e179c47e9087048610ac22e801721ad021e12c8086829f4a9487c90b2827319b41138c070eb64fea098d1b90866450a07cc5e701f104b61a780c1249a31047b4411da6e213742e04115a2ae179c1f9834f0486006c0df81c3050a4a641898301076a3c7487784250e5e47fc3104113a2023af4893411185ce19f438a4109837628b41604101817600b426487ad186e31fc0c28e6480bb00c4173811d2812079400d805d01d103b61738d591cb2204461490350635039e040855904dd038ea20847a81bb194c79382651126207c7ca40db8e1603462bd8d0701a2215c20e928081ab1d8c33280ae81a3454c68340c9888e3eba04ec53d013902a601f8005077a48943fe815309921bbc82140a7874e0eac7d1409f83762f5c01a835900263a9495c8ef2813b05247629466810f314420e82ca80b741dc52e404b801a) (ReplayFast.packedGroup 6 0xc7c1b3801c8273377c6a79129263e095c3e98feb100612cc25581c681eb00bc0148039088a04e40ae814101ea05620aecd5124c2345a0adc46f1fd505660ab802f00520a1c0708039088a0504933910921561f543e680050a66381c87981291a5e34ac20e82570af607ec30386511a6504e66ef8d4f04ba34b2090cdc1046604846e184370bce05f433681eb116e187430f8dc70ef6008c2b78eb90f4e094c1e48feb096629aa090d12904ae15ec3e98feb100612cc23784ab1a4e071c6a48f1b027e062a05dc02f0072312c6c58d830092048468f846f017621646c6856f026f22140ad41218466014c0248c4b050e038401988a72892042c08b831b024209c469f412198960a1c070814124ce44246c487d303f6200c9ed8d908177312c14380e1005e00e476690f30f9a02e400280bb0fb242c469f8d89228207ec09040f7a7162ad43074039805e01c40428017007e35bc0ea8d64805f00e4634802e807333b40b1802fa4a603dc042801701ca33542a3846b005e00e4677866d006608cc5f8828701c2179c0f58ce501130124a2488a7022e056201cc4450bae341c01c809f10aa13046638e31279e450c011402f99aa00bc04280e508d6138c00b8547007e1114661847b021e022467781370cda08cc27181390ade4c3c2e9861b0aba3ae453b4139820210243d68cc7109e13041f987d926de3c7209bc02305b229848f78aca8113330c087846b0a8e2fac5f7857b1a0e057404484e510aa33cc16b8e3107d213bc37f839081ef494c676409f98ee4a92044c5d70ca21c0c890887510e214cc3f386670c0a0734001403f807e0002023d1ab15d500fe01f8183010a07fc03881ad002d00fe0448183010a07fc0388017036200fc734826904ce2f5c09b8047069e02d492d828701c200d41128dc11b2601244698fe51fa603dc97640479cd2096c5eb8343050e0384927886d0fb2381c09c8dc1008e325c04f8d4e826f39a4134828701c2323c05a8225026d07fe0008089030602141d081db002d06c60008183010a02cc038801703623fda044c00124a6060c0428017007e01b400080b503fe33ac0598cef0a7211ac2eb8af50e061c2c6798023011233b20ffc001036209da0f3c5d7252505be0b78583203100fe0c180851c6e00fa0f2c28903cd04269298108822b472c08a41a38076068a0d3c1a703c9036e12a80da82b7455c0ad40d5809a0352023c443008d07ce2648e9683e3101430841b7861a0e9208cc543036d014e0298118808b0a1c02241eb837e428a0f3c1f106e506de32a878c83530b5417f415388e20bea01fc1a902a6005c01f81b1800206cc9ac925b1b8500fe0708017007e06b63898000807f000405a8dc1088e0124482803e82a706a40a940ef8bae11ac222806d099202ec0ff882d0fda21b407741a9850e00020a9c0e1002e33942238049120a000405a823d007f3f4c01a803f02cd04360f3905703d503166978d21181a304403040a99a5a42bc6eb403f83621c6201cc44500da175c08640178072005c0628d5b186630bc6b58ccf004e054c6ae80b704ca092490087d50f9a1f4c76d880b0fb2381c7188e23224e001c020803f1aca00cc7f9820908d6485414e81cf0caa0e5c18e880710920f3c57580a882a7031400b81531ade19b46188c35006608cc6b280492892229c08b811902b3086c18d4153818a00e46678d6b1ab646cc6b84133990232146cd80611ba100561f38033016a00540a990ec821b216c68340d7816a08cc3368dfb09e9031600b8069800240540ac4017802e356c66780691aba02dc048c24913bd01a600b8ccf007235ac68d8d5b088a01a42368d6f012219b476688590fa615bc718930f108e15146ba4091802e00e46ad8ccf1ad6346c23692311ae101a668d8d6b08da333c0138c2f1866008c0d4825305b21f543e687d1279a202c41f87d90fce35b435b80b10dae035c0868d3b0172001426e813b1e220d0c09f837b1dea024438383d2802f00040998017050e038403480b5182606cc1088d2e80d30a1c0708133002e00e40d681b708da02d4034866d114a008c23d825305b208c49ba8b4680d301a40d98c9f018901a623681a90fa21f9c03480b0836f00e400b8133050e03840d681b703bb229413e41b7836637420d6cc4b016a084413c4133802e00e4000813301c905762eb80230162095416c870b0fd61f9c299883f10e2182c1be837b09da15e42b9839309921314263867f068d04ce661846d19aa02d40998cef114a008c23d82d902b901a6085806882bb19b41189375159504ce5f68bf1018a330c0ee8022802f000401c8625050e038467682af1b1609dc6e7815d272e179c6968c971b8232d400b81330022353c6f18243099215141a18e9682bb34b423680230352094c16c87d50fa24f34405883f0fce375c35b86d701ae08246a780b902ba137409e80b5068608741bd87071bc504ce9cb85e7016a0f9c337821d261e1ca4117821f035a489c72e87b9071204cc82941a99f86008a058c5a9004501e661e8c3b1aee01846af403980f2138c05881a9036e356c01c8d5d03e6083c6b887cd1aca3dc43ec8d6d224e04fc78d82de807330c461a84e30162359402480330466229ca24811702320c6c10b8d71086e19b401c4217986230d4222806d0bae095c2bd91290faa1f34299882d0c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x370c6ec80c91bbd0186042806100e2060403080db013e0314046826d0162361a062c09f00c2036c6418c870162361c0898141029236f46e781271a9502c66e781a71b79027e03080db0bae11142a3846b013e09b4058847b01b611ac13684450a8e175c04f80dd00c2194c1328007007e18940428023018a2ee468b8129028a2e1433a81a71a9104a6087846b14f219d40aa8d48818b09942228bb904dd02c606e8085004602c40888ad7021102c65dc8d3e80c3036c32985d704ca1114042806109c6039401481ab15c209446fe81a11dca02c43ea857703ce316c76d8e6f0dce4a6c4414061800e021403080c502520392062c06101b60994003803f0c4a02140628ab91986043c0ac40c581b6001c014815d01890186003808500c20394014813280c3001c01f8ab90bae036c222854708d6037404f802302c2331c60f8c23005201820b0c9eb272a155a06dc0071b4205844fa80db02c2001c10285d7088a366c2a3809f1a8605bc6cf81a71b3105be00381e90785036e0b08071010a06040b0816f0bae001c62a844518b2366c2a3846b013e350c78984dd02e205ac0c48d7901b60f0a0c4c0c101c64ad447888e906363eec0dc846282df01c4042816f0303138c139416f8bae001c222806d1b3a366c2358f0282c70db410a4161800e00fc55c8cdb1b420584690846f21e648c46cc80b911a635e20b0c0071b4205846cd803f0c4a00cc0b18d991b3e36849f384471dee3fcc93b8d790b7e26d412b8feb0962293a0b1c03318b231540428d9d24ce350c0608f41243a3c6c1aa8b571b3e1fe47dd9031211d05868d98d9f1af24f9c6cc415d804a3b343e687d10fb21f9c0adc6951c450566271846d08f628840a289d882af043c8614145a7520a141888301024504a6694802502650486132824d017601dc01e8b7e81e7151c0a49467207a03cc3ef88031fad03ce222814904be519a05dc3c5049a08a403b87d50fa63b6c401829a8163383c44b40a982824a947be9126811f057c893408b810a155c0bc89ff007305041204011869e450c2198d250486004401c4053811e363201cc0c122864d941a9834f0866137c134873d249a090c18c8db2805f152c2a38dd4800f001c017803900a64d2a044c46b10b101ce7428274807301cc92d81d51b8636f40ea8035044a3d1416b934b0ade06ec14380e1005e00e401f862518ea00a40458023011209d442c8dc70fa611bc25584b30ce208644018d270666071c7dd86a51a91022e0dd828701c2089401a816f1b2607b2044c25910824f82039c035044a3d140dd802f00e200fc0428dc1009242e40d181e080a711ac079400781520a1c0708007005e00e422282330242009c04580b1006602242a380730f9a1f4c3ec8e0710063c8c05d804902ae014ca2488a70216045c0c58193063605241dd8269025235440648dd8825319b415d40bb804e01cc3e98e310a8e11ac6e1885909de19b46d74089806608cc14380e11ba2321c2f3866d03d602246de40b1804e01cc3e687d30fb2381c71880b10a8e3c8c05d808f0cda11ac1ec8858817735440948d168163009c03987d10fce11ec694810f08de216400181cd03962cc2045c007005e02a409080b123660334017803922521f44728828701c2001c2228c871a0e12cc6de84ab011602ec093c0c91b9902c601791290fa239448d992ac811f009c6e880730fa6200c3e887e70a8e34bc087846d1ee645cc0c580b10172130441e408ba2521f343ec81450fa6200c70387d51016095c0138c81190a352c0a0808b1b72071c0478189000a152c168812703a2073c2bc888082430a1c070802f0072312c6c3854708d644246c1903d01361f4c6c48d3f1c62032468f81211b1a04a633688468243151c1578d1f00e611b48b387d10fa6130407ac7e7100638c407a40a9800e00bc01c84450c4a362c6e7802700e61f343e987d91c0e38c47918d4f1b8246cc92780491bbe375c0548447044102a60138dcf00e61f4c40187d10fce151c69680a9021e11b426e818b0a4a02c207ac547021e075c7b9818b004602e441e40bb8072052401784450bae44a412b857b0faa1f347f585330fb2218424c808f0c0e18bc28c4007807200bc143803f010a189407080bb0242001c21b85e702fa3dc40f5855b01ea04a426b8f1b16ae20449b587f91df22972094c88d0cda01546aa92671bb903d60be80f5025234b40c08d3281eb05f4446866d270201540118d331aaa05846ee40078c4a00bc01c80bb02420214014828701c200fc222800709ae03d47a08f1b004604fc4088253215600f40ab8159046600cc06487f9289105666ef83ff263e2ac207ac02f007202ec00381290c4a048400e80f51a5d04a608790f3059e02e48a0802281eb00bc14380e10072175c89482570af61f543e98feb0a66200c259846f0956181c6098651009234cc0fd818b029234aa00ecddf1a5a4c7c12b815a800f189401780390176048414380e101ea04e40038d51184a012411980330bae44a412b857b28921f543e98feb021614cc40184ab0c0e19446aa81fb218a3532003c0cd005e00a414380e109c600e4222814124ce442485587d50f9a1f4c003803d000a14cc4058e071006055c0948127083a133c00e8dd9046600cc0fd94491bce042c2a581c6803b00a412b857b0c16181c0e881d30ca2) (ReplayFast.packedGroup 6 0x15042a38dcc800f1f4407a87d28007007c001800b0062012c42f8dc310be11bc0878dbd000e151c020404b8062000c0058ddf08de043c6e7854705a6353c020c3c3007f0f1494f4031800600c45a780038006007e00f8d2c8007002c1438085021e11bc01f885f016e02f476688591b8648c43e8856f25561f9c11688b50f62000a01fc46f017a43cc42c80b91b82377c469931e807737946988d8f04ba354a005c0050016368c07e800ba4a6002a016c85f1a91002e005802d000a33c2016c00b0179007620b88b11a61002e002800b0781003669890ff1aa5002e005800501863cb40028de103aa3712005c00d001600749559129246204e43e984ab0966217c40181c71a9100760028d8f1aa644a491881410fa612ac2599160801b001400692ab24620074237801f90be349a006cd3124c2363a005c00b000a0214006800b00524aac91884ab0966005c78d813f00e63d040114017829a373a006c0e1194a363c6e992311e36135c6f08dc508ca204495f80c902fd002e002846b24624aac6c740078a8e349c4258d48800b0214312803f000e001401680b300e2005c005800d003e00d410787cd0fb2388c01e85e71cd206ec532814500c9002e0028085005a02cc0388017000e00fc00680710c4a02146188c35016e002c6b2400d800a021401680b3000e00fc6ae8c33185e35c4006820e805b01040188ed5008200ec2718005000e00fc3128d5d0096346c6b8846d0ca611ec01680ef1a762ee401189b316be19d40d38d64809700fc00380050076357468d8d711ab611b41364041800a021400b803b000e00fc31281bb0082179c73491c514ca28b40a28285062e0c0c01a91768083001401d8007007e346c6678d5d186630bc0258d70807700eca10803f000a30d4618803b006e007c00384450c4a01b40428d7108d609b46ad81090046209426484c31a7635b4058927c8077001404280170076001c01f8625037601045eb8e69145a30d405b83af03924a147dd81a3050101060028085002e007c01f844500da010469d84c900a6334c4128ccb256608b4668405388d600ec00f8005000e00fc222871b005250747f585d70ade01e46b4822d06ea3dba020c1bb007603043a5803d0082234c66640418e363bf4711401f800a001c01f8d5c800b007c047826500c601042228053000a01c404e40539a9601ec694401f800a01c404e8053011e09940318041000e00fc3128085022a11ec694808d0046043c4638d87048e2cf40a28a6c800b023c0318041010a039400f80051a2e023c031808501ca001402080530bce34a421b91090f9a349c3ec925528ce34aa04ec063010a09ca047c063010a023c07280070745023e01480630082014c0038d211b3611bc0ab809e80c7018c2f1805280c7001c02084e308f611ac01f808500c302dc4f3404180a65084029808f22ae018c03080850082039400f8007007e02dc6a58c25270241e4019864f013a34fc1a88ac3239102761328e3d04123fcc6a4408f80c60184042804101ca001c01f801f04ca021405b8023006644241e2824d0faa3b6c6a4829d04123fca031c053000e18940428063010a01040728061000e00fc1328085016e008c1e2824d22121f543e68edb0fb20a748938209027e3c6c1098dbc80c7179c1a783f303fa421a020c063008201842a3846b0152138c0298bf117da331c01980c11882339402486a5011703048a183f3210e06fc06d406380c2151c23580a909c6014c003803f22124f5c42c87cd0fa61bfc2b787d91c62449c7c0813f09823964711803d010a02dc047808b1a9e111c77b803300c616f430d4041808201842a3846b0152331c2a3802300660482035d0d11f0101060668061018201041328007007e189404280b717e22fb40118033078a027467580b1143e029c1fa8335219901062358265005244243ea87cd0fa6216476d87d91c62388c8938f81008204fc260813d0686008c1e2824d1dea1a7c14e406180a6001c042806101ca01ac0628033018231040608c551e820d3c8a183f3210e317410080db915e003a035c08500c20394035800700a603166cd8d4324ce027e6ce8f711b3101ae042806101ca001c01191090fa6200c029803f016e366c78d813f1efe36646d28f710e4e3e6c1b7406188d6151c0038c5519b6316481e809b1b3e36746cc80c91a85014e02989f500c23744030806b23d6014c06d854701524b94035806101b6008c69783c50a8e00b496c88010ffe1f943ec815a80d701846e8805300c2036c003803f0a8e11ac054806b1aa20214692809f0c56008a04fcc9f006e09943128085013a376426e80b101c62af2035c0db0a8e11ac054805300c2001c01f8d511b1a2ee464f80851a4a00dc132862500461a1404e8dd901622a8a029c06101b6021402984e301ca01ac0028d2e80d7036c042805309c60394030809f00d6007c6a8406b9e3604fc89387db1f7201dc098806a813f036c042805309c6039400f80611aa23c6c060813f224e1f6c7dc8077041a01aa029c06101b6021404f805301ca34d4002d10921e61f34002941e80a7018404f91eb01b6151c05480c500a633bc01a806101b6057442c8d370ade4d0a062c06101b634640ae8cc880a7027c030805319dd02c6060943d050a0c542e7409f80c2036c6778c9f1936374400f80f31aa2)) (q (ReplayFast.packedGroup 6 0x1b4011403b80c647cc00280031bca002c01d8023049e010414380191a624ecc0878a5e80c700140018de5001600ec011824f050e021402dc0b713bd00ee001805b00c647cc0028bdb0075018e5dc805a808300140018ca3194a37940058287010a010401183c5049e019c6e9854705861c2c6ed806316b200fc698807100bf017c6a94071806e137405890e724fa0d64721851c807f151c087846d007d01b638593d719e1019e4fa80638016010401183c5050e021405b8005000637941278a108083000c0058287000a021401880410cee37a41e58e9300c628d2018c003000a374c0188d5310e634c403384c9028237942a3846b1f02378443880711ca2341c6c74067800a000c2a3800f19e100c600280031ba62ee400280031bca002c67882510062376c26e9395000e34c2020c72b00823bbc02dc003000a37940058287010a33c405b804584a2277a020c05b09c61d8c002800300160a1c0428ddb008a1504020806393ea02da02dc72b000a000c6f2800b050e021402d854d02363fa467880b708ca48c46c78de127ce371202dcf41000a000c6ed8d31000a22ec5dc8cf080971c2c23580d0805b0a1c1e2870b15522adc11d8aae802f151c007c46b0135000e025800300160a1c042805b001e02dc031885f1b86005c0338022802f217c00b8547005a05040368071822208b423292df254a042c8f6406d88d64154438945d1b05018e005800f00b6012c0018ddf00da008c0318dce80db377c0058287010a02dc10583ff1b164c7c54a4067802e151c02f8d4880c7151c6a7805f8dca21bc0de400f8142018c02d800f02be276a01cc11f0db208d417183e50681003e005804b00b6018c6e0843d0072000c14380851d66019c02f800f005e371c7488fb6801f11343a78665001e0c441da816d00da16fc322400f806605dc05f8117001e0f32031c03900b6012c42f80a100c5019e143802319760f144f24063887a373c2a389eb00be276c0a08d4e80bf113428d83cc8073002c14380850096007c02d80390aae05e44ff80b7000600cc02f8dc101aa371c1e58b291d56124c5968083163e1084213806307360ff459383ad240e0a2432685bd1635018e08f833914ce12a4597405f803e217c67b8033197e123c149845724422cac2588b2e80b7000c019804b00160a1c04280c100b6113426e805f1e263494408816b00c6019c038802f0aba3c240c48fcd00e6047c6718c41213203a469c8e8d07f6165c83b852b261205ea039c2871d2212440bd40719e2605ac26e8811089a0304019874f0cca0e7c21386430c922a1c10181891f9a047c36c90991ecd019e6928dc100c73c4c0b584dd1022113406080330092217c48286a5037e0c6c08f8ce321320cdc23c405f80b6012c319405b8096000c0058287010a155c02d805f003e018c6e383cb2256109472c82ad10222d5c8708e9114161fe45d08ba5095229ca031cd25018200cc06a8083084a3964156881116ae2b5c07187f91f761f0c032405f818200cc02486a500be396415688110276020c5ab80e30ff208e4213901280bf0124060803309be23fc007405b8096155c00180c100160a1c04280b700b600bc02f885f1b8e0f2c51983fb1d56310457e850d07f9017e14380e70102011432b8dde80b7012c21e800b050e021405b80030ec603540228dd71b8201fc2ab80850a8205244ff8b5700921a942248905018200cc14383cd1ebe06fc3e1800f141a065c457806280a703c467192388097000c8f980531b860214005804b00a6016c02f8287016e01c46e380bd0cae0f2c12881ab0faa3b6c152820900cd017e15a884d020a017a038c0850096016c02980030016042c08b805f02be01c42a58dc680e3371c1e5819110023ee40d58ce480bf21340bb83b507623cd202dc0530096002c1438085016e000c01980c11e3634940b58dc300e214dc2a5805f01d603a42af8e8d00b5017e78d84d11022030402f8dc680e3487478d80c100660a1c03880eb01d2157c83b88e10e6e371c06c919517d101c678d816b09a220440608287023e017c1fe807118ea1e52038c2870102378c1e586571469017e08f84d1089a00cc2a6855f056a3c247f484ff01e23be47dd872308c606e417840538096002c001885f1bbe0a1c04280b700a61134024890510be01c42a58de3056a122c03c8fe080a7113402489050066014c039805e80f314dc04282b5109a121c0bb8309076a0eac1d8807927fa12ac25b807b244248443d18fe90206008a03dc74f0f760654520407989a2113421385eb03ed01c60248287010a02dc0388fe080e713440608f1b102203a40fc816b17a501c642f8287010a02dc002811700a601c40408ced04a2378c32b8a1680e302143b1854d109a1d3c0bb8a4d07560ec45198a2f078a192a036c177076a0eac083406394460a3c5194053823e045c2268049120a217c268803301823c6c40886a51cf20c6c1c285ab25a2070414184870349012e001805300160a1c04280b709c60ba402585411b7d014e0058287010a02dc27180030092217c029804b0a82375a029cf1b243a2b7c5ab83b1062a045c0db8369046d012e04281790072002c00289ff0ab61d8c02280418ec6021401c817913fe1ebc3d487b50f3a280c50289fb140e1a841e283bf14f500c64108076800f009400382fc803f) (q (ReplayFast.packedGroup 6 0x5c687802f003e342c67f8547033233e200bc01f1a1611ec235802f016a279a00ac0cf1a1d004600b801f1982342c23580111a22342402480330e9648c40dd8d008023005c00f8cc1005e00540088d0b19822ffc6018023006e00cc0608bd7037639a41aa8013250a124201bc46b17fe300c68087f11a1a34240648d0e802b007c685846b005e2ffc6018e5b1a1a06b400a8d010fe2008a00bc01f1a1633040178cfb002e33e403c8cff0366344401b88a51a1d00de6608d0b19f633e403c8cff08f611ac0118d091a1e2aac9ac82531a01005e00f8cfb005e342c00b8cff0366344400f802f17fe300c06b8d0e805f00bc00f8d031a16344c235803719f200ec67d800119fe151c2f18d1100720f0a01dc079000233fa01bc01f1a1611ac0178d0317fe300c689800119fe151c01b8cfb284234441368d010072008c7ad842501d900e69e78eed1e4d00de00f8d09003e342c689802f000233fc2a3846b254a21d429984c900de340ca108d112202175c7938d0100d6008c687805d087e0444282858b215900be00f8037005e342201bc01f1a1633e4236847b00020182017c01f1a1633045ff8c0308d600a40008cff0a8e011c0078d0f1a1a032467d401f8156000401e801f150201f200fc07d003e35ac694810f19d2366c23d808d221221643e9856f1006373c8cb8dd516b6008c1e28066803f366c6748c871ba6320c01780430d4a00dc6e8801f0082008a00fc2510ca6010c35281251ad6320464283c5059a08a403b82630faa1f4c7bd81bb0a6620fc4018dcd003e361c70a881d0396051c0f24037805e010c35280330182321c641806319d2366c6b58c8700460f141268f7b003e013c6e7402f80fa010c6b58ce91a96366c6438dd322121f543e98edb100600dc01c802f1baa19540498dcd089e1ddc18782491b0d00e688487d5101600cc0218c871906179c1878b05030e361c1248dcf007206a401d8020806f33a46b58d9b190e008c1e2824d1b9e00dc027c0511b7900de6438c83003e00dc6de403d800200f403e4041837e04b201ec041009e00f46ae8a8100da336a027c041007a3574a108cdb18b231540218033002e01a46a1404180e2013c020803d011a11ec2a385e71502330c0878079198e04748e5807319a901e619490f920a901ce2ab8ceb16ba130c8aa87ad10e207341644071809e010401e806da2de132423d85470bce01c408e8d17011a02b4036862915d901c6260847b0aae41a42e0808d1479013e027804108f6017e68d846d0e362aaa020c03d00be50840208cf128422fc401980432546151c2f38187160a04b466384c920aa21b46768861114e339418d9191090a122c86e8cea808300cc02192a3160a3eac096804100db151c0078d4e80832c1401980432546151c0968041001e3522020c03300864a8c582812d0bce061c2258d7f0a0a122c020405f807a00cc0219421199e30c461a871b005211ac02f87b31a7601a606086a500c73104045405f88d65084667871b0a8a35d47f5856f16b635ba01ec07d007a017c5408cda80bf00f402f80631502008c1e28cc308da043c23d806794c2245c57140639502017c01e8bf100460f142a3830f19aa091c6768ce500a3112c0198043254614149ff9097114e169c031809504f63e9c1fa80510aae2d4a031d00b07b605cc082855728d22b9202fc03d009f2a04667403d80fa00f40278d5d1a4200942a38ecd215e45cc3e88d9d09921f9c0a88d42809f008c126803d08f60234555403d8046013c6ae8d990a8e316462a830f1af2003c01e8d9f1a8603246ce404f8046093401480750fa638c4927804f1aca36fc82a8f7b1a91013e011824d005201d43e98e31249e013c9ff8e790066017c3528f7b037e164c6b6801f114e02ec12d83da80bf39e486a924f00be00dc4778d6e80bf35b4020d06922dd00f623587f0807706d4019803916b60c6c2b78117108900de019844f02ea141465f8d7e801b135c02185ff1e361a94408809702d206fc2dc4005878a1c2c1bc4003800a0034001803700d234c201bc005001a00dc00181e31b1e00047088cf103ba378201bc0370002000a01bc037040e000a01bc00d000600146f28cf103660002006c04d001900c63278657015d003600180011e6e000c00080bd000609dc42f828a800700140018d7300064d02005c4d7064d000e005800328420032005c037001600c400180051aa633c488487d31b8a38c482a8f711ba500de0018031001a002c002942119e2354c9338dda801b000c2f1800b006200140068cf08063000c2f1803b085a10840058031006d00ee01d80318062002c0028ca5194633c46e9802908d6011c6e28de10192376a01dc0310016000c2f9800519e234c46e9808d2212043c2a3916f05d637143e887d3098e141443388031c6212140c9816309dd00c60058003000a10dc01d8031087e10b40208f1b027e135c408803301820d740428cf1005242ac01e8dc524aa2d5c3fc90b9211d010621680368077002c0018005010a00c401d8d2509ae42a44088033018210b465280230dfa0d4c62084751f761a74712938a807710b421b8037800a33c469888bb1b8a49546ed403189ae0d84001400b809a000e001800b050e00146f280410076374c018854700460b0c01f8ddb1a62018c02f80370182029c7c140639bca) (ReplayFast.packedGroup 6 0xc002804300661a940608ce300224fdc26b93350dfa42a40dd82f08027002400280ab18b2089c66d93f70026008c00a8d2100660c3c6bc8fc30f9a381c0158d9d005a014421b803100a63fc2018c02b000a02ac6ce800919b64fdc00e8226805b02e406090db1a850056001800501564fdc00a80050156002466d82271b3a00b400280ab1b3a4fdc2f384370062350c005844b1b3100c600280ab18c2089a009c009000a02ac66d93f71b46089c0098d2100563674220803127021bf46a180391b4a19ac6cf4031800a02ac113802d9cda007a015c003000a02ac9fb8015885e00ba009c00501564fdc2f38187160a3164070858e801f152c96c4009800a2a049fb400799b60f2c6794005800600240008cff0026330400a8d0b0a8e00140078cfa800b000c67f8d0b0a8e00440268005016e001c2ab89ea800f000c6608d031a2213749ca800719f100160018d0b198233fc6818d1104a201dc3e98e3110061f5441f8023010e207400286e5006204fc1a18f6319f5005600180090002004c66080150046340c126805a802b000c00480010026330467f801519f600ac87f8cf88057000c0098cc10012000405b802d00563442016c0031a0601340ec80911a0100ae00180090002004c66080b7008a340a00ac0090002004c05b8f41000633fc6818cf9021e275c948812327660cc44f283cb1a2a1cac1c840138006004c4fa8d0a8027000c2718011009a3444004800119fe340c0098d01049600540118bb919f600ac67c857b0ce600b2015c547021e00ac236814e805b196c5584015800600242718011009a3444681824b0095004e00184e3002201346888009000233fc2a38d030026008c127802c8027000c27180110012000467f8c0317fe2ee42f88cfb00f233e2004c0030012344402692531982005460180131a02343c119866d00223424024803719f200cc1bf80650046042c7e187d3100600f42b788590956064c1e4817d1a2900f60018c03026d00de0018d0f021e0b3c01e40138006343c00180091a22013463c8010801300dc00180091a0208949298cc11e42004a01bc003006e1f549298077198100de00180091a02013c009937f0081004e0019253198200246808035044a300c5ff825900463cb40dd8f451b26004c9368fbb0042017401b831b0196109c219826708b6222c1c185030021017600192531982002468081bb006a2ffc12c80231b26300c9368fbb044a03ec03240418006013c67c85330012340402092531982005476888ab0c161f4c401805d1a2a1e043bf80610325017600180091a0201049298cc1009e33e44558035044a01740b394491a110186087801480bb000c327853300123404112934f000600246808041006a08946018bff269606ec7a2805d06a2364c13386c11f760c6c0108d0f018e3d4a027c00300123404112925319823c84001853300123404020804f00bb08949a582690ade222c30383a70c9e0aea020c0030bae0102027c003001234041129253002a060c6018bff03764a147dd81a321710026004800324a633043ea91288013000c9298cc10a660024027926119f100de0f580370635013e00192530be610f42128421198215ec0138257002a060c6018bff1a1201242078ef71a1e12142d18d130bae48c403a860708ca12ac3e6865110c234540fd8d0d055a413c67d40098006494c66091b30006342c405853324a633042bd802704ae00540c1923100ea11943e687d10fa6381c728880300ba013c686800900c233ea02ec00300ba343a004c00324a6330401380150256447486d814319f202e40048033108a074c085835f09560632030c4d7055a497467c405d800608cc9298cc104ae48c42328d0b0a6615ec00a818318062ffc011804f1a1a07bc0bc8cfb02862a0a027c003009e0e54689404f800613442eb860b0c0e1bfc32884fb0a9a345200ac00319fe00549948d0080833cb46894015800633fc05a805d1a2a0104688804d009e00541f388a50e66224463291372442036200ac0031a2a0104688802300063844660804f002a01543368d0e802b000c601826b002a33e2020c00300810176001932d19fd010610381b31981007e0208dd2803b000c0268541002244243e98803003a33ec6108c250156350c6a7801f00460f142e881931a2e042c0198d49089651241b08ef70b7a3604435401f8006309467d804d17ea004200ec003009a00440a1801f087e110400e8d13194a02ac6d1801704563782028c0030021013e001804d0021011e00180a500863b7400840418082366c00180ab1a1501063128003050e00ba009c1bb237a00d4009828701c206ba01ed383004500ee889840e8073150c346403784d249a200fc5412212453c3e68861094e3d3200bc0010046005c88487d31006007ca0a8d89191e0c3a00fcc35061e356a00bc023004e283c3e988030faa3b6c126803300864a8c00080171bb635b46eb80371bba152c32a801f0eed00de2f38c8f05f219ac2c080f9003f112c6df40178046009c50787d3100650540118027141e1f34126803300864a8c0008d731ade4c4c2ea801707f61d142ad8d750a7e2d4a00bcc3505f219ac2c080f908963592008c01124a600ba008c01f198200bc685846b002233e400b8cff021e00dc68892311a1e340404481f505d500de00f80111982)))) (q (q (ReplayFast.packedGroup 5 0x1e00293f701560004667842f0c0233ac6308cc68007002400280ab0002010c00a800317da333c5f88cc327ee00445828013000e335401a81bb1b2607c41a88bd71cd2008424b91fd01f6331c1a180c7151229848e4818520f207cc00f40138012000c00a846f1985001e0e28011000a002400193f70bce061c582801519862fc40558001199e2fb40098aab00360c6c0038ae31d5633b42f38bf117da19ac5ad834d03be15bc00f8101198d001e002800927ee02ac0008ccf000e0a6414a8af1153219ac11b401b9556001400493f717e202ac0008ccf060a006c5718007052a1ca40b28a9880370c1498b833521162b2a008c005015600040048003199e004c01183c5002a330c087846f00cd000e0018011000a4fdc2f380130036008c1268029002a02ac00080750fa6200c3ea8869086e10bc00e8d1b1a6234ac01586ff0e4e0464699402b948a13fc0058537255e345a00ec013003600149fb8023049a00a403a87d5107e007421b87d310061f443f382d90056291427f800b0a6e174416c8029000a02ac000819b1a7500ae01180050156000437f87270e8a0df200ec00527ee004c00d8023049a005400e8d311b1e00b4734819f0132277a00ec0130036008c1268029002a0014055800100ea1f3470387d510d24fdc00e8d5b1a3e00ac016c907003d00ae21b842f1b12447469f84d70a061bfc39381191b21007600293f70026006c011824d002a39a492d8d2d1556277c2388099033e007a00dc003000a02ac017800527ee00ac055800100361bf46a6801d1a7500ae00a8013000a02ac00093f7005600b400f84370e66140c5228cb909fe130401b91090f9a381c01c8c131a564e041158031025500e6399902706863e4445c9078806f1ccc00280ab000230d438d8d1b04564e0453f803181021ed49c3402d80be44243e687d10fa6381c3f388031c62054c695812b028614f48838343060e063a015c003000a4fdc055802f00371344808401580060014055802f000a4fdc0158015002600240558001085e006c61a8ccf1a7600dc00b401b800a4fdc0048015005602e4217801b005a2fc46758cc70062381c3ff80370046505400940378bce4aec0d44031828613342f3812f0686090a016c00527ee0054217801d000a4fdc0198015005610bc2f3801b1a9a44243e68e07005a291439993a2805b00142f3804306c21304111402b800600149fb8011002a00240558001085e00ac61a8bf1003a323a015c003000a4fdc0198011085e179c0218021037e06ec0e18437015603c467192a3257e00047d3831b24d610d40298a4509fe140c051855b08ba0be401d8dc0802b) (q (ReplayFast.packedGroup 4 0x10c001835d03760084086845b1835002600280ab1af2000c232800919aa09349fb8feb009a179c2b7800f1a3e00cc23b8475003e360a007cd79001e0be46c54017800a002c00b80191b0e006c0238cd4803700140558d790006119412682ab1b123dec44e8d3e8033005c1ae8005008606ec35293f700ae0c3a00bc00b002e00d40028043000606ec00d40179b0e347c00280ab1af20144026803f1b19002e005801380a2003600a80048017001496080050086000c009803308ee11d4951801d078a0034002818300064fdc055843708ea11dc021803325462fc42f285c519d615041ae8ce508960c9c00584f1198e2b940a1801928d22a32006c003002611dc23a8005008600cc95193f7009a02ac00e835d0bce007c6e08c75001a10bc00b8d48803f10dc02192a30896435477b823f08061684767401d800a4fdc0558c591b3e36642258ef70b42100a009c35d038a000c81580050156007400f93f706ba07148158437085e179c0098aa51a41004e013846500ea1f443e987e71006004c08785a8802734aca0a80131a2d007e00e835d0306330c66d82d9026a0f1448b8b44803b0d74409824719b5006e010845b0339000e0028003002b01349fb400f849a009403a87d31006003c6c840138016112c6934011a7ee0012007c3c5001d) (ReplayFast.packedGroup 3 0x11d423b92a305ce3a1c1bf800f07221ed444f400b8012008c0c1800b0066001402180ab00064fdc02680510e6600641738d59071e0e441d383fd1f560dfc3da800e8033005c62c82491895005e0268051086e11d423b92a30bca03dc1bf85c5001e156c3da945b01a616541718b631c49003e21b847508ee4a8c2f285c506fe03dc399850108563b8c6c08e250102037c05f838f07220e9c07f83e51f91002e002800308ca002401193f71fd601342b7907900a100260058005002e4fdc00489f503b600240078019000611947f5856f0dbe0f1481b82288033003c4fa824d03b5003e00280ab18b200441878005006a))) (q (ReplayFast.packedGroup 2 0x1d12002d00b0009003e2258004801b4644002400b885e0012004c0031aea0006000800781560012001c005002a001c002805100061194004802327ee17f442c4007800a003402892c1001a002c66180510012001c011400b800a002401181830016005400280430066000c05580511d822fc49fb80170e66) (q (ReplayFast.packedGroup 1 0x1c6c004864f0cd6003410787d51db6052c002825b054608ac00a400b8002005a004c0590e4e002c02a8008802f000c66740078006001c1134015800e) (ReplayFast.packedGroup 0 0x26004400080031aca000c6b7800f000630d42f1800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36145 : (runProg 6 (evenMask 217) (s36145,get4 s36145 0) p36145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h68 h78 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3470,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R Z4780 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6139 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2768⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z3776,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨Z1193,Z5039,Z1193,Z1193⟩,⟨(R Z2168 u98 98),(R (R Z6605 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4128 u14 14) u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R (R Z5174 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u78 78),(R (R Z7087 u40 40) u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3166⟩,⟨⟨Z776,Z4520,Z776,Z776⟩,⟨Z1530,Z5535,Z1530,Z1530⟩,⟨Z2568,Z7519,Z2568,Z2568⟩,Z3279⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u68 Z1025 68),(R Z4817 u8 8),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1889 101),(R (R Z6262 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2804 u86 86)⟩,⟨⟨(R Z350 u69 69),Z3830,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1224 u8 8),(R (R Z5087 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),(R (R Z6621 u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z608 68),Z4248,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1397 27),(R Z5216 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R (R Z7230 u40 40) u104 104),Z2418,Z2418⟩,Z3195⟩,⟨⟨Z820,Z4620,Z820,Z820⟩,⟨(R u27 Z1570 27),Z5725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2623,(R (R Z7664 u40 40) u104 104),Z2623,Z2623⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3604,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4873 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1972 37),Z6353,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1252,(R (R Z5111 u14 14) u78 78),Z1252,Z1252⟩,⟨Z2276,(R (R Z6893 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2981 121)⟩,⟨⟨Z726,(R Z4336 u86 86),Z726,Z726⟩,⟨Z1446,(R Z5427 u86 86),Z1446,Z1446⟩,⟨(R u44 Z2442 44),Z7317,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3211⟩,⟨⟨(R u65 Z872 65),Z4692,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1615,Z5820,Z1615,Z1615⟩,⟨Z2684,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z2684,Z2684⟩,Z3316⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3666,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1156,(R (R Z4912 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u121 Z2109 121),(R Z6477 u52 52),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2887⟩,⟨⟨Z499,(R Z4028 u8 8),Z499,Z499⟩,⟨Z1344,(R (R Z5135 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u101 Z2322 101),(R Z6983 u35 35),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z757,Z4420,Z757,Z757⟩,⟨Z1502,(R Z5478 u86 86),Z1502,Z1502⟩,⟨(R u57 Z2493 57),(R (R Z7436 u40 40) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3263⟩,⟨⟨Z929,(R (R (R Z4754 u8 8) u14 14) u78 78),Z929,Z929⟩,⟨Z1643,Z5930,Z1643,Z1643⟩,⟨(R u101 Z2729 101),(R (R (R Z7813 u40 40) u52 52) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R Z4785 u8 8),Z989,Z989⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6176,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R Z2777 u38 38)⟩,⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,(R (R Z5064 u14 14) u78 78),Z1202,Z1202⟩,⟨Z2211,(R (R Z6609 u40 40) u104 104),Z2211,Z2211⟩,(R u121 Z2934 121)⟩,⟨⟨Z560,(R (R Z4148 u14 14) u78 78),Z560,Z560⟩,⟨(R u91 Z1383 91),(R (R Z5180 u14 14) u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R (R (R Z7137 u35 35) u40 40) u104 104),Z2388,Z2388⟩,Z3175⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4536,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1548 u86 86),Z5596,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2580,(R (R Z7541 u40 40) u104 104),Z2580,Z2580⟩,Z3283⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3570,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u68 Z1029 68),(R Z4827 u8 8),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1894 101),(R Z6277 u52 52),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2811⟩,⟨⟨(R u68 Z384 68),Z3841,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1233,(R (R (R Z5091 u14 14) u78 78) u86 86),Z1233,Z1233⟩,⟨(R u44 Z2233 44),(R (R Z6626 u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z640 u14 14),Z4264,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1402 27),Z5261,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2428,(R (R Z7266 u40 40) u104 104),Z2428,Z2428⟩,Z3199⟩,⟨⟨(R Z824 u78 78),Z4640,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u91 Z1584 91),Z5737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,(R Z7678 u52 52),Z2632,Z2632⟩,Z3304⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3616,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R Z4886 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1996 101),(R (R Z6371 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2856⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5116 u14 14) u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6929,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z733,(R Z4360 u86 86),Z733,Z733⟩,⟨(R u85 Z1475 85),(R Z5436 u86 86),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2451,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2451,Z2451⟩,Z3239⟩,⟨⟨Z896,Z4708,Z896,Z896⟩,⟨Z1622,Z5850,Z1622,Z1622⟩,⟨(R Z2694 u100 100),(R (R Z7791 u35 35) u52 52),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3339⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3703,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u85 Z1176 85),(R Z4953 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u34 Z2126 34),(R (R Z6503 u40 40) u104 104),(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z2894⟩,⟨⟨(R Z506 u78 78),Z4068,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R (R Z5147 u14 14) u78 78),Z1351,Z1351⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7010 u40 40) u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z761,Z4444,Z761,Z761⟩,⟨Z1509,(R Z5488 u86 86),Z1509,Z1509⟩,⟨(R u121 Z2523 121),(R Z7458 u35 35),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3267⟩,⟨⟨Z933,(R (R (R Z4760 u8 8) u14 14) u78 78),Z933,Z933⟩,⟨Z1647,Z6060,Z1647,Z1647⟩,⟨(R u101 Z2738 101),(R (R Z7817 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1012 u4 4) u52 52),(R (R Z4802 u8 8) u86 86),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R Z1814 u100 100),(R (R Z6203 u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2784⟩,⟨⟨Z326,Z3816,Z326,Z326⟩,⟨Z1208,(R (R Z5070 u14 14) u78 78),Z1208,Z1208⟩,⟨(R Z2220 u108 108),(R (R (R Z6613 u40 40) u52 52) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u44 Z581 44),(R (R Z4168 u14 14) u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u91 Z1388 91),(R (R Z5188 u14 14) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R Z7149 u40 40) u104 104),Z2401,Z2401⟩,Z3182⟩,⟨⟨(R Z802 u8 8),Z4552,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1552 u78 78) u86 86),Z5618,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2589,(R (R Z7545 u40 40) u104 104),Z2589,Z2589⟩,Z3291⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1033,(R Z4847 u8 8),Z1033,Z1033⟩,⟨(R u101 Z1899 101),(R (R Z6318 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2819⟩,⟨⟨(R u68 Z391 68),Z3861,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1244,(R (R (R Z5096 u14 14) u78 78) u86 86),Z1244,Z1244⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6657 u52 52),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z656,Z4292,Z656,Z656⟩,⟨(R u91 Z1423 91),(R Z5318 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,(R (R Z7270 u40 40) u104 104),Z2432,Z2432⟩,Z3203⟩,⟨⟨Z828,Z4660,Z828,Z828⟩,⟨(R u91 Z1591 91),Z5749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R (R Z7706 u40 40) u104 104),Z2644,Z2644⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R Z4898 u8 8),Z1111,Z1111⟩,⟨(R u101 Z2000 101),(R Z6457 u35 35),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2861⟩,⟨⟨(R Z481 u14 14),Z3888,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5123 u14 14) u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6942 u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z742,Z4376,Z742,Z742⟩,⟨(R u85 Z1482 85),(R Z5455 u86 86),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2471,(R (R Z7374 u40 40) u104 104),Z2471,Z2471⟩,Z3246⟩,⟨⟨Z906,Z4724,Z906,Z906⟩,⟨Z1630,Z5870,Z1630,Z1630⟩,⟨(R Z2698 u100 100),(R (R Z7805 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3375⟩⟩,⟨⟨⟨Z247,Z3745,Z247,Z247⟩,⟨Z1181,(R Z4962 u86 86),Z1181,Z1181⟩,⟨(R u34 Z2135 34),(R (R (R Z6570 u35 35) u40 40) u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z2903⟩,⟨⟨(R Z510 u78 78),Z4092,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1355,(R (R Z5161 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2356,(R (R Z7014 u40 40) u104 104),Z2356,Z2356⟩,(R u121 Z3137 121)⟩,⟨⟨Z766,Z4460,Z766,Z766⟩,⟨Z1518,(R Z5493 u86 86),Z1518,Z1518⟩,⟨(R u34 Z2547 34),(R (R Z7465 u40 40) u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3271⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4765 u8 8) u14 14) u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,(R (R Z6072 u40 40) u104 104),Z1651,Z1651⟩,(R u101 (R u85 Z2746 85) 101),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R (R Z4810 u8 8) u86 86),Z1016,Z1016⟩,⟨(R u37 Z1880 37),Z6237,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2800⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,⟨Z1216,(R (R Z5079 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6617 u40 40) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z596 68),(R (R Z4188 u14 14) u78 78),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1392 91),(R (R Z5192 u14 14) u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,Z7185,Z2407,Z2407⟩,Z3188⟩,⟨⟨Z810,Z4604,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5649,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u98 98),(R (R (R Z7652 u35 35) u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1079 85),(R Z4857 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1940 101),Z6328,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2831⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨(R Z1248 u86 86),(R (R (R Z5101 u14 14) u78 78) u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6680,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4312,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1427 91),Z5399,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),Z7296,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3207⟩,⟨⟨(R u65 Z859 65),Z4672,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5789,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2677,(R (R Z7710 u40 40) u104 104),Z2677,Z2677⟩,Z3312⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3641,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1115,(R Z4902 u8 8),Z1115,Z1115⟩,⟨(R u121 Z2096 121),(R (R Z6464 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨(R Z485 u14 14),(R Z3988 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1324,(R (R Z5129 u14 14) u78 78),Z1324,Z1324⟩,⟨(R u101 Z2313 101),(R Z6955 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3096⟩,⟨⟨Z752,Z4400,Z752,Z752⟩,⟨(R u85 Z1493 85),(R Z5462 u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2485 u104 104),Z7400,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3258⟩,⟨⟨Z913,(R Z4742 u8 8),Z913,Z913⟩,⟨Z1636,Z5898,Z1636,Z1636⟩,⟨(R u37 Z2706 37),(R (R Z7809 u40 40) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3750,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u85 Z1187 85),Z5025,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6581 u35 35),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1364 27),(R (R Z5165 u14 14) u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2372,(R (R Z7045 u40 40) u104 104),Z2372,Z2372⟩,(R u121 Z3144 121)⟩,⟨⟨Z772,Z4480,Z772,Z772⟩,⟨(R Z1524 u14 14),(R Z5505 u86 86),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2559,(R (R Z7504 u40 40) u104 104),Z2559,Z2559⟩,Z3275⟩,⟨⟨(R u91 Z970 91),(R (R Z4769 u8 8) u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,Z6092,Z1655,Z1655⟩,Z2760,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R Z4781 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6140 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2771⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3786,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1194,(R (R (R Z5058 u14 14) u78 78) u86 86),Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6606 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4132 u14 14) u78 78) u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R (R Z5175 u14 14) u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u78 78),(R (R Z7110 u40 40) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3172⟩,⟨⟨Z777,Z4524,Z777,Z777⟩,⟨Z1533,Z5552,Z1533,Z1533⟩,⟨Z2571,(R (R (R Z7531 u35 35) u40 40) u104 104),Z2571,Z2571⟩,Z3280⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z1026,(R Z4819 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1890 101),(R (R Z6263 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2805 u86 86)⟩,⟨⟨(R Z352 u69 69),Z3832,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1225 u8 8),(R (R (R Z5088 u14 14) u78 78) u86 86),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),(R (R Z6622 u40 40) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z614 u108 108),Z4252,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5218 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z7232,Z2421,Z2421⟩,Z3196⟩,⟨⟨Z821,Z4624,Z821,Z821⟩,⟨(R u27 Z1571 27),Z5734,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,(R (R Z7665 u40 40) u104 104),Z2626,Z2626⟩,Z3301⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4876 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1973 37),(R Z6365 u35 35),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2853⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1253 u86 86),(R (R Z5112 u14 14) u78 78),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u37 Z2278 37),(R (R Z6909 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z728,(R Z4348 u86 86),Z728,Z728⟩,⟨Z1447,(R Z5431 u86 86),Z1447,Z1447⟩,⟨Z2445,(R (R Z7335 u40 40) u104 104),Z2445,Z2445⟩,Z3219⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4696,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1618,Z5847,Z1618,Z1618⟩,⟨Z2686,(R (R (R Z7773 u35 35) u40 40) u104 104),Z2686,Z2686⟩,Z3317⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3668,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1157,(R (R Z4917 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2112,(R Z6497 u35 35),Z2112,Z2112⟩,Z2889⟩,⟨⟨Z500,(R Z4040 u8 8),Z500,Z500⟩,⟨Z1345,(R (R Z5139 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2329,(R (R Z6984 u40 40) u104 104),Z2329,Z2329⟩,(R Z3103 u108 108)⟩,⟨⟨Z758,Z4424,Z758,Z758⟩,⟨Z1504,(R Z5481 u86 86),Z1504,Z1504⟩,⟨(R u57 Z2499 57),Z7439,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3264⟩,⟨⟨(R Z930 u86 86),(R (R (R Z4756 u8 8) u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1644,(R Z5938 u52 52),Z1644,Z1644⟩,⟨(R u101 Z2732 101),(R (R (R Z7814 u40 40) u52 52) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3495,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z990,(R Z4788 u8 8),Z990,Z990⟩,⟨Z1811,Z6185,Z1811,Z1811⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1203,(R (R Z5065 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2214,(R (R Z6610 u40 40) u104 104),Z2214,Z2214⟩,(R u121 Z2935 121)⟩,⟨⟨Z565,(R (R Z4156 u14 14) u78 78),Z565,Z565⟩,⟨(R u91 Z1384 91),(R (R Z5181 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R (R Z7146 u40 40) u104 104),Z2389,Z2389⟩,Z3178⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4540,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1549 u78 78),Z5601,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2582,(R (R (R Z7542 u40 40) u52 52) u104 104),Z2582,Z2582⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R Z4836 u8 8),Z1030,Z1030⟩,⟨(R u101 Z1895 101),Z6308,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2813⟩,⟨⟨(R u68 Z385 68),Z3854,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1234,(R (R (R Z5093 u14 14) u78 78) u86 86),Z1234,Z1234⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6627 u40 40) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z642 u14 14),Z4268,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1403 27),Z5278,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,(R (R Z7267 u40 40) u104 104),Z2429,Z2429⟩,Z3200⟩,⟨⟨(R Z825 u78 78),Z4644,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u91 Z1585 91),Z5746,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R Z7682 u52 52),Z2639,Z2639⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z4887 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1997 101),(R (R Z6372 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2857⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5118 u14 14) u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),Z6935,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z737,(R Z4364 u86 86),Z737,Z737⟩,⟨Z1476,(R Z5441 u86 86),Z1476,Z1476⟩,⟨(R u44 Z2454 44),(R (R Z7371 u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3240⟩,⟨⟨Z898,Z4712,Z898,Z898⟩,⟨Z1626,Z5851,Z1626,Z1626⟩,⟨Z2695,(R Z7794 u35 35),Z2695,Z2695⟩,Z3341⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3727,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),(R Z4955 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6504 u40 40) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2896⟩,⟨⟨(R Z507 u78 78),Z4072,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1352,(R (R Z5157 u14 14) u78 78),Z1352,Z1352⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7011 u40 40) u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z763,Z4448,Z763,Z763⟩,⟨Z1511,(R Z5490 u86 86),Z1511,Z1511⟩,⟨(R u121 Z2529 121),(R (R Z7462 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3268⟩,⟨⟨(R Z934 u86 86),(R (R (R Z4761 u8 8) u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1648,(R (R Z6069 u40 40) u104 104),Z1648,Z1648⟩,⟨(R u101 Z2740 101),(R Z7837 u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R (R Z4806 u8 8) u86 86),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z1815 u100 100),(R (R Z6204 u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2790⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,⟨Z1210,(R (R Z5071 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z2221 u108 108),(R (R (R Z6614 u40 40) u52 52) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z586 u4 4),(R (R Z4176 u14 14) u78 78),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1389 91),(R (R Z5189 u14 14) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R (R Z7150 u40 40) u104 104),Z2403,Z2403⟩,Z3184⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4592,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1554 27),Z5624,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u98 98),Z7554,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3292⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3579,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1034 68),(R Z4852 u8 8),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1901 101),(R (R Z6319 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2824⟩,⟨⟨Z393,Z3864,Z393,Z393⟩,⟨Z1245,(R (R (R Z5098 u14 14) u78 78) u86 86),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6660 u52 52),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z660,Z4300,Z660,Z660⟩,⟨(R u91 Z1424 91),(R Z5320 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,(R (R Z7271 u40 40) u104 104),Z2433,Z2433⟩,Z3204⟩,⟨⟨(R Z829 u78 78),Z4664,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R (R Z7707 u40 40) u104 104),Z2646,Z2646⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,(R Z4899 u8 8),Z1112,Z1112⟩,⟨(R Z2009 u104 104),(R (R Z6461 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2863⟩,⟨⟨(R Z482 u14 14),Z3891,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5124 u14 14) u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6943,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3052⟩,⟨⟨Z747,Z4380,Z747,Z747⟩,⟨Z1483,(R Z5457 u86 86),Z1483,Z1483⟩,⟨Z2477,(R (R Z7375 u40 40) u104 104),Z2477,Z2477⟩,Z3247⟩,⟨⟨Z908,Z4728,Z908,Z908⟩,⟨Z1631,Z5871,Z1631,Z1631⟩,⟨(R Z2699 u100 100),(R (R Z7806 u40 40) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3746,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨(R u34 Z2137 34),(R (R (R Z6571 u35 35) u40 40) u104 104),(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R Z2906 u104 104)⟩,⟨⟨(R Z511 u78 78),Z4096,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1356,(R (R Z5162 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2361,(R (R Z7015 u40 40) u104 104),Z2361,Z2361⟩,(R u121 Z3138 121)⟩,⟨⟨Z768,Z4464,Z768,Z768⟩,⟨(R Z1521 u14 14),(R Z5495 u86 86),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2548,(R (R Z7466 u40 40) u104 104),Z2548,Z2548⟩,Z3272⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4766 u8 8) u14 14) u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z6080,Z1652,Z1652⟩,Z2753,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1018 68),(R (R Z4811 u8 8) u86 86),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1881 37),Z6245,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2801 u86 86)⟩,⟨⟨(R Z347 u69 69),Z3824,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1219,(R (R Z5081 u14 14) u78 78),Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R (R Z6618 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z602 68),Z4224,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1393 91),Z5201,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,(R (R Z7194 u40 40) u104 104),Z2412,Z2412⟩,Z3192⟩,⟨⟨Z811,Z4608,Z811,Z811⟩,⟨(R u27 Z1564 27),Z5659,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R (R Z7661 u40 40) u104 104),Z2594,Z2594⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1083 85),(R Z4858 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1941 101),(R Z6333 u52 52),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2837⟩,⟨⟨(R u1 Z411 1),Z3874,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1249 u86 86),(R (R Z5103 u14 14) u78 78),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 Z2242 44),Z6688,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4320 u86 86),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1428 91),Z5402,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,(R (R Z7299 u40 40) u104 104),Z2438,Z2438⟩,Z3208⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4680,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1606,Z5793,Z1606,Z1606⟩,⟨Z2678,(R (R Z7711 u40 40) u104 104),Z2678,Z2678⟩,Z3313⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3661,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1148,(R Z4903 u8 8),Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6469,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2881 u52 52)⟩,⟨⟨Z488,(R Z4008 u8 8),Z488,Z488⟩,⟨Z1329,(R (R Z5131 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z6974 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z753,Z4408,Z753,Z753⟩,⟨Z1496,(R Z5463 u86 86),Z1496,Z1496⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7403 u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3259⟩,⟨⟨Z918,(R (R (R Z4751 u8 8) u14 14) u78 78),Z918,Z918⟩,⟨Z1640,Z5906,Z1640,Z1640⟩,⟨(R u37 Z2708 37),(R (R Z7810 u40 40) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3384⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z3752,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨(R u85 Z1188 85),Z5026,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6585 u35 35) u52 52),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R Z2911 u104 104)⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),(R (R Z5168 u14 14) u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2376,(R (R Z7060 u40 40) u104 104),Z2376,Z2376⟩,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4504,Z773,Z773⟩,⟨(R Z1525 u14 14),(R Z5506 u86 86),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u34 Z2560 34),Z7506,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3276⟩,⟨⟨(R u91 Z971 91),(R Z4773 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z6128,Z1656,Z1656⟩,Z2762,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),(R Z4782 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6148,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2774 u38 38)⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,⟨Z1199,(R (R Z5060 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2170,(R (R Z6607 u40 40) u104 104),Z2170,Z2170⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4140 u14 14) u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R (R Z5176 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u78 78),(R Z7114 u52 52),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3173⟩,⟨⟨Z784,Z4528,Z784,Z784⟩,⟨Z1539,Z5555,Z1539,Z1539⟩,⟨Z2574,(R Z7537 u35 35),Z2574,Z2574⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1027 68),(R Z4822 u8 8),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1891 101),(R (R Z6264 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2806⟩,⟨⟨(R u68 Z380 68),Z3835,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1227 u8 8),(R (R (R Z5089 u14 14) u78 78) u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6624 u40 40) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z618,(R Z4256 u86 86),Z618,Z618⟩,⟨(R u27 Z1399 27),(R Z5221 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,(R (R Z7240 u40 40) u104 104),Z2424,Z2424⟩,Z3197⟩,⟨⟨Z822,Z4628,Z822,Z822⟩,⟨(R u27 Z1572 27),Z5735,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,(R (R Z7666 u40 40) u104 104),Z2627,Z2627⟩,Z3302⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4882 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1974 37),(R (R Z6369 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2854⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R (R Z5113 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u37 Z2281 37),Z6911,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z729,(R Z4352 u86 86),Z729,Z729⟩,⟨(R Z1469 u21 21),(R Z5432 u86 86),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2447 44),(R Z7339 u52 52),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3233⟩,⟨⟨Z883,Z4700,Z883,Z883⟩,⟨Z1620,Z5848,Z1620,Z1620⟩,⟨Z2688,(R (R (R Z7774 u35 35) u40 40) u104 104),Z2688,Z2688⟩,Z3321⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3670,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1158,(R (R Z4918 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2117,(R (R Z6501 u40 40) u104 104),Z2117,Z2117⟩,Z2890⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,⟨Z1347,(R (R Z5141 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2341,(R (R (R Z7001 u35 35) u40 40) u104 104),Z2341,Z2341⟩,Z3105⟩,⟨⟨Z759,Z4428,Z759,Z759⟩,⟨Z1505,(R Z5484 u86 86),Z1505,Z1505⟩,⟨(R u121 Z2516 121),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨(R Z931 u86 86),(R (R (R Z4757 u8 8) u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1645,Z6032,Z1645,Z1645⟩,⟨(R u101 Z2734 101),(R (R Z7815 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z4792 u8 8),Z1000,Z1000⟩,⟨(R Z1812 u100 100),(R (R Z6201 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2779 u38 38)⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1205,(R (R Z5066 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z2217 u108 108),(R (R Z6611 u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u44 Z569 44),(R (R Z4160 u14 14) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1385 91),(R (R Z5184 u14 14) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z7147 u40 40) u104 104),Z2392,Z2392⟩,Z3180⟩,⟨⟨(R Z800 u14 14),Z4544,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5604,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2585,(R (R Z7543 u40 40) u104 104),Z2585,Z2585⟩,Z3288⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3574,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u68 Z1031 68),(R Z4838 u8 8),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1896 101),(R Z6313 u35 35),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2814⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨Z1235,(R (R (R Z5094 u14 14) u78 78) u86 86),Z1235,Z1235⟩,⟨(R u44 Z2235 44),(R (R Z6628 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z643 u14 14),Z4272,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1421 91),Z5285,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2430,Z2430⟩,Z3201⟩,⟨⟨(R Z826 u78 78),Z4648,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1586 91),Z5747,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R (R Z7697 u35 35) u40 40) u104 104),Z2641,Z2641⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z4888 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1998 101),Z6381,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2858⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5119 u14 14) u78 78),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6937 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z738,(R Z4368 u86 86),Z738,Z738⟩,⟨Z1477,(R Z5443 u86 86),Z1477,Z1477⟩,⟨Z2464,(R (R Z7372 u40 40) u104 104),Z2464,Z2464⟩,Z3241⟩,⟨⟨Z901,Z4716,Z901,Z901⟩,⟨Z1628,Z5852,Z1628,Z1628⟩,⟨(R Z2696 u100 100),(R (R Z7803 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3372⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1178 85),(R Z4957 u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2130 44),(R Z6520 u52 52),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z2898⟩,⟨⟨(R Z508 u78 78),Z4080,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R (R Z5158 u14 14) u78 78),Z1353,Z1353⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z7012 u40 40) u52 52) u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z764,Z4452,Z764,Z764⟩,⟨Z1513,(R Z5491 u86 86),Z1513,Z1513⟩,⟨Z2537,(R (R Z7463 u40 40) u104 104),Z2537,Z2537⟩,Z3269⟩,⟨⟨(R Z935 u86 86),(R (R (R Z4762 u8 8) u14 14) u78 78),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1649,(R (R Z6070 u40 40) u104 104),Z1649,Z1649⟩,(R u101 (R u85 Z2742 85) 101),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1014 u4 4) u52 52),(R (R Z4807 u8 8) u86 86),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,Z2791⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨Z1212,(R (R Z5072 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2222,(R (R (R Z6615 u40 40) u52 52) u104 104),Z2222,Z2222⟩,(R u121 Z2941 121)⟩,⟨⟨Z592,(R (R Z4180 u14 14) u78 78),Z592,Z592⟩,⟨(R u91 Z1390 91),(R (R Z5190 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R (R Z7151 u40 40) u104 104),Z2404,Z2404⟩,Z3186⟩,⟨⟨Z808,Z4596,Z808,Z808⟩,⟨(R u27 Z1558 27),Z5636,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u98 98),(R (R Z7635 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3293⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3589,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1035 68),(R Z4855 u8 8),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6320 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2829⟩,⟨⟨(R u68 Z396 68),Z3866,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1246,(R (R (R Z5099 u14 14) u78 78) u86 86),Z1246,Z1246⟩,⟨(R u44 Z2239 44),(R Z6673 u52 52),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4304,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1425 91),Z5333,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z7280,Z2434,Z2434⟩,Z3205⟩,⟨⟨Z830,Z4668,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2674,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2674,Z2674⟩,Z3310⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3637,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1113,(R Z4900 u8 8),Z1113,Z1113⟩,⟨(R Z2086 u33 33),(R (R Z6462 u40 40) u104 104),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2868⟩,⟨⟨Z483,(R Z3976 u8 8),Z483,Z483⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5126 u14 14) u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6951 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z749,Z4388,Z749,Z749⟩,⟨(R u85 Z1487 85),(R Z5460 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7376 u40 40) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3251⟩,⟨⟨Z909,Z4732,Z909,Z909⟩,⟨Z1634,Z5872,Z1634,Z1634⟩,⟨Z2700,(R (R Z7807 u40 40) u104 104),Z2700,Z2700⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3747,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,Z5021,Z1184,Z1184⟩,⟨Z2150,(R (R (R Z6572 u35 35) u40 40) u104 104),Z2150,Z2150⟩,(R Z2908 u104 104)⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1357,(R (R Z5163 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2366,Z7024,Z2366,Z2366⟩,(R u121 Z3142 121)⟩,⟨⟨Z770,Z4468,Z770,Z770⟩,⟨Z1522,(R Z5503 u86 86),Z1522,Z1522⟩,⟨(R u34 Z2551 34),(R (R Z7467 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3273⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4767 u8 8) u14 14) u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z6084,Z1653,Z1653⟩,Z2755,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4812 u8 8) u86 86),Z1019,Z1019⟩,⟨(R u37 Z1885 37),(R Z6257 u35 35),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2802 u86 86)⟩,⟨⟨(R Z348 u69 69),Z3828,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1222 u8 8),(R (R Z5085 u14 14) u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2227 44),(R (R Z6619 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z603,Z4228,Z603,Z603⟩,⟨(R u27 Z1395 27),(R Z5214 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,(R Z7198 u52 52),Z2414,Z2414⟩,Z3193⟩,⟨⟨Z812,Z4612,Z812,Z812⟩,⟨(R u27 Z1565 27),Z5661,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7662 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3298⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4869 u8 8),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6335 u52 52),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2839⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1250 u86 86),(R (R Z5106 u14 14) u78 78),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6692 u52 52),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z670 u69 69),(R Z4324 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),(R Z5422 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z7308,Z2439,Z2439⟩,Z3209⟩,⟨⟨(R u65 Z866 65),Z4684,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1608,Z5798,Z1608,Z1608⟩,⟨Z2680,(R (R (R Z7770 u35 35) u40 40) u104 104),Z2680,Z2680⟩,Z3314⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3663,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1154,(R (R Z4904 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u121 Z2102 121),Z6472,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨Z489,(R Z4016 u8 8),Z489,Z489⟩,⟨Z1330,(R (R Z5132 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u101 Z2317 101),(R Z6978 u52 52),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3100⟩,⟨⟨Z754,Z4412,Z754,Z754⟩,⟨Z1500,(R Z5474 u86 86),Z1500,Z1500⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7426 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3260⟩,⟨⟨Z924,(R (R (R Z4752 u8 8) u14 14) u78 78),Z924,Z924⟩,⟨Z1641,(R Z5918 u35 35),Z1641,Z1641⟩,⟨(R u37 Z2712 37),(R (R Z7811 u40 40) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3756,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u85 Z1189 85),Z5029,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2166 u108 108),(R (R Z6588 u35 35) u52 52),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z548 91),Z4120,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R (R Z5171 u14 14) u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u78 78),Z7071,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3155⟩,⟨⟨Z774,Z4508,Z774,Z774⟩,⟨(R Z1526 u14 14),(R Z5507 u86 86),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u34 Z2561 34),Z7509,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3277⟩,⟨⟨(R u91 Z973 91),(R Z4776 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,(R (R Z6137 u40 40) u104 104),Z1657,Z1657⟩,Z2764,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3477,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,(R Z4783 u8 8),Z985,Z985⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6160,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R Z2776 u38 38)⟩,⟨⟨Z317,Z3792,Z317,Z317⟩,⟨Z1201,(R (R Z5061 u14 14) u78 78),Z1201,Z1201⟩,⟨Z2207,(R (R Z6608 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4144 u14 14) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R (R Z5177 u14 14) u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7120 u40 40) u104 104),Z2382,Z2382⟩,Z3174⟩,⟨⟨Z787,Z4532,Z787,Z787⟩,⟨(R (R Z1547 u78 78) u86 86),Z5587,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2578,(R (R Z7540 u40 40) u104 104),Z2578,Z2578⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R Z4826 u8 8),Z1028,Z1028⟩,⟨(R u101 Z1892 101),Z6269,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2808⟩,⟨⟨Z381,Z3837,Z381,Z381⟩,⟨Z1232,(R (R (R Z5090 u14 14) u78 78) u86 86),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6625 u40 40) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z639 u14 14),Z4260,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1401 27),Z5228,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R (R Z7257 u35 35) u40 40) u104 104),Z2427,Z2427⟩,Z3198⟩,⟨⟨Z823,Z4636,Z823,Z823⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z7675,Z2630,Z2630⟩,Z3303⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1106,(R Z4885 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1995 101),(R (R Z6370 u40 40) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2855⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5115 u14 14) u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),(R (R Z6924 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z731,(R Z4356 u86 86),Z731,Z731⟩,⟨(R Z1473 u21 21),(R Z5434 u86 86),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2448 44),(R (R Z7345 u40 40) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3234⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨Z1621,Z5849,Z1621,Z1621⟩,⟨Z2691,(R (R (R Z7775 u35 35) u40 40) u104 104),Z2691,Z2691⟩,Z3337⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3701,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u85 Z1175 85),Z4930,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2118 44),(R (R Z6502 u40 40) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2892⟩,⟨⟨Z505,(R Z4064 u86 86),Z505,Z505⟩,⟨Z1350,(R (R Z5144 u14 14) u78 78),Z1350,Z1350⟩,⟨(R Z2350 u38 38),(R Z7006 u35 35),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,Z4436,Z760,Z760⟩,⟨Z1507,(R Z5487 u86 86),Z1507,Z1507⟩,⟨(R u121 Z2519 121),(R (R Z7457 u35 35) u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3266⟩,⟨⟨(R Z932 u86 86),(R (R (R Z4759 u8 8) u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1646,Z6044,Z1646,Z1646⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7816 u40 40) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),(R Z4795 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u100 100),(R (R Z6202 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2781⟩,⟨⟨(R Z324 u8 8),Z3814,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,(R (R Z5069 u14 14) u78 78),Z1206,Z1206⟩,⟨(R Z2219 u108 108),(R (R Z6612 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u44 Z578 44),(R (R Z4164 u14 14) u78 78),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1387 91),(R (R Z5187 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R (R (R Z7148 u40 40) u52 52) u104 104),Z2398,Z2398⟩,Z3181⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4548,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5606,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2588 u98 98),(R (R Z7544 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3289⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3575,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u68 Z1032 68),(R Z4842 u8 8),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1898 101),(R (R Z6317 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2815⟩,⟨⟨(R u68 Z390 68),Z3860,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1236,(R (R (R Z5095 u14 14) u78 78) u86 86),Z1236,Z1236⟩,⟨(R u44 Z2236 44),Z6656,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z644,Z4280,Z644,Z644⟩,⟨(R u91 Z1422 91),Z5295,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R (R Z7269 u40 40) u104 104),Z2431,Z2431⟩,Z3202⟩,⟨⟨(R Z827 u78 78),Z4652,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u91 Z1590 91),Z5748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R Z7702 u35 35),Z2642,Z2642⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R Z4891 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1999 101),(R Z6385 u52 52),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2859⟩,⟨⟨(R Z480 u14 14),Z3886,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5120 u14 14) u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),(R (R Z6938 u40 40) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨(R u85 Z1481 85),(R Z5452 u86 86),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2465,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2465,Z2465⟩,Z3245⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨Z1629,Z5869,Z1629,Z1629⟩,⟨(R Z2697 u100 100),(R (R (R Z7804 u40 40) u52 52) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,(R Z4959 u86 86),Z1180,Z1180⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R (R Z6569 u35 35) u40 40) u104 104),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z2900⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,⟨Z1354,(R (R Z5159 u14 14) u78 78),Z1354,Z1354⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7013 u40 40) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z765,Z4456,Z765,Z765⟩,⟨Z1515,(R Z5492 u86 86),Z1515,Z1515⟩,⟨Z2541,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2541,Z2541⟩,Z3270⟩,⟨⟨Z936,(R (R (R Z4764 u8 8) u14 14) u78 78),Z936,Z936⟩,⟨Z1650,(R (R Z6071 u40 40) u104 104),Z1650,Z1650⟩,(R u101 (R u85 Z2745 85) 101),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1015 u4 4) u52 52),(R (R Z4809 u8 8) u86 86),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 Z1879 37),Z6233,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2796⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨Z1214,(R (R (R Z5073 u14 14) u78 78) u86 86),Z1214,Z1214⟩,⟨(R u44 Z2224 44),(R (R (R Z6616 u40 40) u52 52) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z593 68),(R (R Z4184 u14 14) u78 78),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1391 91),(R (R Z5191 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R (R Z7180 u40 40) u104 104),Z2406,Z2406⟩,Z3187⟩,⟨⟨Z809,Z4600,Z809,Z809⟩,⟨(R u27 Z1559 27),Z5637,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u98 98),Z7640,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,(R Z4856 u8 8),Z1037,Z1037⟩,⟨(R u101 Z1939 101),Z6325,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2830⟩,⟨⟨(R Z403 u104 104),Z3868,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1247,(R (R (R Z5100 u14 14) u78 78) u86 86),Z1247,Z1247⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6676 u52 52),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4308,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1426 91),Z5366,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z7287 u52 52),Z2435,Z2435⟩,Z3206⟩,⟨⟨(R Z852 u21 21),Z4669,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,(R (R Z7709 u40 40) u104 104),Z2675,Z2675⟩,Z3311⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3639,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1114,(R Z4901 u8 8),Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R (R Z6463 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2874⟩,⟨⟨(R Z484 u14 14),(R (R (R Z3980 u8 8) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1307,(R (R Z5127 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6953,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3089⟩,⟨⟨Z751,Z4396,Z751,Z751⟩,⟨Z1489,(R Z5461 u86 86),Z1489,Z1489⟩,⟨(R (R Z2483 u104 104) u108 108),Z7399,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z911,(R (R (R Z4733 u8 8) u14 14) u78 78),Z911,Z911⟩,⟨Z1635,Z5894,Z1635,Z1635⟩,⟨(R u37 Z2703 37),(R (R (R Z7808 u40 40) u52 52) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3380⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3749,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1186 85),Z5022,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2162,(R Z6577 u35 35),Z2162,Z2162⟩,(R Z2909 u104 104)⟩,⟨⟨(R u91 Z541 91),Z4108,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1358,(R (R Z5164 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2367,(R Z7031 u52 52),Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨Z771,Z4472,Z771,Z771⟩,⟨(R Z1523 u14 14),(R Z5504 u86 86),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u34 Z2558 34),(R Z7483 u52 52),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3274⟩,⟨⟨(R u91 Z967 91),(R Z4768 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,(R Z6088 u52 52),Z1654,Z1654⟩,Z2758,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1021 68),(R Z4815 u8 8),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6261 u40 40) u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R Z2803 u86 86)⟩,⟨⟨(R Z349 u69 69),Z3829,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1223,(R (R Z5086 u14 14) u78 78),Z1223,Z1223⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6620 u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z2946⟩,⟨⟨(R u68 Z605 68),Z4244,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1396 27),(R Z5215 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,(R (R Z7207 u40 40) u104 104),Z2415,Z2415⟩,Z3194⟩,⟨⟨Z813,Z4616,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5689,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2621,(R (R (R Z7663 u40 40) u52 52) u104 104),Z2621,Z2621⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3603,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4872 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1958,Z6340,Z1958,Z1958⟩,Z2841⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u86 86),(R (R Z5108 u14 14) u78 78),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u44 Z2246 44),(R Z6697 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z724,(R Z4328 u86 86),Z724,Z724⟩,⟨(R u91 Z1430 91),(R Z5424 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),(R (R Z7312 u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3210⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4688,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1614,Z5799,Z1614,Z1614⟩,⟨Z2682,(R (R (R Z7771 u35 35) u40 40) u104 104),Z2682,Z2682⟩,Z3315⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3665,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1155,(R (R (R Z4906 u14 14) u78 78) u86 86),Z1155,Z1155⟩,⟨(R u121 Z2106 121),Z6473,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2886⟩,⟨⟨Z495,(R Z4024 u8 8),Z495,Z495⟩,⟨Z1331,(R (R Z5134 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u101 Z2320 101),Z6979,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z755,Z4416,Z755,Z755⟩,⟨Z1501,(R Z5477 u86 86),Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R Z7430 u52 52),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3262⟩,⟨⟨Z925,(R (R (R (R Z4753 u8 8) u14 14) u78 78) u86 86),Z925,Z925⟩,⟨Z1642,(R (R Z5922 u40 40) u104 104),Z1642,Z1642⟩,⟨(R u37 Z2714 37),(R (R (R Z7812 u40 40) u52 52) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3757,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u85 Z1190 85),Z5033,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6597 u35 35),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4124 u14 14) u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R (R Z5172 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2378 u78 78),(R (R Z7074 u40 40) u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3158⟩,⟨⟨Z775,Z4512,Z775,Z775⟩,⟨Z1527,(R Z5508 u86 86),Z1527,Z1527⟩,⟨(R Z2563 u52 52),(R (R Z7514 u40 40) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3278⟩,⟨⟨(R u91 Z977 91),(R Z4777 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,(R (R Z6138 u40 40) u104 104),Z1658,Z1658⟩,Z2766,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36145 ok36145)
