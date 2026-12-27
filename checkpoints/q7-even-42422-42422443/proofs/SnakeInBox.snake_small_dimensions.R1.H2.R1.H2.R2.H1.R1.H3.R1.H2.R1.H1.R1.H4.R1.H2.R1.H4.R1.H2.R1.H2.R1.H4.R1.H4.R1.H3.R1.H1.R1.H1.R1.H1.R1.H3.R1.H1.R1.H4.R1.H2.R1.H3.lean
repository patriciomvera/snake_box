import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s37274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 882808885621522474) (lf 57349)) (node (lf 7449468971) (lf 131956697751652) (lf 7449468971) (lf 7449468971)) (node (lf 184724396580942) (lf 1117024664419237990) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091597) (lf 9445426597056309575692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 122891) (lf 3482023) (lf 9445669823322025230406) (lf 122891)) (node (lf 12953526453) (lf 8264979100320919928860) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 16577691740) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 107761669537806) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 878294296917508126) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341871) (lf 131954818482216) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 70926889492541) (lf 120956614574106) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905424130181) (lf 954870335869190202) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035271) (lf 9298167921729048674362) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777123) (lf 8781496930589865377800) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002361) (lf 130857453863016) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1044943972181000234) (lf 1204363)) (node (lf 167130062766120) (lf 1144050654123114616) (lf 167130062766120) (lf 167130062766120)) (node (lf 5839167571) (lf 1112467182681440268) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 999876089398771724) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 9445732879214366670928) (lf 7600842271574514024582)) (node (lf 138001528610971) (lf 1080980469271134236) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725987057693) (lf 1062947929356861476) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 8781388847497343172622) (lf 16712114389) (lf 16712114389))) (node (node (lf 17044242358287) (lf 864783496760524840) (lf 17044242358287) (lf 17044242358287)) (node (lf 11806492703664705601592) (lf 1080989266169593896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821471) (lf 7674485120582419595272) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719037) (lf 12616957994) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515811) (lf 131954483134528) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063621130) (lf 1135039060378615872) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 57731273498665) (lf 8191345235418162102280) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250849) (lf 8560172040397571784730) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 1153043558988234794) (lf 11074117765)) (node (lf 1098981675520925874) (lf 8265096191712208519192) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269653364932) (lf 1044933529236733964) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372022478413690945710) (lf 8781532961585907662860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 140754065293354) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 8560172033800502018062) (lf 2023639) (lf 2023639))) (node (node (lf 15100797085) (lf 810743599766863918) (lf 15100797085) (lf 15100797085)) (node (lf 1459221260487139394) (lf 8265096203806836424750) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 59930430971941) (lf 129751499767816) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 129754989428796) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101716168319113) (lf 136352865214584) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432133) (lf 1035953272043389028) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803301) (lf 6936615359831718608908) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 990882084149346340) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 1108007568553853078) (lf 11006271524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007733) (lf 8707854071681992327180) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 900818892795314216) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424395685918) (lf 1112503470458011718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615675) (lf 8707854072781503954958) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880251736216) (lf 1144021519413788718) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12027664488512300269574) (lf 9298023803242437673012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474179749) (lf 8781388844198808289288) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881518900173848766) (lf 140750776959046) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2885984269) (lf 1035945575126450262) (lf 2885984269) (lf 2885984269)) (node (lf 5302181903) (lf 9298276022413756923988) (lf 5302181903) (lf 5302181903)) (node (lf 7315742763) (lf 114358605185036) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 7674737337554715590692) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 1071960072789655594) (lf 155655)) (node (lf 61026049810447) (lf 131956831969382) (lf 61026049810447) (lf 61026049810447)) (node (lf 184724396580942) (lf 1144052859924365436) (lf 184724396580942) (lf 184724396580942)) (node (lf 1080994218402152652) (lf 7305649320498383061004) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171595) (lf 3252619) (lf 8781641079862801956934) (lf 1171595)) (node (lf 12953526441) (lf 9371783744745506291740) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 16577822828) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 122055320911886) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537361549) (lf 109964250300446) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 7896161319033439420456) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 7305541231908302716936) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 140747824168986) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026913085091496068) (lf 131954483085370) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912455598217) (lf 131954818678848) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608413863) (lf 8560172030501967134728) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969585) (lf 140753461313646) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597587) (lf 3342661) (lf 999913472794427434) (lf 1597587)) (node (lf 417811) (lf 8264843990133075312664) (lf 417811) (lf 417811)) (node (lf 14295916691) (lf 806234502648332300) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 1152998479011069964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026924169) (lf 3539327) (lf 9445804936808404729936) (lf 14026924169)) (node (lf 1126003273486450842) (lf 1080987066340999196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861148) (lf 103366105989162) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549813) (lf 891790796242894862) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579279) (lf 954870334661230632) (lf 10671579279) (lf 10671579279)) (node (lf 141300197728441) (lf 9298275998224501112872) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821457) (lf 8781289765007005958152) (lf 17248821457) (lf 17248821457)) (node (lf 139104664527069) (lf 14764703786) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486285992611741450374) (lf 1135014321366990912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 9372081002112122585152) (lf 1925325) (lf 1925325)) (node (lf 1621361843598311464) (lf 8560289124092278980616) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482770506747171700960) (lf 8191291202118238208026) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 7305793462074738245692) (lf 1006706695)) (node (lf 516119) (lf 9150548914451132366872) (lf 516119) (lf 516119)) (node (lf 1098999269653364932) (lf 1153057303689166860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 8191246158425383026700) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 131954482806808) (lf 10671546515) (lf 10671546515)) (node (lf 4362575901) (lf 8264925058224903012382) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976811344028) (lf 1112497972765573188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8121032761) (lf 8191246159524894654478) (lf 8121032761) (lf 8121032761))) (node (node (lf 1843359) (lf 109964250431534) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 9150593962542034059310) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678058756990325784612) (lf 693629112224530440) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 115457138711704186634616894) (lf 114362363281476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828755251310133384) (lf 1008922874092453972) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480325) (lf 1117019164847833190) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899561) (lf 8117206980551277395980) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 1153011673150603300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3457381) (lf 8191345268403510935620) (lf 1122313)) (node (lf 9076653869361316282518) (lf 8264925057125391384604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839167513) (lf 417834) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 8707863078881247084556) (lf 2056437) (lf 2056437))) (node (node (lf 102814874558611) (lf 954870333855924252) (lf 102814874558611) (lf 102814874558611)) (node (lf 864795044787683484) (lf 8264979106917989695528) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123710025162911) (lf 1153057307581481030) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599019) (lf 8781650056275731136526) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235080355) (lf 954870335466537012) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 1080980470881746996) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 891787497708011528) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841377) (lf 129756331606096) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7315218445) (lf 1144031966183538774) (lf 7315218445) (lf 7315218445)) (node (lf 14027448519) (lf 1144046261109768278) (lf 14027448519) (lf 14027448519)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (node (lf 3195163) (lf 9445624768634053771300) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 999906875724562474) (lf 1138821)) (node (lf 130854635823270) (lf 136355549110392) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101206735) (lf 16577003528) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3473785) (lf 8707908146763358076998) (lf 10537246853)) (node (lf 16711622825) (lf 1080969474154692636) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 1153057304628690970) (lf 14967070875) (lf 14967070875)) (node (lf 8389566565) (lf 140747018862606) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230797) (lf 1116979578335592478) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 8265105207707556298792) (lf 17114325179) (lf 17114325179)) (node (lf 8657838173) (lf 8559919828922833928200) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768237) (lf 108862657576996) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3154452519) (lf 109964250579008) (lf 3154452519) (lf 3154452519)) (node (lf 936859236700815496) (lf 8265096213702441074752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 8560181037701221892104) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 8117306067439661121562) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1153035862406725674) (lf 872488965)) (node (lf 1466515) (lf 1080962876816392216) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 1112496869495832588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452495) (lf 8560136003903971360780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712269) (lf 878287699444989976) (lf 9445795936206219739228) (lf 1712269)) (node (lf 4362575931) (lf 8486529180390187106332) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218715) (lf 108863664209962) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 1044913185855193102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579351) (lf 1026927928699289640) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1080966176827719726) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 9127149576) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131228) (lf 15972810794) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7046766629) (lf 117661167542358) (lf 7046766629) (lf 7046766629)) (node (lf 1925327) (lf 1135023667752697940) (lf 1925327) (lf 1925327)) (node (lf 128108608659657) (lf 8781695088973470040072) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770504547611443392) (lf 9445732849527552720922) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 8781532987974186729532) (lf 2617368583)) (node (lf 1515687) (lf 6420223628153316507676) (lf 1515687) (lf 1515687)) (node (lf 6376054855) (lf 98415820488718) (lf 6376054855) (lf 6376054855)) (node (lf 132507057856721) (lf 9445624755439914237964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642887) (lf 1144021517937393688) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 131954818400286) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1044942877702815812) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 9445624756539425865742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100780697) (lf 1026927929101942830) (lf 15100780697) (lf 15100780697)) (node (lf 125908377247941) (lf 1135039059170656302) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681093) (lf 738665108498317320) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358887647) (lf 129755526299716) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936279962452104) (lf 131955623551060) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906480269) (lf 1135043458961997944) (lf 15906480269) (lf 15906480269)) (node (lf 132506789159081) (lf 8781289767206029213708) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260685) (lf 8781496945983028166692) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188972293469052932) (lf 3539303) (lf 8560289157077627813956) (lf 1188972293469052932)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 8120967253) (lf 16577429564) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 8781695091172493295628) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 1008913529384468508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135011022429913244) (lf 1080969474959999016) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 122610245099679) (lf 1062963873282097232) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816731) (lf 9445795893325266255886) (lf 17114816731) (lf 17114816731))) (node (node (lf 6778331173) (lf 1026927929504596020) (lf 6778331173) (lf 6778331173)) (node (lf 8486466157489772093634) (lf 1135039059573309492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003056068993060733092) (lf 1044909887320309768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023611969) (lf 127558113624156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 499725) (lf 131956429316192) (lf 499725) (lf 499725)) (node (lf 14966972615) (lf 1117024664016584800) (lf 14966972615) (lf 14966972615)) (node (lf 16846282987) (lf 693631311247785996) (lf 16846282987) (lf 16846282987)) (node (lf 3490079) (lf 9445669804630327558180) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1153029265336860714) (lf 1138823)) (node (lf 385065) (lf 139654083993726) (lf 385065) (lf 385065)) (node (lf 15101206729) (lf 1112497968739041288) (lf 15101206729) (lf 15101206729)) (node (lf 13503516619794991923246) (lf 882782497342308364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 8191345275000580702288) (lf 9961593105863866925062)) (node (lf 33539064422427) (lf 131954818383900) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 1112496871106445348) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 7305649321597894688782) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607389) (lf 783718703467708456) (lf 14832607389) (lf 14832607389)) (node (lf 9371810785588751483038) (lf 1080987067146305576) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490653) (lf 78074452492296) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180221) (lf 127554355527716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 1008913531800387648) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249731208) (lf 9150593972437638709312) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9076870068535266164902) (lf 8117504215927661133832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 1044919782924959770) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 1071977664975962154) (lf 4630814725)) (node (lf 11363716797751741530148) (lf 1008916277895102488) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241820741) (lf 1112503466565697548) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762366017710) (lf 8117450174931155845132) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 954846693215076376) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 9150620974244193681436) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928845) (lf 135803645329450) (lf 123709890928845) (lf 123709890928845)) (node (lf 974935) (lf 8560136005003482988558) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 1116985075893731368) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 1008916279371497518) (lf 1630403) (lf 1630403)) (node (lf 15772442787) (lf 114358336749576) (lf 15772442787) (lf 15772442787)) (node (lf 9335178535360133824700) (lf 114361826410556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 89464347826474012186542088) (lf 126457260564582) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925339) (lf 131956429357152) (lf 1925339) (lf 1925339)) (node (lf 132506789404841) (lf 78074720927756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 846766893926006820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3293533) (lf 8560280145480326545468) (lf 11208302727)) (node (lf 1466535) (lf 8264898035527627112476) (lf 1466535) (lf 1466535)) (node (lf 122609976533143) (lf 936847138313863182) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 8781587004781436207116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261038683667218440) (lf 878300893853155356) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187741) (lf 1080959579355201576) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 1112519962998456388) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 8781587005880947834894) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581209) (lf 1116988374428614702) (lf 1581209) (lf 1581209)) (node (lf 8412670170696942895236) (lf 1080966177230372916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 7674584199774221926408) (lf 130307766132933) (lf 130307766132933)) (node (lf 140203773386943) (lf 120959567364166) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 499755) (lf 1135023667417153620) (lf 499755) (lf 499755)) (node (lf 7449747535) (lf 1080987070099095636) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 9395585036) (lf 1925227) (lf 1925227)) (node (lf 3244303) (lf 8191237164420267802660) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490266249) (lf 3211631) (lf 8781695121958818873412) (lf 13490266249)) (node (lf 8120705081) (lf 9150395794262824747036) (lf 8120705081) (lf 8120705081)) (node (lf 1549304248956272724) (lf 16577511494) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056419) (lf 84671925010446) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 963880282695057448) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 1071984262045827123) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9372081034554964132026) (lf 103364428267546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905424130211) (lf 1135014320561684532) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 7231970428395444469768) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926620958785) (lf 127558247841886) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7315169293) (lf 1135030264486920288) (lf 7315169293) (lf 7315169293)) (node (lf 14966972559) (lf 9372063005305799114848) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091627) (lf 8191048000041778364428) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309873) (lf 9445723847825856102436) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 891816085010481194) (lf 90117)) (node (lf 3154436111) (lf 1117018065000661092) (lf 3154436111) (lf 3154436111)) (node (lf 184724396580942) (lf 1144046262183510118) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590605) (lf 738667307521572876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 221195) (lf 3359091) (lf 8191345269503022563398) (lf 221195)) (node (lf 12416622761) (lf 1080966175619760156) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 15570722920) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 108861181181966) (lf 1728691) (lf 1728691))) (node (node (lf 1279072875734867994) (lf 783713205909569566) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8523341855) (lf 1117002670025932840) (lf 8523341855) (lf 8523341855)) (node (lf 6510338141) (lf 630578717441228808) (lf 6510338141) (lf 6510338141)) (node (lf 70926889361469) (lf 127553684439066) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125906229436549) (lf 1008908580441292858) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 1135039059975962682) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002353) (lf 140753058660456) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1062958370958917674) (lf 1335435)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 12013633548) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 1044912086343565324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722761) (lf 3408255) (lf 8781695128555888640080) (lf 9597722761)) (node (lf 855787295844221082) (lf 9298113862040845713436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718556701) (lf 1071955128611618852) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 9445471634152094990350) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575613) (lf 1080990365681238056) (lf 12953575613) (lf 12953575613)) (node (lf 141302345474257) (lf 8117206978352254140424) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653533) (lf 13153894442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419399) (lf 1116998270033264704) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 1144046259633373248) (lf 1695949) (lf 1695949)) (node (lf 66527500754985) (lf 8560280116893024223240) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 8560181047596826542106) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1153049056546455594) (lf 13221601413)) (node (lf 1098979476296319140) (lf 1080980469002698776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120960574963908) (lf 1062947927746248716) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192107241) (lf 9445615748240659480588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 4362575925) (lf 9372062967922403770396) (lf 4362575925) (lf 4362575925)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 8781532962685419290638) (lf 2039929) (lf 2039929))) (node (node (lf 1302681) (lf 878300895061114926) (lf 1302681) (lf 1302681)) (node (lf 1459212463387459588) (lf 1080980470479093806) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 57731139018789) (lf 130851011411976) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023726655) (lf 130854501072956) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 128105521160357) (lf 138551888470140) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832771277) (lf 131956697792612) (lf 14832771277) (lf 14832771277)) (node (lf 132506789388489) (lf 7231763265011608305676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 999889283538305060) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 9445624786226239815748) (lf 13355901063)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 12013830180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007715) (lf 8781641047976964751372) (lf 1007715) (lf 1007715))) (node (node (lf 85232590831888008332066826) (lf 109961632899100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472885) (lf 8264952085320225423400) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025195735) (lf 1112510067527876678) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833435) (lf 8781641049076476379150) (lf 8523833435) (lf 8523833435))) (node (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 954873084245606452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134706081079493) (lf 9445471630853560107016) (lf 134706081079493) (lf 134706081079493)) (node (lf 9408965512754617893054) (lf 120960238452816) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7315218469) (lf 131955758227542) (lf 7315218469) (lf 7315218469)) (node (lf 7449862223) (lf 8412724221582542372950) (lf 7449862223) (lf 7449862223)) (node (lf 7449960547) (lf 120955675049996) (lf 7449960547) (lf 7449960547)) (node (lf 3408153) (lf 8117459195324550135844) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 891820483057057834) (lf 548871)) (node (lf 131403384938639) (lf 1117019164512288870) (lf 131403384938639) (lf 131403384938639)) (node (lf 22549364817) (lf 806221308240166920) (lf 22549364817) (lf 22549364817)) (node (lf 1135039063399416012) (lf 7674584201973245181964) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1269899) (lf 3375481) (lf 9445723866517553774662) (lf 1269899)) (node (lf 12953526425) (lf 900825489059872796) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 15972810803) (lf 14832853147) (lf 14832853147)) (node (lf 8121131109) (lf 127552879132686) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684861595) (lf 963877533244899358) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 8265096200508301541416) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 7674476113383164837896) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 11006197796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412526037914533249156) (lf 1116999922454822970) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 1117002671636545600) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143526599) (lf 9445615746041636225032) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969569) (lf 738675004102967322) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1044949469739221034) (lf 1597603)) (node (lf 1482931) (lf 1080949682676662296) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 98415686270988) (lf 14698602707) (lf 14698602707)) (node (lf 132507191861423) (lf 7231970430594467725324) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1712271) (lf 3277185) (lf 8781650099156684619868) (lf 1712271)) (node (lf 1126004372998078618) (lf 9150593952646429409308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492372788973043740) (lf 135802302988330) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547861) (lf 936826793187688462) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095707) (lf 963877533915988008) (lf 12819095707) (lf 12819095707)) (node (lf 17248559293) (lf 9372062974519473537064) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942032) (lf 9445372551661757775880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527037) (lf 14898937898) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 1144019867797536832) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 1008922878186094676) (lf 1679499) (lf 1679499)) (node (lf 1621361843598295080) (lf 8781650052977196253192) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506747171700928) (lf 8191345245313766752282) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 8117450201319434911804) (lf 1543577607)) (node (lf 93696104730989123072213014) (lf 1080987066072563736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134155184283844) (lf 12013649934) (lf 134155184283844) (lf 134155184283844)) (node (lf 132507192074449) (lf 8560181039900245147660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 1116976279800709144) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 1080959578684112926) (lf 8389140541) (lf 8389140541)) (node (lf 9298167940976811278492) (lf 936856486645727300) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955258445950943288) (lf 8560181040999756775438) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15101075615) (lf 954858787842981934) (lf 15101075615) (lf 15101075615)) (node (lf 125908377215173) (lf 9298167915131978907694) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132963) (lf 6936669400828223897608) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457101795695841518534718) (lf 120959433146436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1044936279962468516) (lf 1008922877850550356) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758931085) (lf 136355549610104) (lf 13758931085) (lf 13758931085)) (node (lf 128108474212521) (lf 8190993956846249820172) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178765) (lf 7231970443788607258660) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496369373188) (lf 3359079) (lf 8560280149878373056580) (lf 1188963496369373188)) (node (lf 1515577) (lf 1080959578549895196) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 1466410) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 8781650055176219508748) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 963856091493089308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1135012671898730676) (lf 1080966176425066536) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862863) (lf 990906279244038224) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980599003) (lf 9445732842930482954254) (lf 16980599003) (lf 16980599003))) (node (node (lf 1017911383462019235) (lf 963877534721294388) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127007083520135) (lf 1080987067951611956) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041039229124) (lf 936823494652805128) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841345) (lf 130855843250256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 499749) (lf 1026943873429831776) (lf 499749) (lf 499749)) (node (lf 14966989007) (lf 1080989269927690336) (lf 14966989007) (lf 14966989007)) (node (lf 15906726115) (lf 130851279847436) (lf 15906726115) (lf 15906726115)) (node (lf 3391773) (lf 8117504231320823922724) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1044942872669356074) (lf 1204357)) (node (lf 130853629116558) (lf 136355549569144) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101206733) (lf 806234502379896840) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324327) (lf 8781388846397831544844) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918820095354028164) (lf 3539321) (lf 9445777909713082318918) (lf 918820095354028164)) (node (lf 16711622809) (lf 9298023790048298139676) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 98417296883748) (lf 14698569883) (lf 14698569883)) (node (lf 8389566549) (lf 738668407033200654) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 9150548923247225389096) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 8707493781512778776584) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 114360215797796) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 8560226109437932765320) (lf 9150548936441364922432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266394310) (lf 8707754990291166740488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358772929) (lf 8707601877799440515098) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 999920069864292394) (lf 2483101701)) (node (lf 1482805) (lf 9150395792063801491480) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 891811141905858572) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 8781496932788888633356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1712265) (lf 878294296514854936) (lf 9445777922907221852254) (lf 1712265)) (node (lf 35738222026781) (lf 1080989265364287516) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 135802974158890) (lf 139103053766869) (lf 139103053766869)) (node (lf 991351) (lf 1062927584633110542) (lf 991351) (lf 991351))) (node (node (lf 12819095695) (lf 1035935127954047016) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 15369789603) (lf 103363220307976) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345131196) (lf 17180917802) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833158153) (lf 123158725222496) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 1008923977697722454) (lf 1695883) (lf 1695883)) (node (lf 128108608659625) (lf 9445777875628221857800) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482761497348356702400) (lf 8707908122574102265882) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 8117459208518689669180) (lf 4764852231)) (node (lf 1515671) (lf 6862945485923151052828) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 882803942785318926) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7895918115861830975622) (lf 878288799225069596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 1080987066475216926) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 1112516664463523908) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284712) (lf 8117504219226196017166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1581213) (lf 131953073414190) (lf 1581213) (lf 1581213)) (node (lf 8412670172896167502018) (lf 1144046258425413678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 6936714436824497684488) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887615) (lf 130855037943876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3959808043) (lf 131955624009812) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1144050658216755320) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 9445372553860781031436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326221) (lf 7305793448880598712356) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11342520455) (lf 3228009) (lf 8781650085962545086532) (lf 11342520455)) (node (lf 8120639541) (lf 7084360458003596869660) (lf 8120639541) (lf 8120639541)) (node (lf 6510256153) (lf 13154803780) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 9445777877827245113356) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 131951865454620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1135012671898681500) (lf 9150449844055423057960) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202699579551) (lf 1153035865829670992) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 9445804900524521013262) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 1035935128759353396) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 1144046258828066868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 1062924286098227208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590881) (lf 129757136912476) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 892989) (lf 1117015862219309152) (lf 892989) (lf 892989)) (node (lf 16040714439) (lf 1135039062526099552) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 7231817308207136849932) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 8191345250811324891172) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 936857579513495594) (lf 1204359)) (node (lf 532527) (lf 139654084452478) (lf 532527) (lf 532527)) (node (lf 16174948553) (lf 1044933528968298504) (lf 16174948553) (lf 16174948553)) (node (lf 13503584176538449985582) (lf 891789696731267084) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 8707854109065387671632) (lf 9961593105864873598986)) (node (lf 94905178124558541550665754) (lf 1117002669220626460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 936847139790258212) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852433461) (lf 7674584203072756809742) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730829) (lf 878297596123529256) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 6051171642093026263048) (lf 15101321437) (lf 15101321437)) (node (lf 139105067049149) (lf 129753378816036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11342766215) (lf 1026927930309902400) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 9298167925027583557696) (lf 745551) (lf 745551)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 8117414153830718210074) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 1153042459476590634) (lf 9463472261)) (node (lf 103916265447589) (lf 1117002668952191000) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 1112510063635562508) (lf 7852433477) (lf 7852433477)) (node (lf 8855513644349823500462) (lf 8191237151226128269324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 1117024659453181980) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 127555362160682) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 8781496933888400261134) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 131954818531374) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 120955406614536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872510601273245884) (lf 120958896275516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 92919941079177) (lf 16107765899) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794187) (lf 1117015866312949856) (lf 1794187) (lf 1794187)) (node (lf 136904835915977) (lf 5682236762817187397644) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 882795691481841700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 8781641074365243818044) (lf 13355786375)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951430) (lf 1044933529370951694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837136) (lf 9445669791436188024844) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268893321) (lf 837755301926486044) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472891) (lf 9150368779262130241576) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 1153029268759904324) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315186360) (lf 9445669792535699652622) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1843353) (lf 1116999921649516590) (lf 1843353) (lf 1843353)) (node (lf 8412670172895966150788) (lf 9297996781644673400884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 8117306057544056471560) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106334) (lf 127556637229126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352269) (lf 1144030866671910996) (lf 352269) (lf 352269)) (node (lf 5436465167) (lf 9150593983432754987092) (lf 5436465167) (lf 5436465167)) (node (lf 7449976939) (lf 103363488743436) (lf 7449976939) (lf 7449976939)) (node (lf 3260687) (lf 8707745998485074772004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261243017) (lf 3260783) (lf 8117504250012521594950) (lf 110512261243017)) (node (lf 3825541145) (lf 9297969746852769595420) (lf 3825541145) (lf 3825541145)) (node (lf 1549304248956256280) (lf 13960110160) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 1134992877333479452) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 1008916278968844328) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 5239505895649074839560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2072701) (lf 107762474844186) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436579) (lf 1144021519816441908) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 1008916280176803898) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 7305757404690416893960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 14167680482238421270592) (lf 129757271130206) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 7315365901) (lf 1144037459983581280) (lf 7315365901) (lf 7315365901)) (node (lf 16040714383) (lf 9372081019704308629600) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639781) (lf 8559982881516640485388) (lf 139104127639781) (lf 139104127639781)) (node (lf 3375413) (lf 8781650068370359042084) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 990895278289027114) (lf 155653)) (node (lf 4228243471) (lf 1135032463510175844) (lf 4228243471) (lf 4228243471)) (node (lf 22549241934) (lf 1135043461646352504) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007368016167116) (lf 6936714439023520940044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 352267) (lf 3391859) (lf 8560280150977884684358) (lf 352267)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 16577790056) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 114358739402766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020038606860) (lf 864777999202385950) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575611) (lf 1135017068535447592) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 6936606350433440595976) (lf 53332690051153) (lf 53332690051153)) (node (lf 68726792364093) (lf 129752707727386) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 810740302977712260) (lf 1008913531397734458) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128106595147913) (lf 954873085050912832) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777095) (lf 8117450172732132589576) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 130857722298476) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1153030364848504874) (lf 1597579)) (node (lf 483379) (lf 1144052853146370172) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 16577036300) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1062926485121482764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171597) (lf 3441023) (lf 9445777915210640457808) (lf 1171597)) (node (lf 1126004373065261234) (lf 1080981568782778396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441861204) (lf 1153019921904435236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549861) (lf 846754799298101262) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399830) (lf 109964250382376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559295) (lf 1117024660258488360) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 8559928836122088685576) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653501) (lf 13288128554) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503581351) (lf 1116999922857476160) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 9298276011418640646208) (lf 1679555) (lf 1679555)) (node (lf 66527500738601) (lf 8707854069482969071624) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 8707755000186771390490) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 1153051255569743914) (lf 13221798021)) (node (lf 1098981675319574692) (lf 9150539907251877609496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283858) (lf 1071955127001006092) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363565) (lf 7674737324360576057356) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977629) (lf 9372080982320913285148) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 990895284127760444) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034805) (lf 9445615749340171108366) (lf 8658034805) (lf 8658034805))) (node (node (lf 12953313433) (lf 864786795295408174) (lf 12953313433) (lf 12953313433)) (node (lf 1459221259480481796) (lf 9371900848231422787630) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930162274341) (lf 140746616209416) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023595583) (lf 140750105870396) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 128104447385737) (lf 139651400097918) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 1117018065336205412) (lf 15906513101) (lf 15906513101)) (node (lf 132506789388457) (lf 7305550241306580729868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227913) (lf 1062939679261016100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3375461) (lf 8191291225207982391364) (lf 13356032135)) (node (lf 2023591) (lf 7084333436405832597532) (lf 2023591) (lf 2023591)) (node (lf 6510272597) (lf 11006828580) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 9445723834631716569100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 109964250284060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472861) (lf 1080962877890134056) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862875) (lf 1112511167039520838) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 9445723835731228196878) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1008916279774150708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081079461) (lf 846751500763217928) (lf 134706081079461) (lf 134706081079461)) (node (lf 2105473) (lf 122059750096976) (lf 2105473) (lf 2105473))) (node (node (lf 4093992973) (lf 1117010368419266646) (lf 4093992973) (lf 4093992973)) (node (lf 6375989263) (lf 1080987070233313366) (lf 6375989263) (lf 6375989263)) (node (lf 8255299691) (lf 122055186694156) (lf 8255299691) (lf 8255299691)) (node (lf 3490073) (lf 8707755005684329529380) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 936856480001851434) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 1135033563021803622) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085573321) (lf 1112466082901360648) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135037413930598604) (lf 8117306059743079727116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 3408249) (lf 8560289158177139441734) (lf 1155085)) (node (lf 16711688377) (lf 7822284264148849655836) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 8121131093) (lf 129751902421006) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345243) (lf 1008913529518686238) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 1080980470076440616) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 8117197971152999383048) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672121417788) (lf 103365099356196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1026919682161262724) (lf 1135014320964337722) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 1135017070146060352) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526567) (lf 8117459179931387346952) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304358969537) (lf 7231862351899992031258) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1062963868517138474) (lf 7158066364012550996100)) (node (lf 1532083) (lf 900812294651707416) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 135799081615372) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 7305757406889440149516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155209) (lf 3309953) (lf 9445732885811436437596) (lf 1155209)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441811996) (lf 107764152565802) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547829) (lf 990869989521440782) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966579355) (lf 1008898684836642856) (lf 14966579355) (lf 14966579355)) (node (lf 17248559289) (lf 9372080988917983051816) (lf 17248559289) (lf 17248559289)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483)) (node (lf 139104664395965) (lf 15570108458) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2751782921) (lf 1144021520621748288) (lf 2751782921) (lf 2751782921)) (node (lf 1695939) (lf 131955624050772) (lf 1695939) (lf 1695939)) (node (lf 132506789404901) (lf 9445732839631948070920) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171569856) (lf 8560280126788628873242) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 8560172059089269456956) (lf 2617319431)) (node (lf 1515699) (lf 9150593950447406153752) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 16577052686) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 8707754992490189996044) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311901) (lf 900822190659158046) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 999906881429028932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283625) (lf 8707754993589701623822) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286297) (lf 954870335063883822) (lf 1286297) (lf 1286297)) (node (lf 117111478853765) (lf 9371954891426951331886) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 7305604282303086018568) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358985967) (lf 122058944790596) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1044928033423917192) (lf 1026937276360065108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906611405) (lf 138554572865660) (lf 15906611405) (lf 15906611405)) (node (lf 136905372803273) (lf 8559928838321111941132) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 7305757420083579682852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188972292462395396) (lf 3408231) (lf 8707854102468317904964) (lf 1188972292462395396)) (node (lf 4362543157) (lf 9150368772665060474908) (lf 4362543157) (lf 4362543157)) (node (lf 6510272537) (lf 2023466) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 9445732841830971326476) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 963877533110681628) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298023808194401697948) (lf 9371783751342576058408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 999913478498795600) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980598971) (lf 8781695092272004923406) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 1008905281906409524) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 9298167918430513791028) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 990866690986557448) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023808609) (lf 140751448047696) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 303117) (lf 1035951072684589152) (lf 303117) (lf 303117)) (node (lf 16040730831) (lf 1080990369439334496) (lf 16040730831) (lf 16040730831)) (node (lf 16846266603) (lf 140746884644876) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 8191291207615796346916) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1062957271447273514) (lf 1335429)) (node (lf 130854635823246) (lf 138554572365948) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948557) (lf 98415417835528) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 9445471633052583362572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3187075) (lf 9445795924111591833670) (lf 1171471)) (node (lf 9150449853405299277976) (lf 954873082634993692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 846775147242684452) (lf 16846119067) (lf 16846119067)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 1134993976845107230) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 8412724196293774934056) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 8781280757807751200776) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768189) (lf 120957285662756) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 1044945627757707400) (lf 8412724209487914467392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266394278) (lf 8781541966586139164680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751857) (lf 882790193923702810) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 1044956066809085994) (lf 4630585349)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933445) (lf 1112497969007476748) (lf 5704933445) (lf 5704933445)) (node (lf 140203773255855) (lf 7305793435686459179020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114358739894408) (lf 878307490654584856) (lf 9445795942803289505896) (lf 114358739894408)) (node (lf 68723839311931) (lf 9150611967044938924060) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 114361222430762) (lf 121510733455517) (lf 121510733455517)) (node (lf 1040503) (lf 1071934784022069262) (lf 1040503) (lf 1040503))) (node (node (lf 14966579343) (lf 131952670761000) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 1080969475362652206) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 107761266884616) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345000124) (lf 107764756545596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112224777) (lf 123158725681248) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 1117010368754810966) (lf 1794243) (lf 1794243)) (node (lf 136905372803303) (lf 9445795890026731372552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 9445777885523826507802) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 8560181066288524214332) (lf 9597689991)) (node (lf 2023609) (lf 7084306414808068325404) (lf 2023609) (lf 2023609)) (node (lf 122609976631447) (lf 891811142040076302) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419314385) (lf 8191291194421656813580) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253401) (lf 756690508633669660) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 6641611585233067819048) (lf 8389107741) (lf 8389107741)) (node (lf 53332690001951) (lf 1062957276212330564) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445854497302812360888) (lf 8191291195521168441358) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1843357) (lf 131953072824366) (lf 1843357) (lf 1843357)) (node (lf 7822338331541218279556) (lf 7084387492795500675124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 7231862342004387381256) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358756543) (lf 140750642741316) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 90068884532267569981440010) (lf 1117009265149542484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052579048063144) (lf 84671790792716) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162383) (lf 7674728330355460833316) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11342651529) (lf 3309929) (lf 9445732872617296904260) (lf 11342651529)) (node (lf 4362543145) (lf 900818891990007836) (lf 4362543145) (lf 4362543145)) (node (lf 8120868889) (lf 16577495108) (lf 8120868889) (lf 8120868889)) (node (lf 2023635) (lf 9445795892225754628108) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 131954482839580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 9371810772940340330536) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 1071978769118249054) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846250171) (lf 90170288537626) (lf 16846250171) (lf 16846250171))) (node (node (lf 6778429477) (lf 131954483036212) (lf 6778429477) (lf 6778429477)) (node (lf 8486430125394151096454) (lf 8265006138411358617658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1071931485487185928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889590849) (lf 130856648556636) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 892941) (lf 1117015865977405536) (lf 892941) (lf 892941)) (node (lf 13893165199) (lf 1144046261780856928) (lf 13893165199) (lf 13893165199)) (node (lf 68726792478821) (lf 7305604284502109274124) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522857) (lf 8707854084876131860516) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 990900775847247914) (lf 1335431)) (node (lf 4362461225) (lf 1135043454868357240) (lf 4362461225) (lf 4362461225)) (node (lf 16175079633) (lf 1112516660436992008) (lf 16175079633) (lf 16175079633)) (node (lf 13503584176538181550126) (lf 936825693676060684) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11745222791) (lf 3539325) (lf 8781641085360360095824) (lf 11745222791)) (node (lf 105016045559963) (lf 1135017067730141212) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 1112503468176310308) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980582645) (lf 8117306060842591354894) (lf 16980582645) (lf 16980582645))) (node (node (lf 990895282651873420) (lf 878300894658461736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575997) (lf 9298167911833444024360) (lf 8657575997) (lf 8657575997)) (node (lf 141302345490641) (lf 639585916695986184) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719085) (lf 130852890460196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503532199) (lf 1035935129564659776) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9371954901322555981888) (lf 876623) (lf 876623)) (node (lf 1908841) (lf 8707800026287440527368) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 8560136011600552755226) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 1044957166320730154) (lf 11074084997)) (node (lf 134702859460773) (lf 1144024266716463128) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785989) (lf 999897532962947084) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762365821102) (lf 8560172032700990390284) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 945853788618670227) (lf 963877532842246168) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4094124061) (lf 1135039057962696732) (lf 4094124061) (lf 4094124061)) (node (lf 123709890928797) (lf 129754385449002) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 7305793436785970806798) (lf 2089207) (lf 2089207))) (node (node (lf 1302685) (lf 1135014319756378152) (lf 1302685) (lf 1302685)) (node (lf 1859779) (lf 1117002670428586030) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 122054918258696) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 122058407919676) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 16107765955) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925259) (lf 1135030264822464608) (lf 1925259) (lf 1925259)) (node (lf 136904835915945) (lf 6051171644292049518604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 891802890870800420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 8781695117560772362300) (lf 10134610055)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 1071955127135223822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731804368) (lf 8191345237617185357836) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12416393353) (lf 878304192388087836) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665309) (lf 9297942731852075089960) (lf 103916399665309) (lf 103916399665309)) (node (lf 105784551419033653416149022) (lf 1153057307447263300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 8191345238716696985614) (lf 2056315) (lf 2056315))) (node (node (lf 15101075609) (lf 1135002772938129454) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 8191093033839028895752) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099734106302) (lf 129755660517446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 892971) (lf 1008923977362178134) (lf 892971) (lf 892971)) (node (lf 6375989319) (lf 1117024663211278420) (lf 6375989319) (lf 6375989319)) (node (lf 7315742819) (lf 107761535320076) (lf 7315742819) (lf 7315742819)) (node (lf 3293455) (lf 8781532974780047196196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8560226107782356140102) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 9371756723147742019612) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 16577593424) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 9529802766) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 1026930677478359080) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 76974940848136) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889607277) (lf 108861986488346) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99517145063557) (lf 878307492936286266) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147973) (lf 131954818629690) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214755541699262988326) (lf 8117414143935113560072) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 14167680482238152835136) (lf 140752387571806) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1080990369707769956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 8707556834106585333772) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391797) (lf 9445732855025110859812) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 1062952873400696874) (lf 548869)) (node (lf 7449468943) (lf 1144039662764933220) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 1144050660901109880) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135039063399416036) (lf 7231862344203410636812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155211) (lf 3473779) (lf 8707854103567829532742) (lf 1155211)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 15839158380) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 120955809267726) (lf 2007157) (lf 2007157))) (node (node (lf 1279072875734867980) (lf 878307491057238046) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575599) (lf 1144024267790204968) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 7231754255613330292744) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419804) (lf 130852219371546) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682362613922) (lf 1035935129162006586) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107132035269) (lf 1008916280579457088) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 140753327095916) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3293509) (lf 990906273405468714) (lf 1335443)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 806229005090111500) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 1071933684510441484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171593) (lf 3473791) (lf 9445795929609149972560) (lf 1171593)) (node (lf 9224227824150620029082) (lf 8412724189696705167388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 1153057305299779620) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549845) (lf 882783596853936142) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671579287) (lf 954855489308098600) (lf 10671579287) (lf 10671579287)) (node (lf 12953559225) (lf 1144046258022760488) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 8707502788712033533960) (lf 17248821469) (lf 17248821469)) (node (lf 141304224522429) (lf 13959299114) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515783) (lf 1135012668542779456) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 9372062987713613070400) (lf 1794253) (lf 1794253)) (node (lf 1621353597059760168) (lf 9445723832432693313544) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141303419248833) (lf 8117504225823265783834) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 882795696314450053) (lf 3244369) (lf 1153052355081388074) (lf 882795696314450053)) (node (lf 466967) (lf 8265105198911463276568) (lf 466967) (lf 466967)) (node (lf 134154714497220) (lf 1153019920293822476) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192107217) (lf 8117459182130410602508) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429659287) (lf 131951597019160) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 1080956280149180446) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 891820490371940420) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658034793) (lf 7674737325460087685134) (lf 8658034793) (lf 8658034793))) (node (node (lf 1581215) (lf 878307492130979886) (lf 1581215) (lf 1581215)) (node (lf 11953940565910645915652) (lf 1080987067548958766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 107598678076773038304280612) (lf 6051225685288554807304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634747966) (lf 108864805060676) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128105521160329) (lf 963886881576763476) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738501) (lf 131956832010342) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899593) (lf 7674485122781442850828) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 1071946878649974820) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 8707800059272789360708) (lf 7305658333200028598407)) (node (lf 2023575) (lf 900815593455075356) (lf 2023575) (lf 2023575)) (node (lf 8120885333) (lf 16577232932) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 8560289126291302236172) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 954848892238331932) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100905971869) (lf 900822191330246696) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 1112519963132674118) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 8560289127390813863950) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 109964250480692) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 131954818580532) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 882780298319052808) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023841401) (lf 127557308317776) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 7315365931) (lf 1135024766928781398) (lf 7315365931) (lf 7315365931)) (node (lf 7449731087) (lf 9150593984532266614870) (lf 7449731087) (lf 7449731087)) (node (lf 7449960491) (lf 127552744914956) (lf 7449960491) (lf 7449960491)) (node (lf 3162395) (lf 8781541981979301953572) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 990899676335603754) (lf 1106053)) (node (lf 104465350049934) (lf 1144040762276560998) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448521) (lf 12013600776) (lf 14027448521) (lf 14027448521)) (node (lf 1135039063399366860) (lf 8191093036038052151308) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1206980094170578948) (lf 3449251) (lf 9445732873716808532038) (lf 1206980094170578948)) (node (lf 12416524441) (lf 8265006121918684200988) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 936847139119169562) (lf 16846151899) (lf 16846151899)) (node (lf 8121131061) (lf 130851414065166) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186381) (lf 131954482855966) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 9150539916047970631720) (lf 12819325087) (lf 12819325087)) (node (lf 6510321745) (lf 8190984947447971807240) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792886373586534460) (lf 107763145932836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1026919682362613892) (lf 1144021520219095098) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1044949476249747652) (lf 1144024269400817728) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304358904033) (lf 7674584209669826576410) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1071971067906097194) (lf 1089541)) (node (lf 1466531) (lf 900815593186639896) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 846775145632071692) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 8117414146134136815628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026907785) (lf 702645114081869848) (lf 8707908158857985982556) (lf 14026907785)) (node (lf 35738222026805) (lf 9371954881531346681884) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890978005) (lf 135802839924778) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443416757) (lf 999877188910399502) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546511) (lf 1008913530189774888) (lf 10671546511) (lf 10671546511)) (node (lf 1153027620231151800) (lf 8264979110216524578862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 90169080578056) (lf 7181492323) (lf 7181492323)) (node (lf 139104127525053) (lf 15838576682) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2751766537) (lf 116561655914580) (lf 2751766537) (lf 2751766537)) (node (lf 1794255) (lf 1117009269243183188) (lf 1794255) (lf 1794255)) (node (lf 136904835916005) (lf 8707908112678497615880) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506746634698944) (lf 9445723842328297963546) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764803079) (lf 3227993) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 1564857) (lf 1144046256949018648) (lf 1564857) (lf 1564857)) (node (lf 5839151175) (lf 806234502782550030) (lf 5839151175) (lf 5839151175)) (node (lf 141303419347177) (lf 8781541968785162420236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 4094074909) (lf 1080969474288910366) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 1112511166905303108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905641238713) (lf 8781541969884674048014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953297049) (lf 1008913530592428078) (lf 12953297049) (lf 12953297049)) (node (lf 125907571875973) (lf 1117024660661141550) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425509) (lf 9445426594857286320136) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985951) (lf 127556503011396) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1044936279962468488) (lf 1035944475614822484) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738445) (lf 139654084493438) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803241) (lf 8707502790911056789516) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244301) (lf 8117414159328276348964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972293469052934) (lf 3457383) (lf 9445723865418042146884) (lf 1188972293469052934)) (node (lf 3825639465) (lf 9297942725255005323292) (lf 3825639465) (lf 3825639465)) (node (lf 8120885273) (lf 12617932860) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 8707908114877520871436) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1135012671898730652) (lf 8265006128515753967656) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140202699612375) (lf 1044949474772582480) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816747) (lf 9445777878926756741134) (lf 17114816747) (lf 17114816747))) (node (node (lf 3557105701) (lf 1008913530995081268) (lf 3557105701) (lf 3557105701)) (node (lf 127008023044231) (lf 1117024661063794740) (lf 127008023044231) (lf 127008023044231)) (node (lf 8707908163813707907236) (lf 999873890375516168) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023808577) (lf 122060555403356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 892965) (lf 131956428857440) (lf 892965) (lf 892965)) (node (lf 14027448463) (lf 9150621011627589025888) (lf 14027448463) (lf 14027448463)) (node (lf 16040943843) (lf 6051225687487578062860) (lf 16040943843) (lf 16040943843)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1071964470836232234) (lf 1597573)) (node (lf 1071961176664227982) (lf 138554572824700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 882803942382665736) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503584176538450182222) (lf 846753699786473484) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9445804931310846591046) (lf 9961593097067773902854)) (node (lf 1531963) (lf 1008916278163537948) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 882803944261713956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564565) (lf 7231862345302922264590) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345229) (lf 1144021518340046878) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 8486511172588747358248) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212113) (lf 9445363544462503018504) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067180253) (lf 122056797306916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11342766243) (lf 1008911878976176192) (lf 11342766243) (lf 11342766243)) (node (lf 1044949476249747592) (lf 1080987068756918336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076843046387410583718) (lf 9445624753240890982408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 936833390257455130) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 1062970465587003434) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 963880281621315608) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995625029) (lf 936847138179645452) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017742) (lf 7674728317161321299980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 109964250251288) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 1080990364875931676) (lf 4094124085) (lf 4094124085)) (node (lf 139103053766813) (lf 114357195898922) (lf 139103053766813) (lf 139103053766813)) (node (lf 974951) (lf 1152999578522697742) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 131954482937896) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 954873083842953262) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 108860778528776) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513899808129212) (lf 108864268189756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7046766601) (lf 125357748936804) (lf 7046766601) (lf 7046766601)) (node (lf 1925315) (lf 1144031966519083094) (lf 1925315) (lf 1925315)) (node (lf 132506789404873) (lf 9445804897225986129928) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227907) (lf 9445795899922336022554) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 8781541995173441486908) (lf 10134560903)) (node (lf 1564851) (lf 900812294920142876) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 1112497969141694478) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 8560226075896518934540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910025) (lf 878294296783290396) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187765) (lf 8264925063722461151272) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 1112518863486812228) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 8560226076996030562318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15101075613) (lf 131954482987054) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 8264979113515059462196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081112293) (lf 7305649318299359805448) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824415) (lf 114362497499206) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 352293) (lf 1117009268907638868) (lf 352293) (lf 352293)) (node (lf 6376005711) (lf 9150548947436481200212) (lf 6376005711) (lf 6376005711)) (node (lf 9150666052578913616040) (lf 90169349013516) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211535) (lf 8117450188125295378468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490135177) (lf 3162479) (lf 8707908145663846449220) (lf 13490135177)) (node (lf 4362543129) (lf 8264952078723155656732) (lf 4362543129) (lf 4362543129)) (node (lf 8120967193) (lf 13289021510) (lf 8120967193) (lf 8120967193)) (node (lf 2023603) (lf 9445804899425009385484) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 954873083440300072) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 1062977067421630568) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846119099) (lf 10335109146) (lf 16846119099) (lf 16846119099))) (node (node (lf 99517145063587) (lf 1116999922052169780) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 1080969476167958586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1152996279987814408) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 140752253354076) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4093943821) (lf 1135030260728823904) (lf 4093943821) (lf 4093943821)) (node (lf 16040845519) (lf 9298276029010826690656) (lf 16040845519) (lf 16040845519)) (node (lf 8389501029) (lf 7674539165976971395084) (lf 8389501029) (lf 8389501029)) (node (lf 3195179) (lf 8781641061171104284708) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 999907975236206634) (lf 1597575)) (node (lf 532521) (lf 1135043458626453624) (lf 532521) (lf 532521)) (node (lf 8855446076609906966728) (lf 806222408020246540) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192090855) (lf 990868890009813004) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11745353871) (lf 3359103) (lf 9445723872015111913552) (lf 11745353871)) (node (lf 138001528627387) (lf 8265096193911231774748) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555767837) (lf 1112510065246175268) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114405) (lf 8191093037137563779086) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 878304193193394216) (lf 1302559) (lf 1302559)) (node (lf 8657575993) (lf 9371954888128416448552) (lf 8657575993) (lf 8657575993)) (node (lf 15101321425) (lf 7231763262812585050120) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719069) (lf 140748495257636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419427) (lf 131954281373760) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 1117024661869101120) (lf 876635) (lf 876635)) (node (lf 66527500755045) (lf 9445669789237164769288) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224555201) (lf 7674728324857902694426) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 1071978764487606314) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 7896161310237346398232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1112511163147206668) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762097385646) (lf 8707745985290935238668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 1008889888743620632) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1144046257217454108) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218701) (lf 130853897093162) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023655) (lf 8117450176030667472910) (lf 2023655) (lf 2023655))) (node (node (lf 12953313437) (lf 1144021519011135528) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 1144024268192858158) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 127552476479496) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023824991) (lf 127555966140476) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 128104447402121) (lf 136352864755832) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226382986) (lf 1144037464077221984) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 128108608430249) (lf 639588115719241740) (lf 128108608430249) (lf 128108608430249)) (node (lf 3383707) (lf 936838887815594020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3277151) (lf 8560181070686570725444) (lf 11208351879)) (node (lf 1564823) (lf 1080956280014962716) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 12013748250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153054011597586640) (lf 8560280119092047478796) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101165338640520) (lf 864776899690758172) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100906021045) (lf 9371729708147047514152) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 936857586157355078) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 8560280120191559106574) (lf 8523849851) (lf 8523849851))) (node (node (lf 1843393) (lf 1135014320159031342) (lf 1843393) (lf 1843393)) (node (lf 12027736550504854511682) (lf 1080969475765305396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134705812644005) (lf 8707601867903835865096) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099733975230) (lf 130855172161606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4093992997) (lf 1026938375871692886) (lf 4093992997) (lf 4093992997)) (node (lf 7449731143) (lf 1144046260975550548) (lf 7449731143) (lf 7449731143)) (node (lf 8255283307) (lf 108861046964236) (lf 8255283307) (lf 8255283307)) (node (lf 3326223) (lf 9445615761434799013924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3309935) (lf 8781587036667273412678) (lf 106507)) (node (lf 8120639513) (lf 7084387479601361141788) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 14765416540) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 103363622961166) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 1035937876733116456) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 5682227753418909384712) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 114359544709146) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229469349) (lf 109964250529850) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 1080987068354265146) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118569510) (lf 8560136001704948105224) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 14167680481138641207360) (lf 129757942218856) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 3154468879) (lf 1035953271707844708) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 1117024664285020260) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 8781343810401557757964) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424565) (lf 9445804912619148918820) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c61e391de80df01c4000806ea3c70f041c391d8a3bf0cdc8ef84c4a3c310fc21e91d2a3bf10fc21e91d4a2ff1b048bf51dd8c96107a8edc19904210a9611682a4a3b3195420f51d7852609a28c9c485232547568e983bea2fb1b048be51d38be217bc34251d1826a46b28e7c00f003a06228d6c521235947363ac84faa3971a9c34251c98dda0a928e3c33d0d094716144832ea387205c3e94855912e215222fc6c108bd470624284faa37f12143a8851909f546f60f981d9204546ee28a840aa3731b0435e84fea36f0e9c1d191b58d821af427a51b384b21a042ca45a78b4e0d128d8c60105e51b3e3678684a35f00c403651ad8ea213ea390c03f00f91c5638a87210d0946ae02d837f06e946a61078640a34f06941084325864a0cb413451a5874a0eac8d1c231045e00b28d0c1b71601467e71d919d83b640423fcc8610ff1466e09a84f6a15b466c85085090a1e42b2850d19b213e140c850519b8a1614542889098a333008400983d10125465e19c90cd04d20dd41bb819707660fc4016842d08b94656097813304d144ee0c990b689fb0f2c04944f989fa0ebc27c512787620ee427b46218c4e18841df511b81961172512c6bd0622449a3afc6bd0ebd287614881ce942b08ac14282409357022c151c22d0545269e50e8a15134e1d9c4d54a158ede1dd451249a3942a28423eac7d5112a1f02482c905122b268c89d911b13e52446129824f027524160a48905122a1dd448851938a36132a420c841074146464108844a31f1f4c40b884c85470c3c15146d78d761b5a587c6bb161d1f1644487c48db71aec14685cd0db5463635d86daa2a710cc262489fa2a6227a86cc6bb21b1462e14990d8a313173c8c2429b844a038414d5187844a0a6a450c8a1113d268e89d89a2a30b1aec14886d481c7120c09180e2a3071f5c410c897104146063509112a2f70ccc01b917b011d2c3e2e98b0ea2ff033c8bec42508bd45ee1a191798fa6205c4145177905e22243ec481b9036207444e47ff911e1ffa408c8a1102145d6189820ea2e703f477d51398b8a44e28b8c5b922d945be16f9110a2db06742cb516b860e45828b4c54b0d09448635d82912241459e35d85c90da9459635d9120a2c71a942fe8730a2c30664107515f8d760a4434e85cf0da9457633d8734a2b70c5431d515993de28443bc899ea27b1a9489e514785120c2c1974a4da28e293250cc9ef0eda28628a5c6a90485451e8a3914aa2a3040479f4805862245423dec7bd100908de1118236a2af1af4373875aa2ab08ac17182810d5209028a9c8a11115285650a8775133d1fce44087f2a2a3022c8a7c22d0de60aaa8a6c0e11e01452e4d5877913f545263528734848b08ac12251478eda1dbc4cb51458b86106c32f5143811644b6116912ca2831b9c399513f84560a04120513d8bfa1cca3fec7fd111944ee89d89f70eea265a89dc7730ef2269a89cc6a50bfa15ac89bc6790e6144d677c80fd1e7544ce3548734a2631aa43738734a25f1ef440d512d860a0a8a437c88110dd44ae35d869f2252094436a48838d761a8c14386d48f7f1efc4418664a25314c42cb47fd91361ff2893c6f30ebd201e3df8807049521ae450886aa24b3c542898f12a24706943128598a2431a7436a511f8cfa09a288ec6ad04851f9606982688f771eec3f250cb845a432a510c22d0d7a1bcc342423f845608fa121c22b0485287650e8a210ed6268a865c6f32195446e3bb8a1c842b1b9c3ae42138426097410a5119851e445e06380dea22b05940d45113884a111a39dc48b01e11cde39d86690e6d444611686ed0551443e36080c7084a1172886c6bb0d3e2912883c22d054524e635d91068e731a9c39c4927925a24e4238892696131aec584510b8d7e068429b85948aeb19a433d84448adf15bc335857495eb10e47434af395ea2bbc3b68af2a2131c8c3d984c5220f0a4435086d8980b2e7c602876b180d4416355856a90eb0a3c0e745a7904e169c3dcc7b910e9208e4448822a2070a240e7910184ba0cba589c28d0db50dd619c837496231aec587c2910db5293651089f30ee2268a0e8c1d104be1d82225c6c10c420efc21584ef0de2117412f875e8887110c336844a949308c406490cc83a31af422e867b0eb507360e6825103a1291614886d8948329045228a4908ca2932585c2930db52c2614986d8948f291c5898b1b08ca2c3a523ca471622119c5854a4788d611c45844a41947e291c2338a40947f11ac2388a3ea1ff147c27e50fd834a14c42ca50fb8d3e1b4a87cc0cf09e60c5c22e867b0ebd43de199853f006a0d1287ac87d10ad43ce01981b500d943c61e2802b00460fb4877c5e9077d43b62468684a1d71ca434250e98c8e17a430447f7912e1fda873c05321cb081c04c50e389220efa870c6510c11437e01c90dd835e436e027806ca1b31a7436b40998102026286bc89b110920ae44a882aa1ab092c3fd88a1100d434e0298098a19f0c5c37390cea1a322543ea47e781b609a2124c8950fcd091e123824906411c2e24e86930e15433e35e84ed0f0a1d7a866c6bf033a09a2865c3110555432618886f3054d431e1fd80a0a18b05e40c0802ca1871af431990c1834a166a600cc01217f168459250bd833a165285dc19d0b7e0da42cb50b9818e117285bc52d0af528ce13682771465) (ReplayFast.packedGroup 6 0x6242b28240a54f0d8c0fe85770c754a9637d84a4a5471ee42d552a188a20d82875c3cd077e132c2f690eaa53f480434285ed077d4a2632185e90ab64a2294ec5e7106d4a6e19b83c9077d4a66304860d0e46197294bc3e523914a3e1e4928ea52b17a48f7c3f30c8647ba93fc3e524fd4a4e14386d6a523009c0c4528f8ace47da946c28704814a2e1b1917721a54a262a79280a50f04a40505285879215442b1834b240213342fd83bea507124c342486790da219c2a35281879a18148fcc7290e2e48048fc8684a397109c8e5527f8246025a93ec71d0d0949ee1e692798e46181293bc3c906fe159c90a5275850609028e5c6eb239549ce022856706b549c63d987b124df1b9c3b1526d827a0282935c3110de61d8a8b4c55722d149a62988594a4cf151c4348664a4cb07fc86952638f021cd2930c3a307621822125c86f049512ae37d84aaa4bf109422e523387ce48ca92ec5e90c86182292dc1b700da485c1a1525987f213ea92bc6af14291f9e06e87e6a4ab11640695253a386023a928c82b103d493e2a18344a49b137442f8830a4970f242b1860d0d4e0d6a924c6a70e6948c641587c09133192444c87512461491e3a884f4819b0324066802ca48b434404b524388fa131c2198342a48304ac07a82a5103a19ec334923f888e133291ec6ab089148ee2c28370a1c70fdc871523986aa15b6355856ca46f016c01652358f8220ac1b0523380924392918c3b90c6d153e0b3854e86cb190427c8577089a0d92917c439068548b60b2802ca45715542b48684a453124444c52278ea21eba452c7b7114948962bc8362a44721fc41952218062023a90fc0370685487622890fea3e70fcc8f7c5850c7547460248096a39b0fcc1b9454f8a9e160429d51c9809202628dfc3f500c202828d6c6f306220a92071c20721a5002609180e30012025a8bdc5db040e186a89dc51b090a0fdc27d51098b0a0dd287fc05306c142fe1e39214a16f0f3488445a78666169a225c627089528fe33891ee915b0f5420248ab83e647ca44dc07f22f522661fb91ac912f0fec8e8489587ee4732071c08301c5223e35b913a91131abc223488787d643fa0e8c6bd03a1221623b8a3e91031adc85b457d8d6e15f22bfc6b70afd15ee35b857a86870ccc1a141d5810a07521a3c333068d0d061998340868b0ccc1a246cb8d661b2a3a4c6b50e911d2e35a874a8e8f1ad43a34365866a0d92073c08301cd039604180e486bf0cd41af4363866a0d8a43ec59f217d218e2cf8bca8137020404d4235844608d211cc2230471025e040809686c30cd41b0408f80fe023a40ec22d2391205e1fb91be8feb20743fa47b7911e1eda3efc8170fbd20de44b88368fdb218c3f64869910221a243bc89b110921ce44d889890cf226c43347eb91361faa430c8611159217643e88aa90a321f4428400d91120032427c88910e520fe444884e905f2224417480b912a202a3dac8950f6920f644a88769077225442e4665910e19921d0c83d074120e641d83a0906f20e41d0480d907e0e82405c8370741092e406824a8f6f202c125400d8f6e00323dac7b50019434e1f0808121a5485601f8356a3171aec8c544fd810e13f236dc7a30db545b635f916ca2e31afc8b8511b885a446a10ac6bd0429459e1489166a2471afc891512b8b5e44aa894c6bf2251451e3c891468e77022c39d50f98d7a43e2585c6bb161543ee35d90fa96271aec5894a458d76291287ec6bf21f903ce04580f281df022c07740f5811603d207bc08b01ed0de619c837886e30ce41b850c78112431a050c08901411d6e35e875a946709e451942ab845a0aaa154c22d05511d8e35e87628ebb1af43ae40f1811603c2218c33b0861024e04380928db31aec36c46d58d761b52369c6bb0da50d5619b83548ec31af43b040bd846202f2120c22b0481165e35f8596a1831afc860459b8d7e166a2c9c6bf0b2542f635f90bc8b2b1afc2ca45998d7e16621bbc33906ed0dce19c83728a770cf429d4353866e0d4a1adc33706b50d6619b835886af0cdc1ab416b845e05aa85dc6c1217542e636090b888b71b0422d44638d82118a22ec6c108b911863608460a3670cdc90a46778cee46ca8afc79522bd44362e4910ca43710cc263487b90f6217e43e885ea4331b1c2d5521790421f0a90ac045078e10fc2b4835aa4270fcc1df520189124802908c3a3075e131a43fc86110fd15362a6855d0d09483e1e38337072e0d5a906c7410c35466e1fc84850a36466a905c05700b209a2904c5db0c35481e1fb84850a3613da902c46900d51f4e01b87d28f93205c3e450d78d8e2eea3e9c08f0fa6205c42684049013013c8d7418f8496199486b8808830f070c1344015831e00540c35203884e125a900c4870d09071e0e38268901f092c40e880e8fd3225c3f451ff807a07140c751fd866e0f041aa51f383ea47ca8fdc1b700dd1f3644b87cca3f30cec1df500783ea076c80351f7866e01141ab51f5806247a28f9c1dd1c2d432611690c8a3e326644d6876d1349215e42b887d10493eae24284c69bf33eac72e80ff1bf13eae07d81011f552cb6378875e96532ca458e876d165947be33c85f10b2e1902153c22d054d47b66f081011ec547ae2128684a3d306dc86d4885910a19928f3c01d03091fc643187f0a3cb129c8efc8551089)) (q (ReplayFast.packedGroup 6 0x4b0a04bc3e1012d47de1e091f68bcb176c2f29266a85317a41e6934f165a0efa9dfd3a5277d509e2ad83d124b94a9e02990d110564a9c04c5425806a0d0a9c6c38b242943fe1e0837b06a5025e41590d100a643fc04b844d2719508e1e683b90bf213321b1c04f06c550860d7806ca83f4804262521b81f2486aa0ec34310ae1292a0dc0cf08b950662ad8606a4a70f041bd835490b712a4929885aa81b3cc4a068f6b0162505e0ed8deaa82b02ec2185413878a1474329841ea8231a9c222540da81a503e6f581db1e6150361ed80a51d1d502e3928606a62f121428c9316a813029c747540786fa47da965c063259550161e58354a673044499c54038e82185aa00c1d92029102628a8408a7ff1b1c5d753fd890a0fc427a53fb81f600229fcc04306b54fde4268406a7eb212420153f383fe3cba909c3392425063e296818ea7e301841fa8372a4770fcc91d53ef818e117a9f6c00f259d4fae1e3835aa7d30d8c9898404a59303d496480f0a7cf009c0c553e5878e00fc1ad53e3889a4f861f090fea7bf0f6c20151d1824647429eec4bb0d4e1cc29edc4ed062e1d829ecc3cf0236024a986c45f261a11729ebc6b304fe03043db53d588ba22129e9c04506b54f4616482cf057a2d52922c049248a01b2566c12305322b329e7c50908054f362c2863b041e018422e8378a78308b411593c0a797046417753c983e607740f78fb8a78f00d403553c587b602629e1c1190e4e13229e0c11906561c9c176424990861012004c24921a20f9400453bf8a7e0d129dec64526ad4eee0d881af1a7d4ee62a59200a76f01240298d08a2f300dc8bc53b580a64d629d9c0cb00594ec62c58378a75f1afc35e8640a75b1abc1214a37946e2ecc51c846b14752ece237846d177528de5d98a3708ee2ed29d5c50927530f5c20453a787b610129d2d19108094bce1dc83a70c8a181244ec68f25e51ef63de889c956f168c55b53a387720ebc9d0c6bf0d7a18da9cfc033273b0124036539b80c60dd292dc04926b12f5e01a925a97ab0ed41dd825b00ce468a568c5bb0db129065be8a9901c22b42442ca41110a2f54236846917b52f565eb847317cd221623a888508de2f529ccc5b122514e5e905807ca72b2c045e185a517954e4e1f6864d083d4e462ed83d91015138608f844d09c14e3e98e8406a71b047c27b538b88fe0f5c41b52fb810a4bea9c4c3690c81133e0298362899313241d384cea70f143c201473b821a1cea9c2c491025a13da9c1c34310ae129a920d24101e14e0602491c926ff08648d7537d809e0d829bdc50f0872100c9bcd19106854dde01b808ea6eb06140c485c111054dce3b0875b049e19a436b460f8ba62912303c6070752183a9b8c1a50b294dbe1318596a6db1244079419f805a468c0cf82688dd31ba437583be86030c043a3536b801e00740c65369870a016c8845367866e0f1c1df5365879e045c2635363a21a24e41ac53618f621ebc34e8a44a6bf1b9c3c28730a6bb1e0c18a862904294d6e3b582f906412f263118760978b0f0490a46678cce19d42234bc18d52285257fcbc116062bfc2cf8afc97832f142d285a317812f165e485a117894d661ed8405109a02629abc5e90c154d56373875ea6a719449a8c3c5083d4d3e242934d87ee0efa907c045241d4d2e1ec8404a69348949a3d31311594d1618b8762a687144c200534188624aba99fc3b1224e13d418b875ca50317a494083be8fe71fcc400533d8772182299dc10d2673122c26353378772131a99ac519248f0fdc9235245a48a1f021d0c3a1266743d425253318d761752957c60f0c121ba4957532fa2aa0052996c55924b94cae391852709960ee430253218f9a4c84994c84508054c9e26293258bda17ac21f9323887a1a12990c04f0f961f3c41587c500d611b41b0531fa48a210a426c7df10994c764058842a6371f24426530fa61e0d8a98ccf2103c23c3298bc7230989483e2b3920ea62b207407b5313905e211a8c7d18f011d4c462408836a4b304d492c530f8b42436a299c3390a6614c4016837706ea0fc488d52f786724bda986c3f106e94c2e00d807ca61300d491753078bd218f297ec03525f94a761ef929ca60b1f240365251a4a20d1297ed2fd21bd4c0e247848d25c94c06299819f02d54bfe02983e1012d20e64178838a5fb1f0c2a2882106894bee2f08836a5730e2c95c52f98ea218da97bc3f323a94bd6103809aa58b03d496280f0a1cb0f9c87252f384e61b2a978c20921a54bbe1318210a5db132c26386a70dd21a12975c6f306221d72974c42508894b9e24a849325cb15442b18684a5c7186443f87dca5c311941b052df834214dc0b541c7819e11820dfc1bf038d4b761f1880aa5b7082c1068268a5b310b422f523587ba114491a52d78f861f3491052d588a610c2969c17b0059017e0b2826880bb017402f8268a44b0f7c91252d1a5620efa967c01d03154b3622b8430a57f0ce495f52cb80ca09a2964c30f05494a0619e9280a58f17a4871c08b21c54b16187881ca2f345e4047510987e64422961c3d12583010404952bf8bd2484a95ec207256d4aee3519292a5730f242ac9214a567114495952b787ca048c04d52b58a4e132a959c3df0af20d7a8bcd17906894ac62f692af8bd61a1294cc3cd25314ab60cc92a8a5571ab412252a9830a) (q (ReplayFast.packedGroup 6 0x4b7604292dcaae713ec39e81fd0c3555c61cf882110aa17d61a085f5094955be3ab86f8aa6f009c0c648678a5a219c2bd488f810654da43bc87710da223aab6c1ab031155ae2218884aad3118444252ef84be4bba05bc0b70059559e115822f0315559601c937aaac715e4aa55191a32253fa452c8a50e8d55861c7807caabf07040dd8268aabb087c10d8ad6aab73794a9a8dd4aab30c34108554b8bce552aaabc02703094e467108e271be2120c9c841398272555610691beaa830fd4aa05553a23600b20dec1dd1c39061e0de8186aaa302dc07b554f891603caa9ac0832a69553697683beaa97080430c54ef879e53baaa4c08900aa00f48d152d383064b4a948c0132521551e115822f031931be9e88c6eaa8b1af4360813509fd550e1d383b90c15550635f86c100c20de2a9fc12901e5508e1e6860728461832a9ec3d9081136561ec83d51b2936b628285131b5954ee21c8c7e9b1f0f541eb8d8eaa731afc1bc529f879a4a7aa7bc3a329ed54de1eb95358906202a96ec47f0bce4b72a99c04f24493ea6240847f1f5154c6115822d05e154be118822d01e954b61ec940caa571aac2235283892a4a0aa94c3432a4f4644205552587ae4deaa91c3a72a430ee4306551f908a4ea2a8ec6a90481546e1cc8374aa33005c0158184aa2f08ec00a551587460ec4306423f8d5a08faa89c10b0555544633486790ae1543e1bc8394aa1b1b040678268aa171c949aa53318d7e4cc2a84c3cd0e5e04648c9483d907a210a906c3e32419300e2bc87411805541e3528570aa0b00dca7688acaa070d1440dd191275119ce3b5881a8a6719cc2994635a2ae18d2a54c69129510c863ba8320a8070f8ca01532b879a4caa94ec085253954061ec934291330fdc44c47fd84e61ff2a41d0fb2905519e2909466a43b0f8490e4bd584b22f52a7fc039249d53f6019924ea4ab018c92a549784e6525aa1ec03d2879522617c9488899f0f84267542f8b4250baa09c3eb28254ec61f993b095a31a8456853c38a4e4f0a914c12d2451223e2d0888ea9f70fe409c8315014151761e7945ca92b0b8ca4a518b8f2e462aa02c04328094fe61e593f8a75b0a149d654f9818e45f22a7c5ef0a9d446e360911aa2cf1a7c8b354f78762182aa7ad4ed080951c61e69470a9e7090400a54f186720efaa77c48b242553b68c88344a9d714f430654e98916043426554e7860e085a089c72f022553960ed8c6889bb11fc26e400d801a1f62a71c6ad0ad5456e8ad8636a9c300dca6fc3db26f5486e90f921b26ed13f602184fc978b0dfc90a438987122f129e3c04f278d53761ea83628227122c08984cca9b7042c14e812b01dd51960968491021603c2873c05307c2519487354d98ab60622a6bc2930dad5356a1f8268a9a70f6c9c354d1806e4dea902c3f1077d0d869028360a99f207c41490d10f924e02a66c4b1077d4c161df91c78676471a8eec3ed23b943de0db930521ed532e01a937aa99300cca63c1af28a5531635086d2a9874a9c3e051d5866e10f425791d4a9830e1c2b091f6a97f18ec31c83170be252f6276875ea9771f144239386a973013c95054b7870e4d4aa5ac3c9070e15641ab53f5894e0f5c87a93f4a4e70f2493954b3807e0dfc1aa54b1836a00cca205339879e4ce2a57c1af288148be410922ea60b4c1441454ad884a116a44ec47f25b918fe1f883f70b250d2625c8349088518e631f83b10c711ff6a4b87fd113952ae1e88092a45b0ce4032922ca5430f74950435186a215ac1e684488c6b1d84512830b05dd18be3178635077d206e36f881b26b552a616585f70e11529e34585a5294b09f436554a3819e04eaa50c8110ff5527e0a982f0a93b1a5411b432184f21a2415a86e10642206e40d8708a937022c88382a9049e19a436c54998b9e2c42a4bc68f0469525614094938d5208faa48c799051a4362a47c11928fd523634e86d28fff1ffc11b548b862a1d82a44c76b0e931b7c3a45487861a0aaaa42c30d0c79520e011801129034aec588818a9207048c481544987ce5122a3fc7270995286650c8a10a5af00c402492d700d951f614186ad02fe090aa3dc53d22f144261c09108a8f31a8c14386d8a8ef0a1c351823ea54f0f8495354758ebe18daa39c6af227d51c6397860aa8df0ce419d93eea8db1e0486c546b8d422c22a34c1a5042d519e3aa813709f551968bb9224a8c7097c22e487b8c3a21ec26d5461908a22b2a2fc31d0e061deaa2ec11b258144560de858922291cb63968684a8b712141f5851709f55166a1d8249a1a209228e8c3e523a1515e1db8640a8ab4c6c2055453809e48c445644df80c2212c26f887f073e185aa24d449013151460299224a89f477c254544d876e00b2827d0151c7e0794827544b8ee22e2aa24c7dd10fe186aa23c01d22160dd21c1c3e90706511602d8374a88714c42c9544187b601242029231a63601b2404c8ad2636202286dc04f21b648c4912543f816e049c078543d837605940c2543b83fe0262a01c5e7280550e62b285530d09137e1fa884b108621fc41d84df09b6047c22680a106f207f42bb861ca86f052405053a98a0a4ea2a1ac32b0cb950ce1ec83d720e54cf61d3933ca8630e641f48394a85f064c296857ca85b0fec030858b06e94c3e01a88451086211c410882b0f8a4c3c1a2542b82aa) (ReplayFast.packedGroup 6 0x59ae0ff93b4acd30b1c15a8b58accf010cb31403b810e00eab32c087066e010c8d14c8984b2095c126825b191100ee01d9236acc708bc11585670319594e1e4837d2ca559861e692bea46f08bc1188339246d015602a964495272a4c15d8a7eacbf122ca9755c1879a4abc3948606aaa7155c94f544780c20fd419c8089288d01be0da806ea88f5704a239552ac7b58f470746d18f661ebc368875504d114d629a8594acbb0c5c8df5251a4a24df29dcc5572771596e1d784ccacb31dfc42ec85d1091547e9c5951eab2f0a14acb5657808a0f1c1ab5655872e4a3aaccd5992971594e2ac8352aca320c442f84daac9f455c5e7564da9723882b25d2dd1c3120e619a847f107252e2b24c2ab05dd591e958961aac8b0cdc01f91a2ab3320bcacc5643878e132ab20c0c708c107860f081f703ca3eea0f0cfcb03c24002427c84f108d32266448c8704d130b66168c2b04d12fa63a08be8aa0f0cf41d283b70c16541c304563f8872378ab1ec7411c2958ee1ec83d71cd558e612182e8a2bb19b48ae5135a26a03ec0808f00a84700dc3e68821011e0d141a180f928451cb607b80f102160a9238dc30f0555179638d872c83f317940fc81e91f7958de5478aad0ed62aba88fc671223d58d65e58bc70b462c02b19c6ab088219fc2b85631892213d2b17c4391ee557ae00a92912bd558b679f81e51e5958ae1a28343284714f42199422ac530f5420156278176111a0cfc19f034609a298cd31903ca07dc78555e188723d8aa78c02701e151ee1e686072a8651ec26544378d2e10dc2f15431a86253c41ca4dad858e29d26d3c3eb0a2e57826d0c69d0e69315e6d68da10a1a369a62acc5518ae1a12990c3d526415896302962387721332b10c3d91dd151ee07c947a9f57145c7d5561f891a13fa90bd21726114d0699e9340ac3b0e141b95527aa4e0d12b0dc72f079a1832b0cc45509ed585e86891c8ac2b1cbca115613861618f2b08c46527c1583e15582eaac1b08ac1178184ac17047c97f560981ea581e05d8684ac0b436436b86a1099956ae11595aaac071e5c95d56018b0a18e43c685d4abff040407d8fa6abfb125c1df55fb88b6034aafcc58524764e6c31b915b08ba19ec3af514b85de452c17455f79106062aafac6ad1429307602d83769837307460d8268abe74b2c22c8378abe314941e184caa2a345447b855ef8d7a18e2af6c47f094957ae16f80f4abd31f0c3eb9380abcf08ac11682e881370f6c9d3884d013557960808f76abc710e47ac55e1890a025aaefd2bb03152e2e3b38b8aabbb0da444255db8d761af43d855d983d23c9aaebc73d0f5d57561ea94d0aba720ac90e55d1a50603daae7c3a309ed57362199379a6f21012ae5c7d9105e4872ae4c81d235a1ebaae3c439204d57163e688212435570e12880de8a470f0c2919392ab8301841b946178d6a1adc30b4361809e0d828ecc3c30a464762adfd54119c556f60ed81f51e5d04e609c81f52b4e04e2addc10d2a9d56e6195810b02c156de18282db1039436e0db90daab6b0cf40b3802cab67326c64e81be9567169455955b183b640b2ad7c6a50ae555ce1ec95729fcb046426445e583da3f922f1c5e30bc956b60ed8d72ab570a0413455a9838a175aad3c1db1e5d56960f681db1f8904e60528138ab43146c24288948d9f1a142af86ce827304e46f0559f83de3c4aacac3f9026a0282ac1c6290c661752ab9c5db0c3104e60528138aae30f649bd555b90864ea298ec0830906179c98e93aaaa6b4eac98992a0a7231b0435e84f89bff15e45044879906e21e209cd571006a04e4abf8de2827337fc1ec8deb1bfe0f5c6f481391046211c8dd959d026a205c904c1dd1c5104e6ab88dff07ae0f641ea8de903de48240308035068a14f409c520980d20cfc72795a5272137fe6ff9571006a4dec6f14dff9bd255c4904955b2ae6018420283331086212c43f84d107ea37fc0fe8deb0bb654d430c857703ba0de488d959b1be137fe1fa84d1080a211441094250866210c19994372b3e56546ff55739bbe55ccab8555b880a556c9e395a4aab70fec2688405108601a419f83332ae6377cac1911b2b36556c2f08dd8aae74f1c20252099bd255c4202884b10fe4f1cad295a12ae656741fa81350a3612148df84fb03fa1cf49048deaaae7392472783f9026a146c24285db2ae60282ad2c0611bbd5686ab88de9080a4f1c01a884510420d1429e81ef00d20cfc9c881399bca0cfc03483fb2b06550409a851b090a04e42298459237e13ec10587570c5218cc1ba83992b42568e0ee8e02ab43153c61186cf84d2061c36785d4a7230fec1c88e49026a146c24290c7102e13ec72886290a2a2ee26ffc84510425094219959f09a2210c1998dff0106120c97d9390ab3f04a40869211014156760ee8e20aae3029c67e40038872143c19993ab108a2084ab8834300064e2aacdc1290e75566642393aaab2f495c12086a9099156562ed955aab27446c1bc55918332072aac7c307065d30f661f8c3d2329563618382108fff1ffc409558b88a226c2ac4c30b0ec1561e226937cab0b00d49df46f58dea0aa2ac1c37306f216141cc55818b220de2abfc4390a1e54a2abec8ad278f21144109425108e1f14421882b07aa4df423493c6aaf720849845579806a0f549bd557788ea16a2abac1670a75)))) (q (q (ReplayFast.packedGroup 6 0x5c0608b92c2adff0184aca50dd806643729a3c3c9268d5bf601f837f00b601f2b7dc1af2dc706dc78c500783e2401ab59c73d2d655abe3b796aea56b0f3495a5687808a5a1aa83c3372a0d53be04594ee86430bd4190529d866a4a728bdc3e722f55a062a996e2acc70a34b4055a1808a598a11cc69b047155161e89694a5b304dcad051d587f25512065c0cb25b133c602a8cf086cb0fdc1b244b989724752940c3cd25014a1619b9284a32f4b2c8cb50b7abb642da43dc3e310f5137e1f184dea5db0ee497656f98dde0efab7bc2131675495e01f8561038a0d6400a92570e415bd63558444a79f210c9e7532180624c8491056f3a35a13e2b08c82b2c215bc626a8f3caddf142479e56ed80a61d441fb928b8c7a18dc0fe857725155a961ed96a4add7076c6b256e9880e10cc8f256e7a3221012b72c0390a86549aa10c0332841554e2a5955290af0d1442b84a89913010c64456e382ce162cae156e18e46550c95a539f835e4e7ab6fc20726b15b769be846508055b6e8ad820eadb318dc8ad8b2ca42f485c86f557ba46655ec3eb5381906a1f243ef9380adaf14a49c943b187621812b6ac67f0cd61112b69c38723b94bd61f392f4ada30dc49cd925ead9f093c10755a583ea5692b66c67f01795b2e3638bcaad93434cb63d17727c13bf607e8efcad8b514491185790bb60f7c30c524d82464932b61c629062a1d728b9d1731e9544de35291370ae55b060f78f14ad7f07b40fa8ff4ad7b118451b56bb83ea3d42b5cd63f1bb95adeb178f50ad67301460496b2ad6b0c4c10b4c098ede3022b59c767174130263ba8c08ad631da45cc56af8ece1db45cd56ad84b61a0c22e56ab8512563a8a5c24f06460c348a556a99ea207bc703462d8c5a069429a56a7978a0dfc02d85332d215a9628484032626487295ac72325694a969fc860508664a92b51c3f70c8218ec3a8865ead4304e405a569f8bda0ec402d94b3268e10941b952058922022c19c9204ad3b4c949b3569b806e0ccc03f848110161f2c6435699801e01949348356ad2f1f2c8689232a5e304b439d52278a42489a8f0d1e125e15a5639293bcad2714749c95691978a15b4a59568f87b24e1a087c10f25814c5e1e693168a6f068429b8596a49b0f94228924d27c15a3635092e8ad031e8c2e086d4ace70a3434f87a50dad59be11a87f3037108e61388238accb170487d48778d6e14b443b56278d0619bc22043898ace0e229e8cabf15761db45544a7fa7a229fc53882b114e529fe16182b714fd29de53b82b7059e2a02ae1c5eb0a7550a613195c2a61f013c1ea930f08094d1e9728bc4a63b589c39d517f890a491c8bf8816a5e30cdc1e3934ea59f4394426840aa3e700f4967807c89d713ac27283bea3df159c022818899eb00f40c482832abe482c05b4ca9879a1c8c9de4c8781fa023a63bc42d019602f262ed34729b930f603083f506e9024612c824d187a02442ad81ce948704549614055948601546394c4f892208b41189680812308bc11592c30122063260ac72f1fc9290eb328a4304b209342ce81cf184e30f4a1480a5189e075c60a94b118a1313e6098c4f189706dca204c3d845e08ac0208184984f59cc6114c0f909a4bc2521ca432cca321c6138c0f2afa31da613cc27014a303c61e8c5d2cde32fa61ed34b108643449198c4a984f309c61e8c451816307c637d34b18b721349194c3da85230f462d822b2cf6156c00a81ab2882312a61ec1db1829309ea14825904ae01841fa821124da46fcaca8147184e30f43e68845080a4d2c1eb8cf4987b08b4115808f05d231ba613c1290666096412b824d04b63114b1d8c2d187a4c746134a43acca321c02a8a43195247cc61185e904b2095c052820f23de316e65d8c5b2cdf0f6ca2cc04928b147ce2f4825904ae093412d8c1b1816190c8f980a5041d50a601a8c0e995331dcb32957d181d290e01b967b14865a142ad822b002a06ac0ed966f1829290eb3d80370bd219bc12c82570d0608ac1f996850ab6190c2c291f319524dac00a837506f2083c58791192852111c5ee8a4308ee54a2b42c1db197550a604483f3067217a412b8585195218dca14953aaccb599401e967b2d095a26086965ead0b02b4611567d8bd20f349a75665acca029c6255665815a096412b824d04b65994b3e968b185159f6b3d966587b602b4117822b031a14f4611803729e9015664380552cfa5a1404a83ff016a5a24607809504b2096cb32806719125a34a588cbaad1b075cb44cc0f00920f6c1ff968928b2324ab44c0952cce02d2b43c259049a073cb445685acfa5a1cb428c62ad0f59f4b43825904ae093412d80ad2d17075c616405580aa312ab42d28f00f25a22644c3c92d090156b3e805519115a1eb31967a80ab015412c824d2d0e598c0e45687ad0e59ecb44c22f0456159c0c55687814a308ab42c55906fa0d5ab41c3ff01695a0609680f6acff08b4115872f02320bc2b3ec04318460114b3dc1ed03b6324a02ac08900a959e60ee8c2cacef310c0ed8cbcaceb165c320532987aa4ca2654c25904ae1a0c12d8ca8a79b0f242ac8604a5f30124a1d4ca98b0a4be49e64c2f985e076c0f88ca8985f096412b824d04b630b40ec8c2e87370e6c9c1567383b631aa8ffc55b23fd59c61249264a5c34b84201566fa8a632c2b36c1b728a5) (ReplayFast.packedGroup 6 0x17cc02a80af03ae32ec3288cb4815f074c2f98055015e02a478c86511935074e05781d303de08be0ee8c9283a702bc65e8ca0815f02bc0e985f3012201541178651070730dc0ed8cb4845f02a4b428c4083a7304c05781d304b2095c126822f04b608ac34085c507060632340c25904ae0934117825b045606141c1c0412cf2310a0e9c259049a073c34040af82da02a401e960d038a02bc67b81dd03ea30a462040af815217cc02a968519de02bc62040a98b3a074c61585f300aa076c65a86470cee32fc6168383015232c48738c50985b30ac0e9967b2b42076c656808d185e167412c824d0456073c00a853d0bfa45e407c95309857074c609c08d03ea59da0e9c59d04b2095c126825b2382074c6098c2d185309641268c930d0202b40e74c1383ba09641268cf11942310c34080af039d074e8e0978303a6324c61580af0121074e2ce91c12f06191c33b8c13188a074c1c180a91866307c56dc3df0af2014c91292232a95074e2ce91c12f06191c6098c45040230a43298c47049a19bc36a82570cfa1d7412c8211045a08ac0e78c0b002a06dc2fe81d315b61d9c56e4c138b3a093433786530daa095c3238259042202bc0e780911946329460982010d8e2b6a8e0d1c10be60154bc280b104b2095c126825b2d1547060f78cbd83ae32f2340c6810cde08bc1158185002a01142b550db80c20fd4a8d4b2987f2146c09a91c095e71684b92489395e62ca43b587750eee2fe23fac03121b509f6344827d0ece1fd444994a4af131d9c3b48b48af0f00f4ab3578583ae32d2bc1c5f31837015463d4c13adf6096412b824d04b6306c0d88c12a46346ec0d7803324614e3e241938eaf0331640ff8cb4aefb13cc18b80cf0ebe19ec23152d185fe03044034bdb8ac64b4224fd77d093e128c5ed577f89de2cb2bbecbf32ef71d9c5fa57798696110abbbc1dd03ea3862ba9caa92ea62aeabbaca6914de1dcc5365773830605ec356822b25a62bb456f97718df2471abb7d5212edb07b40ed8fc0aed30c2c3af56bf8de243b25d8c03d2ed12a565d88a9497c307bcad1449f97ee127c5f0544d87e20e4a706d6bf1cc207bc7064aed877a513256fc3bb076a00b20e9caed03a62b7abb5c48b090e02f2bb4c1bb2e955d9e78486c71e055d967bb80fd1bd95d8e01b957eaa4338340eb8e1e956b0eac1de860c95630e941db860c95135454bac952109f5065e1d583a5032d0a6e17d829a8e93135c181874894af295c10c8a6694bb238c472802c94b7296c5448ab494b72ac452d859f14b92ac62d185a51561515e1d69456957b156c2ea4a83957a0afc541427d84fa06440dc4ac38ee61da456157619e820764712575f8b3a165c57f4bc395562a9c2d28a5890c7218c5e1575d87a21812b2dc3a32cb52ec65d8849f09462ef25d8cbab09422ec2badc1670d095d661d183a709f537e66fc8f3caeaf3d1479e850d1e7156ae18381a32b555d46ba888f6958b1db4562575595562ab43b38aaeab0301941f99580aea71dcc55e575191ce11c4477574f91ce23dc23388eaae9b37ec71880ff1cbd5d2e0b28188abcb0e941da84c6a9e71a8ca799476a26b44d4af28dda9803300479a4fad81f604047d656238752588aba4c3a306e95d1e60e837307e6442aba2c6bb0d7a1ea2ba1c55b0bad2a5654a8a9d093a2a5aba0d22d0b292ade55d8ab714bd2f1e35e830b2b55218e4318bc697ff2ffc50955e5a26a375407f8de2980304047a54ab9abca37b2544cab90b422982542ca81150a1db45444bff8b4a24da591cb2318022ffab9fc4a30942272a827c3050549066e82781f303ea38aa0cbc19b032d5ad60cc809f2d692c0e3638b02ae7b4c4c9f05191a3224eaab9dc5f1077d5ce601c94deae33014cb8c9224a48f0f849f096ed089a0ee4923528b80a60f8494557378da643ec34e860489ab0f6c40f882321a220ac42392ff27c213542014197832e00b2b9ac4bb08851bbe377875a873710e41cd937aae430f342428723262e132c2199720ae6711442858478ae630ccc96e572f8c8e4d42b96c199042d43be04483fb21dd5b8e293872309914cde1d49336ad8b41acb718d5aa0d706c40d78da28a8b15142a0906a84130824b62572b86720cdc1ca44e996da0abc5cd41c789d2071ab94c67f0cf2125aafec28d0db120e61ee88388a7319a433c857282d700ac0b5867f0cf214e4afe4bfd86725ca2591cbfd1642167c5914bfd8b4a168c5fe572987d20efab93d11b005a0dbc06884609f6b3d147da829920855c960b98f18ae47097412781c8a653048c92250f7806a43da968c33726064b428bec89b0f9a45f49945305a5fe2134b1445f98e2e17e43949304ae4303e444d571f826204dcaaf571d8bd20fdc94d571b879252cab8cd313274d5c5e06f8160ae2b025c1dc92a6ae27145cb88c3eb083d5c3e3539112a9fb01acae287c2a2fb58443e5470f841a431a167d39d0f862084a7e42c985920b541678b608e1b0a0ca49459986d21664131917c8cc31c34330870eae1b08ac1418268a4df0c54937570b8b6249a2b84c78122ad5c1e3c496c296b72d6c15b82d1059e2a1a5add70714e20b545ad5707857e0af453d4b5585a20afc5aa570587de107a208c4110a555c0e3b78b24ad6724d410c895298130ac416582c316b53016b598c0518122e8ab53c03f2d4d)) (q (ReplayFast.packedGroup 6 0x4c2a9855b0d4a17f427586310e4a1c8c3c287870f0218bc938934524d6095cbd195d12c6a04749a6ca7f1e7d18be31887850082180c2f993930cee180c27586e70d7a060c0c085530ab617ec35285fd0c5d18c627586e70d7a060c0c085530ab617ec30186a50bfa1d7c12b862f8c5e50e2275c6e70082005c00885530bf6180c35285f309d618c41fb87590ea25cbc9a6867780aa0e0a318c5fb0c06005c00886e70d7a00f40c08041001e154c2ad86a50bfa19dc54d96350c62085412b94fb2872530c05a4a9b8f02459412782148cef1af400b80110cee18fcb5f83be8c631d543c387230e4a17ec3018017002213ac373855b0bfa3cfcae481830082004c53f811d092204b4396462f8dce1af4020801302da18bcb849157268a1d8c93587650e4a1c8c3c395d12f46047489a9635153518be01e8041002e0044bf297e72fd21d9439287230f0e1e043178631077e124cbf7c11d2fdb44d454c462f82da58d4bf6862f09260474864913515372a6c53f87fd14e95fb631d97eb87f602d2bf4c6e7001e4d3418b870f01695f9e00b801107da5cbc1df8785165a09742cb915aafcb004400783f306e610ac95f57e38e3217ec2fe8181036e060c2a9855b02da180c35297e12fca0b94578821b2fc62b6418a934cafcb0ab457280170022297cbf28af105b631145758b25292e1fec40897e7164e0c2c9a6d34d26a95f9e372876d05362c640a58ac6a69b005c00886bd0eba5afc9a657e58636086c1748ad9061a5f8c3ae862f26aa123451057e3964e1b4cb8157e180d2309e0488c26a94b1b0437594a4afbf442c934818aaf4709743a98594a953016c0d3859691231b9c34e87810e652236171879d0502563a331c1710bee1a442d294a71122223443488730a8e198ca5455d985660b145ac51198d3e15aa5e9c1db1e512edeaec8f689657257c3ba895a8d671ad43598b2a8fe71e0c10a40b78116015c05b427b8d565e8a0dcc27b03721fcc11c46618cc21ef411a4b07883a197a51ecbd3177e28f45c78bbf176e087c5834bb788d62edc03a91188e73130c39c4a3d88ee28f2beec16f0ff9598e34f9662a5a3121426547e1a5a21f8406c57dba5960de2beccb13146d5f5e0fa8de28fe303843f8405d80ba0282b21c67b0cd215d4b218446a93b09c4a4e57cf81c25f3abeac473116159be34c81732cdd4b4635b92d0afa709c411b57d1851a1b5a968c19525a15f3e06087f0af9b105c2e1838eaf9718dc0d2863caf930f242b3860896fb2e245e682b516f95f1e29b8597067a00b2be2c5e90c8618da836c6530c11151683685451fad4b8e919820707ce4b8a30bc697010a552c296854710d2185abe1c1ed03ae3862be0c1ff1f755efe0ff8207202d5ef6bde95a51c4a075c70857bdab4a2f82bddc5e9079a0fec9d091c7240243babdcd11b11095ede283941d8872507265eccbd068d5ed624486e909995ece5f88bf30eea2e5a188c311055551fe293947ea6574ad4327932aaf63056c03e57af8a1a102a299c3c7296610f421f8bc500b60dfc01f83af07761224bd392370a661a12bd6c6230f594ee687d94c527d5489e1959226a6574ee499557ab8c864d5a405d0d10bb6202c00590e48b4f150c2d357338d8e5ccabd4d5230995553621e92012a995e9e36086bf06e12fe632883e907024d422a6c3c7090e12242a68353087e0ebc1dc92010b0614ec00e8374973b2fe45fd8775173948fe33d86690dee48fa8e9d201087a474c9b357a58e4a193c30350e1878a4382bd1c34b22255e862fd8603077d5e7e981971caf3b124ca1c579b806a53d2bccd79315615e5e3538440af2b1c4438e91c6af271c6439591c68c2f1fdc2f382010c2e20dc30d84230dc61994113822503a95e460d7803309695e3e08d9614af1b097412781ce90af182c30486fb0a7a215aa0dc3cf0125461e278941a9103065430a88808fe30bec8c381250fe220525b2cb6505862e1abc5c741241a18741cf857709b6113460e578587820d4ab92c5e9078a191cb9b548f890a523a98fc001263d5c8623e84a4ad17124407853f58a0a11fc9fa56858e7a18f2b3dc05b070a01f2a16c39928594e961ed93a4acf310ac2778496acef2134456564f8dc20a6a20ac3eb082a0efaad0c81f1046025c42385012c5154c634280bb2ba153ce2168378a99b114c1bc54c387d612341df54a5885650e29d9d42310894e0e28c9720a6272ceca458bcea5470f9410387410c3943a61e290e8a1ef012487b528d80ca16441ba52258c8e18f2911c3fb00e147069a5886729b933de3538cbf884e111225ac049273a1f548724071897a12d42618070859f06d416744b9887e12e265ed2a3104d32ee929800f06e532c602794c300d9328e01b80fd09024e0a650c39927e1324e38c868485ef088c17b90d5188112fe25f94cc98a31e049aa4c45851a1b52621c30b1659310634a82c7046930de14394f29033123c27a47e385ce44ca123c2770fc6206412380d898671a8c9464c2d8d460a1c12140d181a24eca615c425261930a637791570c15304e96183cf0ace49cc99284c30c19212600980f08c2718443b287412c9d0e76228839f073a1424424885f09b6184c9d5931306bd212642493aa90830f6c1ec8dd08d0312ec22041d38bb60f9c420403b986e00ec66f40af87865c4a054c0a903a6) (q (ReplayFast.packedGroup 6 0x5c22309c36d0c06005c0088363081a17ec29e8567077e11f4280802f0df645e442d8f4a88230d8c01e80170022003c2b3855b0bf6180c1bb840d077e5294a87437786c600f42b3855b07310d8e0c080170022003c2a9855b0bf6180c2fe83771ce20d8c2908411049a09648b296350c7e44a41df84e306e510462fe818106ee39c41b185210ab617ec3019079299d0d8e2fe81811ce249441bb836d0082004c1b187250e2214a433b943907a6055454c43d381f244d424992c486c751341b18e7109d600f4020802f0ace156c2fd85fd0a7a37846ee8cfd18460d146bf881f1bbe184c41595331bd50d8ea26856706c63d2463985fd030239c427585530ab617ec3018d7f0c26164ca674363a89a39c41b684eb007a0604017855b0bf6180c2fe853d068a18bc413881f10fe20ac20894cf0aee42648e191a10c260f4c6cc836320f542662bb944d06da154c2ad85931afe409c84c909f28064272a67d7372c69184e1f691a0882314f48bc80fd020203e42fe85fb0ab60db4317837709d6184c8e1841123435f2c89486368c2700f42fe94cf234235143098d3ca34339c40c085fd2341533e2fe81811ce249441bb80131e863c1c0a487192f3a03c2a26c37706da51342fe818106ee39c42b3800f008200f42f9805507fe0db438887972c6a533c05a943708860ebcb1654cf8aa6156c9b881a5238644a2a26c3ff0a554e8ea6183eb0dd250e2738c0410ab639c26bfc011001e17ec3018bfd07d235fa738cde71c7b076c7964377807a010401785670ab6180c2fe853d06ee38f469f8de71ece5c1420f83d31e9e3a2ca6783449c7b0ddc1b68041005e004c2b3855b0a7a17cc02a93a3184e3dc4a268e3d2ae239c2a26cf711e9e45e407e915128ca3c0a9d1cf7126df3d3c1a2881b1ef1494635f86bb2c69470e00885fb0c0617f490993a32385309e27585fb0bfa41e461351c3802217ec30197e524261baca1c4c2787ee18da5b1c50710b50fbe3cc8c4486ef0db40c185670ab617ec30186a50bfa110c1bb86bb0db25cdca488253049a1c94388943907de309c79c8b63170b57847a44b6396c60b0c5c24c27802e0044009841f29860ebc1f4846108610fbe2fe85fb0ab6180c1bb97370e4a52442b3836d0886060c01e8041005e14f41f783451052208c8e188470c623cec69d8de316ca1424910934b1ede44d49148f748c6310e45d643ef9e963cd42878b6486ef159c1b684430302156c30185fd2c6a15dc35f83ef06ee2eb43188c26a0f31afc00b80110aa6156c2fd86030c7e0efc3748d89891a50e26bfd4a506e5309e7a58bb38a1e2ee2318c03d0be601541b6802f0022180c29e8345103e208c4158847087234ec9a594dd27563dd47ac8f6f2fca4afc258c48f28710dde2218f492bc22eb21b6c5fd030218c4613836d2c6a1afc2a986a50082180c2ad84b107de19dc90080110bf6005c1df863f26de0dda1f7c41f07d20fb4a2143778bfa06043188c2706da58d435f84b1007a010400885530ab617ec30186a50cee48041bb92131b110dde6bf859686db0fbc318803d0082180c2fe836d2e2602d21b6c3770d7e12c43188041002e00442a985fb0c061a942fe836d077e107c33b920086db2ecc1bb8c27096218c401e855b06da0fcc6c4d2691aff50a451b4bb386ee0fbc275803d0082154c2ad85fb0bfa165ca2197cb07da02d21bbcc2709620fbc31887170e5e010400b80110ace156c2fd86030bfa14f41bb8bb3077e107c2438677190a50e25d9cf4f075e0f4c01e80411bce57146bf8bb32bd23b2a5d9c3af005e49440278bb329f90dde25883ef0c621c5c391803d008200bc00785670ab6180c29e837506ee0fcc1d783e90d8219dca1c8425098e03e47b3944d1c7a3b046c490792d2e4882a26c3451046211c8bc8dcd1cce39cc28593de9aff34440f88d7ea4a30f4c928534daf7e3b0a258c7230ab617ec30185fd2e6e17f42ad855303021c8c3188017002217ec25f934d289a149425d84b10e2e58d4b16c6bf0082004c2a9855b26de10c433b9438a6df0db49b78460a89b18fc87d9634a69b146c26083ef0c621cbc0c180410ab651348888f3f269a58b46e68e671bf62b34711534d82964d32a26c013098212c439792c487df18c400b80110bf6180c2fe944d2e0a0fbc25f544d8e46156c87d8631007a06042fe944d07f60fe41fa94432c6a3d9c7ad8d3f2b323de2a26c7230ab643ec31881810082005c00885530bf6180c35285fd077e19dc90086bf2c6a321233bc5f30ced49c60f88f448c631a9430185fb0ab6159c0088041007a18c4007855328620ebca5292010d7e543a613c7230ab617ec30185fd2e6d18c63978c2e89d713ac317c03d184d13ae27586e70d7a060c01e81810082005c00885530ace156c2fd86030d4a17f429e94390c6218bc3b194a50926109c9388b2d18864804512824f0e6a4594a2682e8ae1300f402085670ab6390c71e97e31a0d53ee01e80410ab6399468697e31cbd51360aa9393829a2212938c7250e461e1c08e90c914fe3cd454dd13522f2376a3b1c3bf24260fb41c9462f8dce1af402080131536455c9a2876324d61c9439187872ba25e8c08e913514fe2adc826862f1c6118c635e96bf298651341df462f8e461c9437386bd0082004c9a2926b2ba244d48bc44eb8dce1af40c181810082) (ReplayFast.packedGroup 6 0x39d429e86432502537c7324d77867232946588e5107be39dc739809503ee02d46248c47038a35dc9048e749aef0edc1d2802b002e00941d684eb0c865e64944818b251644c43024cb1991a329c1ef80ad196235dc6cf8035274a0d1429e8f1f006a00ac00b956d2881367e6db8d63284e36ca6bbc0ad1b3e36d40ee8d769b3f367c646957d194d367e65883df0672424c7f49097284e42540ee9024996341e46538c8d03de00e40568cb1295e36d2658c0ad02da37fc6588d9e9bff07dc19b83391b660e4cb7d81cd1249367e1ef81d7208d32c664680ad076e0eb432192a70f82437c6a24ca787be329464681f7076e0eb419c90811cb6429485480ad1b3e00d46538ff125fa06bc85386431961329e64681f7194a396c0568d9f006a0ce48408ca70fae1f6441087c5068a4e7429e81ab2131329e932903087bf025464681f70c22081c65380352f2248cc25a90d10356210c9a583df1fe2336c32d821312ad336e015801729b1329e1f38ca503ee41e407190d1108610146cf80ad1cb5329683c8ca5191a37fc65383e1006e4de2653cc8d194a41e46ff8ca701f20ed41d2843319b65a94263851b1ef9329e8be9376994b0ce47b09043191a00dc0fb92c9027207b47f88ca7194a0f54938979315624b5e29e94f4a593410c8e1c1ed1d45410e8e1904303b63ada821c339208648960ed9024a08707dc64681390be601540539225261e49c40ed9043198249462ad9798a44b076c6bb51c383ee427e0ed903089ab0ce472883b5075a1354ad08e6c9bff07dc7b64cdd86720cdc1c74c83a76a07fc71443df8cba0ce419e8593210242946ff90a883f706dc25a41f7866e3d540fd80b303ee0f7cb9589b508ca11cc416c9b128de22da1efc1fb03ee33746f69079190600d41da83a5213e192c66d8f892b8a0f7c3e1882d06c1427e0fd83ad074a107c1db909f0b9607d48708f86a13f07b478f90990ab607d47c350998056005c0c4507986723d8283ac1ed1e3d07de19b80b3067207dc4d7839503f63dbc2e689d2990702cc6a241fb8a4a147c0fd81f70832336c4d741fb86760ce422d833720c641d42288419136107de19b833b016237b46c28c830232130c22386ab0d5e3d14015801703ee07ec0f2818d15623f127b7c9cb13ae39c619d833908ee11ac45d93ef138d361619b84429aff1a942b54cdd88660ed49b28cdb88723dda648c4391945323619b8f54990b32144f284691199321623384751179320e1da83370676110c22386a72be13206470897d058226a263fc3f90112123cb9d4bdb87922f6a06cc0c101b1309e02d961c982f077470f4a93807e0e9c24692152dea0d52543ca93055e0b1c5434c1184b6093406f4c038116122cb304bfd888610c25b1c74d0df12a6e2f483ed2449216e20892c890af459c9ba484d806a540a3ccc0e30c5f21349a54411846202eca1c440f83b63c9a1e9c251048250f21bbc1272aa10db622e920508bd0d8e1e98041184a10441b687990bf60d8c3178011002e180c1bb840f077e529420c87112872109c33bc15911090db629e85fd0bf6159c1b6836307a618bc00880170c060ddc20783bf0832104439281830082576c33b811d222229fc54d8e2a8ec701245eb43d38ab6159c01e836307a602ac1cc43d390ae1d8c1e98e7108221c942b38f35020206dc96b8e8090af1d8c01e85671a691d8e29e917906da18bc1e984110e4a010400980f9020244d4638867725890f4e20887110e4a0db402080130ace14f46408c7f1e9650e41e9917889d7156c6f344118082156c2088de708220db42ad84eb1ee2156c1b683630ace320c00b802f0022004c2fd86030a7a03f464291511e06519433b936f19b63d9a275c55b0ace104429e91791e9d104629e85fb06c6104431784eb06ee00f400b80110c06103c8bc83bf0ec6215c07e8c110cee34b242bc36d007a34ea3b1c6a506da180c00b801106ee0d8c207885a88230ddc1b18567081e31d400b80110bf6180c1df84110c5e19da208c3770822180c00885fb002e0efc23e885709d61d8c1b6803d005e159c37d917317fa36145b18d8697fb0db43528603002e004442dc6e90e6a5f8c42b476386da00f40c080170022159c2fd86030bfa0fac1df84910ec645cc5fe885b2fc2305a5fec6bf0d764e4409e8ab68ec700442fd80170c060fac1df803d005e003c29e862f068a41e4613885b294a207c1bc882b182231e4a998c8c89d70ddc020862f09d6309442d44eb8ace01046ee86a506da13ac3758735192253ea275c85706ee0d8c1b684eb007a010400b80110ace156c2fd86030bfa1d8c5fe9443192239747318c031c8d336e20783be9923215c020802f0df6379423f97b690af010442b8dec90b7005c00885fb0c064e8a42bc377002e00442b385fb0c06215ca6183eb077e1ba4248885b19b63374a1c485b86da010429e862f22f250e4bb28c9090af0ddc01e802f0ace14f47aa8345103e43446a28f7d01563a4479983e525f119de375979c8c7f3db42838f648c273ddc2868f6e88230d8c01e85670ab60e6435286030bf6159c1b683630c5e104435f8501002e004420683bf0dd211f439a94390926184c31f91732e1118fe1b6803d005e1beca0e8f772fc634ea309c6a506da180c00b801106c6103437487350bfa17ec1df847d0a0200bc30994fb10ae))))) (q (q (q (ReplayFast.packedGroup 6 0x52ac45980a90bfa5e4c0c68c9903da30c2459c3b7074a0cdc304855b1166235e639979291670cdc64c81d7195d223689a88f48517095c130979305120974183801f06120eb4050888d076e0e94304855b051522363288289051607140a992c301690a2e19b81c9015a07820abd457067a0cdc01580170672055c14589370152190c2fe89310312525448e817519325e4c197825d0b3622323f9c05519950a2e0ab945703ee093c146893b126e190c3f9893f0eda057c4974157a8ae07dc49e89370c8654cc49d87670ee624fc497830b0eba1d849ed86dd0de613442738901123e24ac0628157051611bc459415786160cbc0ab82ad0fe2235aa99d457126e0edc1d285c10c19543e3ba877713e953660ec9012a8af06a419b8f4ea83b007c1d692c9828e02825e3c95f12c21d9c4ad488d92660cdc00f83ad060e0c2c184891b127e515c0508615269906a619e83390b3a06a49648bc7283a543ca6c888d0b4a26e48b68924aa1f0cf419c8a0b0b2645b431294fb927608644ad488da59250742fe80a9035216741db83a5067a00ac00b8025075a0ce4a6c85a5111a1af437391f92f2644cc0c694fb29fb188c2c954fb926601e40e6488d8bfa02a40fb94fd0ede1db4a7d950f126627b4446841728ae1972446c2890056005c446818d2b21543e19e83390d7e165cbc9910184a24402a7ec33d0672283c8b6893ea9f70cf419c899d22da248aa6cc5fd015207dc19e833913fe1afc2c985970c465e4c128825d140e0cbc3b7899aa83b0ce42ce833d03524b245e394d929f6164c323862303ee0cdc1c7941ca9f707dc19b8339141628342d2877313fe26e4be689eca9b32f1c96481a90b3a07dca6c8a0b22de28343b9815f13d9536619e83390b260cf419c916d0c4624ec49e8767127d2f1e2ce833d06722f1c2cb82512319533e49e876b127d2f1e2ce88830d764b2405481a9066e00ac00b8973299e17f4890869d2f26062449983ef02de2f1c4ce54cf8b3a06a40fb8a0d299e283c3b58b131339533e0d48a0d259216741db83a5299e2674b31860ca99f07dc19d83390eee27b458594c5118a273c23489e12807139c22d52c98b3a06a419e83391412165c12892c9280551360af9094a5fb4bf450941a9835216741db83a52e6e5132a61c5a1126d51360d4940394261b1c0fb46178d7a1b9c8e341a98352185c2ce8ab122424e4420d94a4988309b46204617835202a42ce83370056005c55881890c2e24c42cf893b0d76220c8b29793123a0a340ba8923178f0b0c7e546178b3a16842d18a0322ca0a3410f899a8353500c2ce93a30bfa07dc19e83370c2e19740d485710d5a2f1c2d1897702de3c3a5e3c1f70d8e24ea30bc41b083a185c49e893b0ee624ba30bc5a3138106a62bb94030b3a4e8c2fe80a903ee00ac19d801f0c2e515c0d486bd28722f1c8be821916552f1e3ab833b2a32007c0148339178e05640a395faa353402c0ed8e348c2f191ca0195190b3a4e8c2fe81f70c5246a4140958f05ae185a8d4d17d0b46287c8d48a228c2f167419b8025003e00a419c9773195e185c0ed8c31283a028c1c954038bfa07dc8b394030c8e51342b2817f29861674a52833d0676288489894c7a93e451aa61c59d03ee5074a52c337067201e41c941e183c238ac0f58e06a89b16740e691670bfa07dc03c89c113861dd43b9899102be26d2a0ec9c113861d9c4e254038b3a1974058941d03b6500a2bcc337067233242bc8cd896572cac4a3517da2fa24f2a0ec337067238d42bc8e40a8070cdc19c900b0af2405a9d1c33d066e00ac00b93750d3e15c29c8c9b70b3e27029b7d16703094d965098a0925fb168c49b52c9876e0e948b286d50d3e1812940c24d0cde1b528b7d16f141946a63b589a4a2fb248c3ba893aa2df282c3ba899ca26326444e08775138542a650d8a130ede2682853c93702e625d284cca1714261dd44d0509593e2285c3b98a12a0f31b9c823ca1b0ede284a821c96f0ee225ea7f4ca1b0ed6285a799c5c713793bc60ec8e289d6f1d5ca1c4ea3938237fe23589b09b6f22dc23b89c09b3f367c4784db3840e176ca244d9f883223926bbc6a90315358e10f89bd1963172c49b4ca78362358a652c2b1056e2592646cc8d12f20afc4b14c8d856e0b444c64617876e0eb426ac6bf04c2099435e91a887bf076479941f789aa029419c81f7191a0f7c7688edb015a34ac9878eef006a514c0d581af1d46336c75b81dd1de1135619c81f7191a32941ef83311cb639446e983d5014e04e468b85f3006a4c3c73984d502da38a46538643080a4de4a7a8e77108a185c4254ca7994a07dc646833907be374c09c84d51ca2396c0538d17261e39cc2ad8ca71c5206b40b680350be60f541988a01080a31749bc8697108a212c433861790fe185a653cca503ee323419c83df1ba6394472d80a71a2e013c01a83d500da1f0c3e087c5104220ac42396dd284913566468ca5067207dc1ef8dd3014e345c01a8e5b1ca2531c70a43df991a07dc19b833907be167426a80ad072635dc65381cd196206c44924d778b3a07dc32f89bc99633fc47f4930f1ac5329e9618109022a054c7a2899105620b2c161897f138645bc4b344d5994a07dc19c8e5b190639421efcca5191a0ed401283ad07be329c6588c47189239cc73b84d51aee385401c81ef068a) (ReplayFast.packedGroup 6 0x314c0fb561d8d5a15ca629cc5302aa27e2b09c6a10881581619e83372c2557a6af4802b002e5814b0e818d0312220c2e78a16ac3b00ac00b916725760612b02c0a3067a0cdc61696052c271a7c2b95605abd22814051833712f24d7e0ba935f1fb557a611980a30e6e0b9c01580170d3a17240c68337022a430266dccdb26bf0cdc0ba88fd83ba3eea2e4c33d066e15ac2b985c92a3108ce9af88f904664aec46c4233a6be23e4af48bc7014608ccb0288fd0e6e1a7439886ed05d15816af480a303ee0cdca4a535fabd22f1c47080a303ee1dd43bc876f11fa23c447f935f0d4e23a423a88b102b623c2af4cbc711c207dcaf095e911f21de447884bb11d211d40ad88b0abd32f1c47095e1014607dc19e833b0d7657a4478877111ea23fcafdc0a90bca2242af4cbc711c257848c588b1097623a41da83a506760ce4b02825308be11a447655e183ee0ed41d28337067623f4266877511f256863508446ab2311a44f1550f93e2284c23889d2a9fb1db450954d982be132a6bbc02b002e1a946bb54cf860e584aa4acf4b28af1bfc7a8544d82b201f2a0ec33712bd4dd6183820e928f0e9400b8946a19f13b451250c1ad765aa27eac33d067253f266dc3371ea1332e50085f7142d2ffe5ff8a00978f054c0518337074a005c049895faeee3d424a1d1731bb9055e35384468147515c8608ccb014607dc19e833b02ae2ac42ab8a2112a1055e0ab89432182527c051495182be2406480895113fa1d9c4fc49518eda1dcc5134901943e288c3b489f482af250c15690c11996240432180a90146055c0d581f7076e0ed41d2801706760b5c1708cdb1562024c2e18fd512a25074108826502b245a436e86f92b1213448c9813502be256c4e1877311f21284bb7495b921a23c44c297cf1181254619b82130e1a257c4ad877302be253a4a1d0c11996240432180a303ee0cdc4a18281065e563c185941d0e1a2f1a4a1c0a322024304480864301520cdc4a185c312a23f5410b870d12913f561db83b50676098418583050df245a24a8c9010146440432189509287055c0d588b31202190c05191012182332c32881f712862546ac6941c92870cdc19c82130e1a25444a1895f12b605cc3b98fd31faa3f7474b8053259d430648080a90146055c0d583370bfa336ca4a897119325e4c7e58337219d332e48080a90146055c0d583370d76598c665979319b630dc4b890cf1f95332e48080a32cc62ac2480c0a3076e0e9448086050aae5f444808cca99b3232423a89d29997028ca2681f69203028c0ab81ab074a0cdc00b8cdb12020954126979303c2251e0a980929203028ca4a8157066e25d410c816f12ae325c64c97932b1d06a62e689908147332c66c8157035606a40fb83370432251c4d080a90146334cbc98ab113524e8c4d287730ece266448089ac814726840548219128e190c0d58cdb066e084c86081af2f86075c0518d66a1830cdc64c979318e62ac2665c15703560cdc8608cdb199607ac867c1d91f7543060d4833729b24132823c33d06721894860497182de05c44b84f33932236842e3909898e731cc6d0c5c30b8244c266cc21f02ad31d663a8a270ee227e263ac7770ed627f2639cf332131314e3bb8779143d247ea878a1f0ef227e2480c629083a1972145c28b066e31d246bc46713b922ce01580170ab6062a145c33711ae3cd20abc90105161aec0ab833721b24aec12682912f262474459891f055e3cd2145c90105160edc1d28c5318e64d743044c7383ee515c0ab8c5318e6336449d85d1138133663b7893f0ba22712639c3b7074a1822629c157120207dc2fe90471202515c14585f3066e0cec35e83150dce45a412c87f30156083a0abc15728ae248c4d089618ba22642340c6a70d0124060ab945703ee5644480491b94461dac50f490182ae515c0fb917d126e1734492428b82ae515c0fb8337003e0eb414589231236258449e94cf0eee24dc497864327b624024b0c28b126e07dca2b81570516248c4b086bb066e00ac00b80a90bfa4dd4bc98c3719960b0c48e49619236248c19b801f075a45f449d87790ede24bc49f8937219e190c480c0a10e1922ce35d83b7074a0cf401283ad0dda47e46d0428b82ae515c0fb828b1166251c4808c73165524060fb890112c21af4bc980a912ad24063b789570b9e256a459c28b02ae515c4808cd9066e007c1d686bd11665e4c0508cad03fe314a66cc33d066e0ce410d89a1135a02a432191712f26267430a8cd8916717cc1db8337075a1af410a97930c8618ec12c88b30fe5085618b82149203055ca2b81f7066e007c1d6890118e61c3405095a12bc2287c3bc876f13f24f6c51355e183ee543c3ba876b27b6288aad0c1f7135226943b38773135a4f6c4cc428b82ae515c0fb828b2b2331cc9a6d0990ba244c2639c3b7074a173c2e486048e1b4d34bdf82011d4d0a2e1458c730e1a207405697228e1b0a2c0ab870caadb0a4486c470d8e1a0cdc6659533994a25f41618962999740040eb8fca98e70cdc0f0428ba8ae070c2ad815703ee00ac00b828b2a3a0632459c33d075a0ce42cd85bf260e433c9a9428b8ab60edc1d286050ba2173c8984157a8ae055c14588b292030edc1d283ad0c8618ec2d9860491670edc1d2860b0b8a2ac2145c1570512515c19b802b002e0a2c19782e505c6)) (q (ReplayFast.packedGroup 6 0xed41d284cd13ae128c79d91371bc647c478a925103ea3dca8f8c1ed1bc544de1d2801729564b0489b513d83ba3ca289bd6c11ee5361619b833926dd35de95d80f91aee361416681f70eee0c6c19b8339226e4a0489e8f3b1ee20bb48f8934d26df10641c7534d8d76028c0fb833d067631d4510869f13d614fcbcc8f72a3e307dc3bb89b5135e2714585935f116e450623489b0a27b5cfc25189d30e6626ba89bd2bb01f235dc6c282cd226e128c4e985cd135d44de07c8d7706360bcc79d5119814e3a1a224c33706761abc22450c18886275a821cc75135a26a43b489989e67410c4d04efb9e6a3bec07d8ddc9b4315147a84d77876a0e9419b833b2b42133266dca170eee27c2629ccdb23e12f1e19b833b088d090e1418242960f0ed401480f5219e03c248dc91b0eea1dbc51341a98d4e0cdc19d84408147028c19b8f51035203e41d280170a933c8c04981e91bb915160ee8f228467243c070898883532f1c0fb833d0056005c19d82330a8a06a42a48c531e662c1c6d084c119b61af43738d7713ea44dc05485e5227a06326bbc1f7178e08cc2a281a90a92314c7998b071b42130466d86e70d7a1de44f880a9238e35dc2e889b49b4300ac00b9099269a36840c54b0781460cdc0fb8c53178e430419e856b0d4a42640d48b07123d430679985490056005c0c65079867a0cdca714f33814607dc62982330a8a06a483c8c7382aa247a629c549014600ac00b8f3318a6577c19e83370d3e17042b54c5398a606a42a28233014607dc63984c11122410a639cf330a922f1c05181f7067a0cdc0158017257631cc0c54f33a932500a629cc5303ee3ccc2a48bc701460cf419b802b002e0624639c69f18e615aa629c5492232500a4cdc02b002e4dbc0c645498a9230b42a481a90a8a08cc05181f713361dd4629907983ee130417390c0933715240d485450466028c0fb907913361304860c6a92282336a83cc337023643024cdc1f701460cdc7a88a1f0e023f2c0f190008a93028c19b8549133641e47a894570bee287aa2bc99b0a9214f483c82330a8a07dc0d4891f097a1ac45e3833d06761dd43b78979144e28844c682af05d60cdc0ba8fcaa0f3266c0d48545046607dc2609079227327c489bc779142541e60fb81a9133608cc2a284c119b61af42618549067a0cec05485e5209a1de44bb817519b60e9419b8fcb055e262c99d90c8a09b272c4fa847508ce2304a3789dc99b7336c4fe876f13e9336e3bc87711445266e0d485450466028c0fb899b09821a7466d8f33112241348c4892f0ee224fa826d56d126d410e50d877113e13cce35d8545067a0cec2f2824d21b1336e4cd82330a8a13042a4853d0352028c0fb833719b625c464b4cdb8d3a1aec19e8337067617948e388910dda410c0b98fcb055e26143b8898e933715244cd89791386336c587893c99b715140b98cdb1e32173450b4cdb876a0e942ce94c5142e1ccc262499b81460cdc7a885f70a9306a42a28233014607dc2a4833d066e13044cd95af13d61de4501499b867a0cec35d960513d61dc450095fb140d15260d481f70a9228143ba87771402280c4b0c9eb136e1cce19b83390b9a1a6620b838e8a9307dc19b80a30ade2f1c63941a9978e028c0fb833d066e06a42a485730ade1a9479945498a8a08cc5e3899b2c5a15244d484c1098626644c986991246457c66d4699978e266c2a489a901460cdcb168f51015206a42a28233067a0cec34c90790bca25c464c4699978e08cc2a285491352130c4c984c11332336c19b81a9178e15244d482330a8a13044cc869912ca05cc7e580a30d3a1ccc3768ca512f91a665e380a303ee1aa4a3b8733134a1b9c3b689ac8a93028c19b85f71ea106a6119802b002e25840d48549209a0b9c0c64549846600ac4b08017035206241568bc71336028c19b8f5120f2259434c8549134a4466b4b8b10a0f30b9c2fb89a88a93266c0b6833d0056005c19c89650316525c8b88801133a21a42cf852d0a9106a619b81f7178e06a44d480a31ea21c0479a504d978e25840fb9099209a4aecaf4504d8056005ca4041a992c215141198bc70982130c4cc899313422f1c0158017035211c44d291212bed06a65e381a919b711c44d249618a8a08cc5e380a303ee0cf419b896119b613043528733133215ac37389ad0eda26842e089a499b72f1c05181f71e6626a419b8f510e020cf4826856b0d3e1b1c4d2496184661514051811b283915161198bc701460cdc015801720f215144d4873705ce25840c2818d227226824b0cbc70a8a26a4051873705ce259419b913719b6266a2a2cbc7014607dc19b8961223215bc4cd94570a8944665e381f701460cdc37d8f510bee3ccc4cd496183ee1bec5e3802b002e446484c96a912c23ccc0c456a983ee028c37d8bc7213226943b989991322105c32f5119866e028c19e962d2d2e4464b16802b002e52640c456978056005c2e085cf031158b65e389a0abd307dc01580171e662644a4ac5d3031541e619b81f70146525483c5403961e26f29afc33b0672500a83cc233014607dc19b802b002e57a4b16873705ce4d7cb4b818d0d4a44e483c8730ad2f028c19b90c10146045439b48fd866e23f47ed535fac5a08cc051873700560b9c19b8017030a44dc10f802b002e061419b891d26be24c2b16d5e90466) (q (ReplayFast.packedGroup 6 0x117c06784fa90cb0cec19c80cf08c52056237846d13e91856234846511810c0630a8300831f063c06b89a8817f035c05f8a269027285c1db83a5066e182c2b7907902da25d416887fc900f0ee499f441784b6105a181c07f0605172634f85c8900311c473847ff823251fa3f6c519291d1f4eb338c128f7f1af4b5f476987a218323a4c05b2e8d1d0e1658b548e0300dc1a246fd8ed21d22370c561280d0a4e14991168db70fb4b9746d187863eaa35cc3c926591a8e032911487df1a741f746998856461a349c3f32519035e37d80d68b830f4495245b7845633d22a3d5db0da112f61f096ec89470fccafc44a187525a7a210c6492c01105e12995f286a30714ad9430987524bb2181c3d50fa50bee1c5925685ab0f34b7042cd8a3245fa137c6ab06a108e603b8390846b11bc464414592e224c40ba891c820711bc45a40d7831e040c06b81451332268411a8293132217348c64235934222d411a8473132508d61668990828b035c0c78103097a02fc4d6935f132a056c4c984691169035e0af8103017e0ed419d83ad0672051412f825706160c2418280d7064627f44c7891709f61a8c231897b13d20aecb78414582060a3419781450206251c17b8ab104720b8411a423982060bdc558823925760bc211cc947029e08d64cd97bc828b040c4a383b7074a182cbde92bb1335040e0fb81450ee602fc0c78235135a26640818a2509ce2654237815b1169040e0fb81450ee6063c11a89990292063c11a81f7028a1dcc4cc8155031e241c4be86e1066e2384640829b01c220543f681030932128c2218992846b07dc0a28773076a00a40c880f902be240484a830b028e056448680f111820b5411a8985044a1b8417d964f12b6204c26893d72b122f2431489ed032a253a0c8c15f02a623c20a7c30505020b5c1974145817e063c4d28a2306160514140832f05c223e401483b505ae03d44c583a502be051c4fa84cb122612848a6414592ee063c4d2814505a6053a0a2c18f134a25dc0af8191028a5274466414f82a623e20a2c9f5031e269405f8a23076a0e940148145029e244c07888f90996128411a914d131508d6185914e8323063c4d280bf14460c2c1da80290ff620440c888cd028a053c48980f111f2593c8a7898a8323063c4d2815f13ea0ed41d2833702a6132c23990c0817f063c0fb873d017e24040c8876702be2692111c7ff053506e623a88ce83231cf40fb80bf031e25444d440d7876e0ed413083052ee102fe0fb802b002e064405f8303097a274c95d81b912f21a6c58996730b3a035c4e141b983ee02fc18184bd13a61a4c0c8802b002e2c4cb39859d137a035e58785bb031607dc50b873d075a0edc31b86b50dbe25d450089371412088c13781730a5a064c06b946f13c610843df87fb10ca08d4380854681af25d413782230d6a232411c81b91e3a1fec3a180d7100d0c0e50b876913e102fe0c886db13860bdc0fb876912c2064436d80bf05eb12f44d740bf83ee1da40c886b506760ce44da8b130b6a173c4dc892503264aec4b3822304de05cc17a89b108be51bc0e380bf116e242411c830321a90bd60fb8769136a11a40ae88b683231cf40c781f7208626843998990831f07dc18d818f0e7a1dac821891b1fd21ccc4e1418f831e289c0fb82f5123e0c6c8989099082e0cdc19c81910c522cac1c785d11aed06460c78a2703ee0bd448f831b143e09e42e08a0522624d7c4f39099082e0cdc19d833925d626342338391071e276403485b70ba222248b7917d032225e22e0c1f706360bd489882f503ee247c18d9099066e0ce4be642f5831e07dc17a82f719b6270c2e38d8485eb063c17a8a16897b0cdc19d95a085eb063c17a85cd13850bd60c78a2705ea283444189c3161e25e4502802b002e24f40c58af285eb16d47ea42cd8b9a53120c8c5a103260abcb37418f83ee1ddc1668c730322063c63a8cdb2d8619a48c485c0831f06441668c73097a1a6437e8733208e27149af96c30cd21b7437994d7231224944d789b7116e26c44bf89b904ea064c34980c30d72108411282f5031d1bf634c81f7067a0ce47f489d314024d7c8618693137a278c5048b0f0d721084a61852d126e4aec4ba822302e631043fd88010f7e21a437e85468d3307dc34f94d705ee3fa44e988c926be56420c8c2cd18e607dc0c888e5097a24bc34c8fe90e66271234cc3b7075a0ce49af90cf27b61a6436e896f10ee44ac17b863a92df0eb46c287330b7652fa43bc611137a24944d789b7136225fc31186930842089443b89b8925f2c3c4e286990cd246244de48e583ee1ddc49745c191ca17020c8c2cd18e607dc3bb8191125f31d466d9499125e17062e082f713d524be0fb8cdb11cb17344da45c18a7a24bc015801711063f540c5896f15e627b225ec33706761a8425e95e10881064616688e503210bde8b385c12745064663981f71fd2255c487935f13c61ae406281911402459c10e8936832326f45878937257609d40c8897502e60bda472c2cd18e61ccc0aa88e4897b0cdc19d84bd2c2544de19e8339137245c44924c7383ee1dd447c8c7303ed35de10e917c8d330c5ca5e42cd83ee0c6c19b83391aee426448f9137059a1a64898513783ee246c18d9099066e0cec22386692d86086c59542cd81f207dc48d86bd0636426405482cd0eea) (ReplayFast.packedGroup 6 0x85e13a833706720e4418882170e3609dc0af81f704ea42a419b83392f9a0ba4180471f93b6275c3b78992860309d403c802b002e062ca9981451e19085e188871b02be09dc1db833d06760eb43b2879b042e4e8448e91c72f2a1c542ce86a70e3e0c0409c83b7075a0ce457a928b2bc5085e13a833d066e0cec19c821704ca471c38a871f07221e6c2f280ad1119085e3cd831102be09d419e833706760ce42cd85210a4e116c1c881a90f0601e405386a5238e098410b87888e37179438d873903ed1e0e19b8339071e0e4403c85d48e7308b419e833b05560aa413087148e3709dc116831102be42a43b285e504ea0ed41d28017075a1c6c0498739061a0a9c3c197930e5e46e42954783874a005c049876504ea00ac19c91452d42063403c81451e263c444a88dd72baa383239cc22d003e0eb405082ab055202d413080792f2622822f2c3b50052052407843118d761a748e342778e72057c39c87850dce1af417a82770bca2c1c18845e582aa1ce213bc7390f0a09dc37393dd26be17944e98891123d1ce62f28277105a1b9c13a83a5002e1e0c03c85d311465a8404987392a1d228e13a878300f209dc3cec3a5002e5a8408a80928f0727f43c1879d03ee1af437382f504ee54642f283a5002e261417280932f791e7635e86e705ea09dca8c8737028a0cf419d8715045e33c23c1c7830d4e0ce419e85e504ee224441686bd0dce0bd4a8c87370baa430c3ce478384ee1af437382f52a32185c9e48cf08e6f0cf419b95ae8bcb09dc41686bd0dce0bd413a83b5074a02a42e887830b8617344ad9519028a228c2f28737235a131c0a988a9194a235c4c548a981f20ce47e68f390606045c70245e591461af437382f504ea20b42e885c3028a1e0c0fb95190152256c2e6833d06761794892904c91471af437382f504ea20b42e885c3028a1e0ca8c86fb1146055428081f70e7a2c1c789840b109621843bd831b06230c4417448a38d7a1b9c17a8275105a17443c18277002e1cdc260941b11435464bde42b391162364159896291170b1415788dc860325a44eb89810602264a440d5d9134109de13a8337067209dc03c839090e70ce419b839090cb0cdc19c823884ef17cc4328c1b04ed219643286bd0dce0bd40a2486ba14e2802432c6bd0dce0bd441688b30be61cf437d83b7074a0cf401283ad10ca5e54bc991f903ee3c4c19c8f0d1e22449418e83d50806212c430877a90cb015464d482d99ba09d23dec3b5075a1d3c27a47098d2a31043de87088ffb1ff44d482d112c91ff616582c312f11e8e2b790792a311e7646b94fa8f13247c4948993043a25323a3cde90e1707746ec470791fe23e43b788e08dfb051478c468b92de286a2e7c9850f6207da26bc4d7121a134c48544d789ae13644ee42f982be063a17ac33d0676272a13bc6a50c2d09d64de80a905f20bd413a82770f1225840c7427785ea09dc4da4275932226d44e2827504ef27046db89b5067211c44d794f91bfd09d63b881f70f2a270c13a82ad058e30cc4b342758ee207dc3ca89c30d1622a489788a310e61b7c38589af26b609d413b8925116e173ca35468ba9121bf426884d3121221944d84301855e3d040f787fc85f30bd417c830102b226f4054897f0c2d0c0617c82f5136a27144de879d03ee1db4a4889c085f3270c06b82f90f2226f217cc9c301ae0bd44da80cf1d461e8c4de42f5937a0bd449291370e8e270441687650f4e1e6c3c789911386271436f868b0b8a1c1c18082f9129120b617a89250e8e270405481f701ae270c0af89910ede271430b86a714091d1e3d094988e0f035c3b28689067a0cdc19d88a310e620b44d786ab0882441424c85f30e0d0be617c86df01ae1d9419d8339291226e43a3468b85f21b7c13c80d70eca1b0c19d8339136e4e44345888b10d6228444094890e8e25244dcc4d10c22116cb5a89b109b2242217ac2f51382285c4dc89c30f3607dc506876f043a27149ae894893730bd44e089b706760ce406b87650f4e1e3ca538991138a222c10e886b11422524a44904709a226e422d958b285d285e50b89c301ae1e9c10f8990942f02a43cd86a503ee185c4e2876f141b057c4c84a05935e20b6233847510590bd619d83390f420bd406b89c32316436445b825308be45024ffc5fd0b8615aa4fec69d13d3185c4f3c24d28d9230619e83391181272e11589ad8d521a124cdc2552a392666373869d24c5263606781a90c29261689c89a091af20047b7946f08e2235a4bfc6a70d3a2002345c68b0b3e1b2a4bdc6bb0d7a314a4b8d13511d125bea7e89f092c31a7430b4681866e0cec340495b8d4e185a4a8c33d0676318c63385e482df06ac0158017030a0cf419b81450d4a15cc2fe816f12e9253e19e8339123a164a49ec26504b25e52498ca030b4627fa497c3370672193c329838e923f284c23389e2923b0edc00b8025003e0eb401483392f965f1c31b491b867a0cdcb0e49018d761af43d54235846a278a478c8f11425230e50188c308de277a478ca090b3e2802472c20704023aaa460c19d0b7e165a43bc25304c6073a400cf6f100211d423989f49003230440088cc8c2b21dc45e8615117521de43b861508da272a43bc9dd08e6271a434c0cf102b21a440a89dd08ee2792434c8c1119a11ac45e40cf876a0cec1d6833908b6)))) (q (q (ReplayFast.packedGroup 6 0x116c13a82f901b202fc0c78527037222ec4668467117906e606c81b901ae230c16f89d708de271a16fc5f72c5d0a6e0b881a884f305c40d484d102e2036405f818f04ea106c32781390c921674280878f0a320a6c21c80d701b202fc0c7876513b2264c4e689d713b61a4413c86cb113e522214dcf630672102c42190d11eb23dd40718e8684ef101498f937882e30cdc221827501b202fc0c781710a4e1eb20b8c337083610cc06c80bf031e08cc1da83a506761e3c26580f91136111c35780d7017e04640868117219209da06bc0d702e2170c13a417181ae05c414d823581b202fc0c782750f66284c17c935f046905c606b80d9017e063c14d87aa81af09d441680d701b202fc0c783b7076a0e9419b833b004a0ce420c841b28621ecc03b869f0db2094c22f861481af0cec3558337088d02fe06c815f017e0ed41d2833702a6132c22140bf82e202fc06c830103720b7c06b430182e209d40d482f9883221920b8c0d9017e1e3406b89d905f205640b841b98372287a17bc3370f450b7e3c9880085730cdca8c856f0df909b60cc863a82e3233c23989f8817f05c406c82750832219405f87a70f4a336450941b983722762117cc0f29a507de13a841910e505c613a817110ca03641da83a5098a05c406c8873032302fc1da8029015a0cac0a9814701e244d44b897d5032105c606c83b5074a131405f83b5005202c40ac832b02a6051c078913512e222c42398d9e82070cf419c88f122da2ffa06cc0d9020609d420c81710d4e06a619d833911ae3dbc40089f508ca4fbc4f2417181b2040c13a841908360cec19c81710b9e185c12d845f03520e34608881483530cec19c825b08be0edc1da83a5066e0094a188077102905c606c810304ea10640b88787019e056440a417181b2040c13a841908360ed419d83ad067207dc4c2868b0dce5da40b8826d0c2d05c60b880d9020609d420d841903ee261435381532bc905c606c810304ea106420d81f7130a06a40ac880082af0cf419b8d7e8207524434e89e901b2040c0a2c41b04e9040e08181f701b205c4799410382061a7435d815701b20e9419e801706760eb43cb87950e2a107c117860f2ace02c4bde41038d3a03641d281030f2e0eb43ca841f0c1e0b7c1da81571122033c27a822f057230dc0ab86fb066200ac00b833903160514a998fb91e823f3479e8fcf010a17841ee843908fe140c1d042df8d3a055c06c83a502061e5c1d68795083e08bc15c86bb002e1c4c18882f5049a1b642e99567028a54cc64a429b8b8e09d213bc02b002e062c0a295331c09040e06c8157112207dc081817101b1055e06c815702e3106413a415782ae1b9c0b889e7062105c60b881f702ae1b9c06c827508362614bb4827712b6543a13bc3b506760eb419c826d84b6051c22f84f682e3055c37386bd05ea0cf419d87870e3a2884a99872302ae1af43c087252f2a06a466284391edd055e0ab87110e3a05c4188824d0db2055c0b880d9074a0eb4329841f076e171c836417181b20eb40ab86530e4a1c8c1da833b0b9e033c0d484f502e25e54133815927a905c60d480d90162054c0b8953b12e108e603c81ce82af03640fb815704ea106c345415783ee0364081c275083609b206cc02b002e09d413b80d90536040c0fb8c531e6625ec8af85cd05ee0ae4054888303160514a99865f2f263c32081c0d904ee09d4439807702061c8c4c6410384ea09dc06c82390536173c439807902ae005c34e822f2ace0c443898102845f0cf419b85c70ad5055e06c8277053608e42e782b904ea21cc03c81570e6e51dca9981451f7254cc11742b9845a1bb4188422f83ba3d020abc29b01b208e4aed82770b9e055c13a833d0056005c19d82e70e4a1c542e4818d19e21e7403c8145045d08e613a8337067208e41c842b3926216942d08a0a842f1a9410b423984ea036403b879504710a6e0a9815684db524479941c783ae40a20abc0d9066e0cec0e381572bc908e613b8868846f0954130832e838f09d419b83390472036413b898c82e30ed4014952f01ea03c437681470622173a081c0771319036606c960304ea09dc06c8155020605c40148865002e1a048aa83a501261aa41da90a903ee071c120825505ea1bb438980f512e244d4458847511f1071e06c815504ea455413b810302e242a40fb86a904560cf419b833b0e4a1c5435f87831ac615aa0b8c029002e455435483b500561e6c399821703ee1c1c11981c70312091416f80f5029208dc136876f131605c4501426d931e281c0b8c0e102e23bd2081c0d904ea219434091550d5222d44c98103252611d44d242338ba2529210bc33d066e27fa081c86522aa1aa4115833d06760ce43cb89a502062654360845f0e2a094c12041c7927e24ec3b7892281b3055413a8865066e0ce40af821704661bb4b9a88e911b22384458869b111609b4be988030f7621cc03480d908d2234c0e388ec84670cdcb9a82170dda1b740af8233066e09d4b9a82170dda1b740af82770f361ccc0fb871f0536052411b429b856626944b2897d116a1a3415c829b29425f4a159c2b314660c043b7847511a10c064bb898b0d36088a11bc913120e1dbc48b4233931225d44d0888113a61a6c13682370ff6204414d8149121d085e2f2871b042e02a41808c5f029208ca180c0a911e9) (ReplayFast.packedGroup 6 0x33c01280170056278c4f883370676119444489d2802f024c05f8337002e0ce41158cc72ace333464b845102050096067801f0d7602fc05187bd004a471a067c01f0d7602fc051833b0672116c13c80ce8127007c11982748057007c35d8275017e028c19b802b002e0ce42e386cd0316471c3de80931fa63f6422889e2812702fc051801f0d9a09d42e383370676040c2238092820725ac4ef81731255024e85389eb08ca2732012c01f04ea02fc19b802b002e08ac126866f01521b6430785c7031621ac64b401f84ea0edc1d2833706720094049801f020610640a286050b620e3a0a2c01f004a02fc051833d0672191432785928207007c0498103004a02fc05187b30f5a193c7ea401f8126040c0128275017e028c00f892f0f65007e0128275017e028c497801f04ea0be44628a0b0206024c05f80a30f564d7c23789e08127040c012801f0516024c4ce8145045608b44b982af130d051600f8093028a27b401280bf01461c741da8337075a5e5430b86c1236a283c4f084d3199d051600f80931416009405f80a30be609d419b84190d021fcc4e797950d82119c4f04093804a02fc05187230be609d419b86bf2f2a1fcc20c80928207009405f80a302061e7c39181450d7e055a0a2c0bf0146040c3c3801f141e0094391879f028a055e0499794828b02fc1da8337075a1b048da8ccf028e135a081c025017e028c1db83a502061e443054103804a09d405f80a3066e0ce40ab810305f201dc3d4864f0725040e01280bf01460cdc19d810302de193c0a2416f82ae20b2081c025003e09d405f80a3076e0e9419e83370672040c30281710c8a193c2c98f4f056624ca081c157003e09d40b781030b62063c505416f804a007c13a80bf066e0ce41c98d350ab6172c2d88f0f035e24ca0abc275017e028c20d84190f51040e05f83371e9e09d4051807902061e9c4a7936482070ed41d284c503210096012827502e202fc19b8f510056005c0fb816e804b007c13a802511822822012c103003e055c012418f918a11d44e7415784ea16c45044103817e0cdc01580170312040c6658fdb03ae4052081c017005606240129331017e028c19e83370676040c66a8fdb0e2a3d040ef90148207005c015816e804b02fc051833d066e0ce401282f717fe040c0ab8cd30572332c2c9894f0e9a0bd20abc01f1411040e05f8337020641da049c3370125051622383b7074a1a9c3558604804b09d41db83b5074a0cdc01281448127589c0d4402986561eca00fc2750056005c00f80290126055c665817102df062405f81ef11f9055e19b80bf1ea1024e00f8029017e028c19e83370676024c66a8cd70e2a50047a04093817e0cdc015801703e607740f780932a8e06341889000812702fc051833d066e0cec64b8fcb19321c52014c0bf01460edc1d283370be641b430686090fe6191432797950af2334a00fc275017e028c1db83a5003e00a400f8157035609d405f80a3066e005c19d82170e22024c97e960d0ab6334ca1c4093851602fc05187250e2209d410b83370676541c180916904aa3264a49816e805324bc305401f82ae06ac0fb82f705be063ca8c855f03360c4400f80bf01460cf419d8a2105ae1eaa00fc1ab2a3207dc16f8311066209d405f80a3074a005c012801f00525dcc1c6809328ba0b8422487b313a60be49af8c84871b02fca0e4331817e028c1d28337002e240466b82e10a910c4605f80a3074a0cf419b801706761c541738cd7012630c40f48cae8337055c0d582f703ee02fc19b8d630336251c4d0418f83ee063c0ab83370e6e14e448d8311055a1ff48278c8c862302fc051876514265f744ba42df867a0cdc00b866f2c1a15ca0abc2df02ae07de13a81710b860bda0abc2df02ae07dc13a80bf01461d9449b85cb1026284a0abc275042e32c40ab42df83ee09d405f80a3076e0e9419b82df0c1624dc2e58cd119a65e52180c0bf066e325c0ef8cac851702fc14542df84ea02fc49780a283ef09d405f80a3031e24bc2ce80bf01460edc1d2833d066e0cec1d692fd0c16541c352872502fe07dc9d0891d2f2a1e1c5109533198507de05f80a3127a167413a85792f2a093411c418f8b3a09d41db83b5074a0cdc01282f7028b01e4a1840d9ac9638e206bc83d2ae502fe06b80bf00f209d205fc1f701ae051406c80bf031e09d43d982338ba606e206bc0d706720cec11993ef05be05144f889d308ca278a11ac5052609035e0dc80d9017e063c11a86cd066e0cec06b829b8a4e110206bc29b028a23240a289d308d2035a13cc74f08be096c8e340d781b202fc0c7850104f20e941db80d7028a181419d833908720c0422d851d0a3204e4843909b1dc25cf4b144301828a278a16fc1b901b202fc0c782350d9a2f1a14dc2f904e909e606c80d7028a332a119c14501b20cec19c81b9017e063c11a823308be1b34480825b238e116c3a785210f5d08ce1198145017e2682119c233028a24da119c14501ae232406c81b9017e063c11a83a5076e18141d6823313c611b413a89f10b7610643c586370272084a11ac14501b202fc0c782350f5508ce0a2821d12ad06e64168025076e0ed41d2833704ea02cca184171883608ca0a2c14502e2173413a4145828a20b20b8c337067209d420d838f01b202fc0c7833b0672193c0b882790536)) (q (ReplayFast.packedGroup 6 0x159c3b4811524961e7219cc1210672113c2eec0a51cf1113e19c844f09020f5419a81e3080a211497d857b814a39f2227d2c3022a029419dce7f03b239f219cc0532dbe0ce47818f07284e1c247824339846a014cb6f879b0796020404383d5066a120419d833903ba10149ac8845108607f4101883721a220ac2ec85dd0bbe49fc26793e11e5615dc35b857b18d63cb479883f70c8221bc2a783bf089e1a1c3df433987963dfc2b093d308660ce407c92c08677014cb6f879b258649cc07c833a8f373d3c7a994271b411d2e0d88d2e8243048439bc0ad115a211c3e280a50b8339ec86e8d18863f34f486e8f1683c702947464121824202b40f1400980124ea2102cf1d2992350a0f1d3b503fe34c4a588f0a824302b409041b39dee49fc795412180a606cc0f196df00a60f5419a94c9115a3bd46308c651e323c74422884b10864d6462e836510c2434410282030aee14bc2ef92ff23a215ec08f81211e2e21c44378899101e229c78f831f0e961cda0f1cd2f03c634c20d9c2350b820f540d98c5b080906ce1ea93870102210c0d990d124ca3c2a2e0c0531a6a34fc6968d410902156428794d3259e21146a188550bd2190c2e045f58bd217c41fb860d077e0b9c395848d2eb6063211ac5f5227a08d22fac2350bea1c260ee8ef68beb08d419a848107aa22b44228855104217d41b24355827207bc73d423586aa08d43cd8f73261e02947b88709284e3dd23cdc235015a34ea11ad57904690cde74681ad1e5d08d61aa8235015a350211ad2c301f2045405280ad1a5a120468c8d33046a1e6419b8d3d1a860cc46a243558f360d54383c04f07aa1c1c78a479baaf20d5605683551a751e568bb92a08d23143434841ada61e00d49d29265284a0d143ec90d10d2e1f144178843035a4e7238fc11f1ade11349034707a1be1f0c3e087c5104220ac42392e12849185e80981d71e31183e05282de86ab0f5430742df86aa1c7c1ea8d1f05be3a5a1aac6170e0e34d41aa83d50f361012383d5791a5e00e4932922f0fad185e30b8fbb1ace5e4438386430f29185e69880c59e1631a43cc80c50c2e58a23cfc1ef03d63d0229fc07916310d0629f83408c2f4e9430b42f987ee0be23cec3310be21cd23cac5e90c221e6c9d493df0a261e543ce81d71fb11e762f483f706624a9c7ef87c121b91e6e0408843036643449328fba8f2f0e9c1d18759026e13fa3cad011097a406239bc5130e6d17d628784390be91e4e0ee8d6c8be30fdc2f84791891e0efa383d01703ae3f72332c03518ba514c0d78706889f31a422786648f1f0864599478d87f602242f4864324e64f3494d84330df65c823c4d2651c3d1e0e94d91cb27991dee0ee90348e7300d4a2045f1891e17c41df47378dfe1dea399ce810e3f55e468c471ba4ca3cc2384c7991d0d1c1e01a83d528a6064c17a46fd811215ba374c5e924f11b361ff81391d191b2e7e2856f1f851abe76192b91dd91a46a2a94208d1b1cbc9ec811b005e58aa345c0d109fd1a060eb8e24867b0cf4317d2651e5d188680a81391d65185ea1290dd2c221f0230ac0132615183eab28d2e8bef0fdc26985e587ee4e842f0d0ed077d174e32e86068b9f075c681436581064c4205bc11f03fa0d9200bc017016d173600b8c7e8b93005cbd045c3802e5ed225fc017097d105600b8414819b005c066419f802e067a068c01701a116de00b90ee8b27005cb934579802e4b1a2b9c0170b6d15be00b967c8ad7005caa9455f802e4b4a2a4c0172a9114e600b929e89af005c8d144d3802e1ba2256c017269d11b600b90ea88cf005c8714465802e1882225c0170895117e00b90c4877f005c1df402d802e00b2224c487091250e4a9144418e5e0f76a119460876f4cf4962434188720d021dac5370c810eb628784ac874b120c926438dab9649921b8c643254d0d563179264867b434442194d2867710cc19cc50f23ca534a004c00910850cc62f48330866f1c0c289944f27bd0cc632284bc846b048c11a43118dee0aa217fc42f2871085e00b91b3078e0fec044835706aa155491184b92a9906ce019804f066a210c10b80c59086031441586b729b9049635f95ee818b0204019804f07aa0cd44228843108e434441587c521a64bfca6e937d00da065417f80c503661edc40787ef10e215ec297883727161204092430186161e1c9aa42f98ea2468217bc48526690bd6a7a93790d2e219a0d6c1ad23810b7ea5d90dc85730f5c99442b3a6364ea214dc66d092d0a2e388927c84f34a3c35c839684eb059c0c64243831200540b386af0d0908ce319926e845b179c10088792419085e11382290f6907de357824283bf06742d9912883731c8ca3d41a9a47248520d0cacf158e0874565419b8116125497b4191885610b495f9740831f1aac8f541738bb64b8a0b8c01725d659f4512416f850605fc11f4157a202539a0a2c0170342069c01641038b5e44a2067c017165a5be43af40bf87aa4fa2051d395225258d2049cdb103623582015d7ad0f6500961f483c106f60dccb4c8370803f0b1c3844017817e028c00f801704ea0cdc19c8419071e1b3419d829b004a02fc051801f002e1e8413a82f9119211a44e94025817e028c00b833906760094290845a804b007c00b80bf01461e844f140178126007c13a80bf014606e42e385cd0d9a) (q (ReplayFast.packedGroup 6 0x21cc2a7855b0c862194027953510f2372471c8e5d01124f1c2048e65112e0e9c979871d0bed21e606295791bb921ce43280c506e221e2432c0c510ca33f23c1c0a71a1d0dc63c6878310e603146f194d32d4a210c868926503ce031471083f71c4a17a41b8478390e61e0c3c6c0c50e151e0e0f3835b0a9e031402a878d187637243c18e608f1b0d6c0f380c507aa143c9c3884510aa37a43c68db88f0717a4321927301120fec3c1474b8a9e01543a5879901120fec05385e90c8649cc606878290e722a443948b1afae3982454c0c506ba0d6c1ff8069072e229e947874690e721cc451c0c52cd6376244cc397251e344a439c0c510e6226406288811143029c44fc1dd1b7d2266062835b03ce1e6445691df11311e663cc8dce913317a41e4856724e610cc44c86fb0c19226e0538dd291330f24448850f094a11f424085b71b7615e46e548918a0a57b2446c0a71b7d1e2642190d10f11222e0ee8e1885eb0bd471f488983ba388a399c1390e6522060ee8d0290f3379c9878ddc90e737240538d0c8f7703149e38dc28f33029c6894795887a49ca0f3c79503ce1e643dd4871a1ce36e2365c0c507aa210c9e3882b0d9638ea3dfc0c507aa210c415937d089a466c6f244cf80264f9a0f3c0c51bd6079c26780c507aa22b4422884b108621fc415937d089a1efc1fc813510e237623c8c5ed0f2121c62f38201253a186c23e873d09fd21be2f59574899f56640f3c0a703cd0d6e267880306b521ae0a297c690d310ac22d4865814e36e2424c0a71b8520b61e687230dd2149c41644cf9006133a41ec1d71bb120b62b185510696507a40ac1d71c41204e0eb8dbe9023205c17b811f089a5b1c97f468183de1a02255d509021a12aa407c1ed1e39200e0ed880183da3c2a3fec3c90e46149caa19745264e182a3fdc1db1aa11fbe322940a8fcb1de45af47bf818a37923dec7e70fc91eee0628db88f6f3ae4a848ee68f6b568c70847a7818a37a23d2d37b1cc5133e0eb80c51bb10bd609c8dce84070f54456884321a220ac86984cf04060bd23d1c07f113a556a3d0c7110f551e760ed8f0a8f37076c7e34795818a37aa3a5ccfb2572373a39bc1ed1cf51cce0538d068e3f07bc68946cbab0e466a332c1db1f7518be0f68fd88af7122c08692b486b703146eb431f83da3c6205bc05321a220ac04c80b725fd085e04a80b483cf031467e412189164902088c3fb0222085a062c0ad0e3e0314052812083670f2c0a4884882433a04abe8d1882230d6c1cb40c5815a1c7c0f380c50366044409092c309160ffc1ae831f0b3a439c0e683930af62c0495a865c8af716740db8092863f03140d98111258617cc1ea9671063e1e643328d74863f405c7dd97911acd079e09080c503660444961848b256a02b41e785790be6014c04383d52d4a59c46b786cb24624102090c0ad018a06cc088835d0242517425581e700a618bc3ca8f7a83cf079c18f44aba5e2146c096936d01965bca18fc05303ba5b7c79841e7818a0f3c0d9808706ba079c0ee96a51e55081691a90dc8243048402996df0409048606281b3079e021c1ae812103cf4bc4256851b025a032c893412187aa101442387c52d4a0c7a062c1e70956048406281090af5079e0ee8f29024302b4062812102124b0c39981e71ea255e46a0473383ce1ccc1ea81dd1e465614698473383ce0314052873300a65b7c3cd81dd2af234c2383c0bb01ed183e0ee8f20867b11fc282944f2751079e06281b302124b0c052844f067a3a3473f81e71cf90cf62e080c503660424961833c8b83113c0ee81f31e410b7e0eb8ea4818b031439b423583fe3cc2062c0c503ba07bc78540c583660424062823509fa4c3ca588f0e846b02b42e040c58e3e0b7c11a80c50c1d08d63838fd7035b075c80740c580d208d4062921703590b7e16f871f83661ab608484fc85bf02540568d3b1a820b7c69f435ba366153c2b091d306b51a1e0528e92866f06dc3a541b3814a0cdc0d981dd1cf906ce19b868707aa1014421882b26fa113402790d109560774b6f92ff023e06cc9038f308d0f12ac19b80ad0d0e029405686ad03ba3472356c3d5080a210c41590d100a60774b6f92ff27c249fc38f8d748d0f07746a443378956045c27e83370956045c05686870d5a1c26020941a8d5b0f547a896e7261e357a343c337095602b408b92c307aa1a1c9878f0f03ae3c8a343cd352dce34ba19bc4ab0bbe0cda30bd66b1e5d177e08b84fc8b8359ac69843378956045c05685c102da4b0c0528d41066e3d422e0c0a500aa12ac08b80ad07aa177c62685c11d1a3a2c99587c51d22211c20445df815a183c2ef86170d0e3c3c0d68d2e8d0f075c30bc7991e61183e78d81d71e5d177e25580ad010e15bc2ef92650fb21f14417921d063d177e0298f231a623c2c0d987d521bd1776304860d0e4a19722bdd2c31ee512ae0908f292cd60294743444f822a13f21e5c11529550ce635693f8846b183c30b41e3814e3a32090c3390796177419c83cb024208d422788ad108a2154240833507aa0d942ec84ab0af612041ea833525f6078a255d2c324e6159c07c843309561da2227c0a51d010f2e456884321a2167487392651dee210c41584cf0aee434486981fd00a621140908041046a021c1ea83ff066a0d942ec8f231e6206cc1e596a32586) (ReplayFast.packedGroup 6 0x508c3978f3891b301ac2f4864328e2231245dc8b700d60d7445d86b9241e3c4a1a8cc7d18f61a12133c6bf04ce098435d8c9d06a22af2460c137112922de46088b68bcb17c42f248b7916a1e34a1388b691af075c79348d38a0e396a468d5cb24fd233e0f2900c919b37dc0918e54919346b498347bf879217a492586090c1a19143df48c380860f2a45ac8b5118601ac2278f3903b222f2462c1f11e7122d60358f67116a230e3c688c183b622f60358f26917701ac7a448b5916e01ac5218f39015a076445a48b780d63c9c0eb8f12916b01ac6b5900d009e571c5eb48b380d622b60f688a983b63efa451c5370b2e21ac06696cc9137544444d489f843e2e94b588ba68b5708842d5831b0eea1de4b578bfa82d7125c0b5842f0059226eb9484970cda15c244cc07711091e1637387850e6922363c2935486e320d43ef837090f35b6c31d4873866a2cb2432c49310224fe4a08975c8537134c14d8734905b01ac742481181164b9c1df4809a7f233dcbae47bf89a61cd23ddc02d0f4f10bc05e478d80d63782399c1d903d63efa365c1d9204d185e1268259039e58322b0c5b70b9a36221eed7c31c0d0eb60eb8eaa86b7075c70e433584ba44a48ad411183b2387a062cdbf03b23702035c11103ea015419a83dd06b603142b0806b022203141ad81f103b62f4c6368f2123661e54b23433582220eb4018806b018a078c19a835a87ab17a4be44335acda0ffc1ae8f71241e1cca035c3ad07aa0cd408881f50d960d6c06285610222185c08080fd01f20eb41ea84990062013c1ff8809080a06ac42381db0f8a0054948806b01aa3cbc73e8ef71e4204a4077968b2f4a0b5c3c4c52b02c10cd619a93868c2f185c1d646cb82220eb401886cb2cda3cb2399d66d1efd1b2e0ed81108883159c23c43ad83c608bc08843358222013c421884721a21f149bf90d2818b04440ed8f232afa0cd41ff83ad012a03140f180b4875b04440f183ad07fe07d436543ad875a044422081e30e3707c4b7546cb8272349a1d6c3ad0e3655f40f1811103b635b230bd32102210cd60f18d34845f076c69842038172157a0f1c0bf03ea044205fc3dd06b6080c95c92730ace078c05f861100aa04441ff81db253231b4992420383c604441818111088207c40ed8f2083c7078c95c80bf045e029c101422f822202fcb8c80a70d95078e0f180bf022208bc5e9835b0c2e156c0e28111066a040438d91731e6a3c8c2f392910f4651947a6471babaa044230bce3d022108be05f97192232044418183d5269200049bd42039ee23a2c1178f2c83c702fc0f192b904064d2c42190d1014e038c74541e383c60eb6088830383b63c8a101c11126924d2c000918e83c70c0c08840bf83c6015410180bf0c2d0bee2b081c5239e0bea0f1c0550406078c05fc733017e59dc38d40bf875a1e242f4835b00a60f242b381110c1a1c5c0f8835b18e2079c2bb80be8f130eb41ad92730aea17a41ad83c924e6159c30686a70e6a1914be443ad8bd2014c1ad83c90ace00f41ea961b0c1a492c456884321a24bfc08f943b06b61bec9398433022211142138429075a03e40788ef701fa3ca21d6c8ad108a21541d68f288e670d6c3998567281217a4b0d878902211cce39994088e9717a43064733814e0d6c94785e9115a211442a9273007a492c222842700f217a41e485670c1a1bec939843323de008cb8e8e8711223a22374c1f103b640222cfc1f103b64012101c6e90e961ccc10183ddab4e0442101c05507ba044401b835b02da080a1eec11107ba1ca439186fb08820f34029835b03b622b49da9505017e211442581f124e2086c29e85770b3e2184437877f1956480428095c48e671d2c399811108821e260f881db014e3a923a5c74b0dd31ba4b358f228e971ba408881db29c23ca2399c11107fe04e40ed8eb28dd3029c08886cb83b639f2268c1dd1c4d12ae67e94b91bc911e6397860682270f340894409a4ca38821afc5e90c8a18da198c757147d0bd66ea81231bc90446451886502220bd4456884310561eeca5c86ca859b0f3432286e882231e3408841e7a36601149f595752645044617a811100a6079c0628055059a54d473483f7090a146c4088097066239d2166c111059a0bd2198c84323750b3602981e7018a54d4166884323760d7c6248331187d0d7e1ad928f03ce0314641864510590b360f380c521a220ac97f926527c2047c22692071c4104460628db90222013ca9a82f50f7e22b2088c2cd018a227c1ad80c502221524605411183ce0bd41ae835b018a0ffc0538089078e01146068110859b0bd41ad91b303ce0d7406283ff00aa0b3403487a70f2a483c2a78478859b0bd40f3835d06b603141ff874b0f3222642b39273059a102428480a71b9a102c4218847105620fc1af44798bd2190c9e687170d0a5eec61042cd911a15bca84851b0956029c96c82cd1b8236ec883889b053214544c14409814e372a1afc43307aa0d7426884510a1252b41af84790b3e1b1c5f1852711350bd606282f50e66305a17ac2f5018a079c1ea96a50e66398472e83311cca1e24204473385ea534c42190d105ea03141b8d2651bb10bd61b880c507fe0bd42f987331b9204e471c4733818a0dc417a87332af2222a399c5f307fe1ccc6dc42f5818a0dc40f3835b07aa0ffc02a82f50bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c1e892bf07e60c7c2f4893f039a0e644a7404b863e20f444d8c8900ca1914b7d83d10a76021c95f81cd0096018c2958c8902d6125c22e86690aea01ba0b5c66d0856109c037c6d3148d01364978aee80970c7c41e83d10a76226c02180650c8a32240e68087257e05ac33484fd02aa42b436983f3053618440b586dd0de21bdc20588470f8a20240da90f300de2ba458f8b1d16361acc025804d04fe089417e876711492026b7d8ae9163e2c7458d87671f69019618f883d07a214ec432889b008617a404392bf07e620242b18c89039a2534032887906d632fca02495194a6298c52a8a610eea3ed24a6c3f302d61bc426986372f9618f496f820f0b26093c18391cd0db20d2c3d5852b035e291a44dc53b107a021c1e892bf07e6253432286430536226ca91494d90ca14ec41e808707a24afc1f985e9127e0fcc2f488650a7620f404383d1257e0c7c0e6889b2eba134c24b842b2b0221e44a6816b06d6253eb7d8b00929b003c4a4c399239924fe94a81a38b0a1ab40d1887882d70fcc0b547378c4a436a356c3f30b0a5f141bc86f12cf114ee41e86ad0a76190c322883d010e0f4495f831f10ca1cda49ecebf20d241bc348c0490d211cde39b8f4f29623a0239bc491006624ec83594411dbe3b9439b8edc927700cc49e8543127524f6a9394f50a0a144c1ed8eea8a7720f42f483d1127a24fc29d883d010e0f4495f83f30bd24e842f98055127a4a0c29883d1010e4afc24883f30bd2124c43c894784c61174ac0453b907a0f442f4893d0a7624fe352860a8a7720f418f808707a24afc24a83f30bd24e842f98055092624f48b4853b285a4a0a49ec83d010e0f4499e92be92773a2c1598f7890cb029441e453b87e617a49d0808707a2219495f416987e6162c29d816910f124de18b935492671d942954931a5064afa497cb1d0ed62c7a495c061250d1bf61eb83db1aba1bf468d491d86d2456ca3a483d907a375c41e879c9237145477244f389e60de241ec1ed1079245e86893ce9213113426d42b385664e7a2d3c0390b4d0c7e053831e92030f342f4872f1245206e01c881b249d21464288fcd03b23ef2428c1eb03ae400a18fc0ad063d05ae0b584970856560218fc31f104f22b442847378072150ca7697ae863f0c7c39b831f123624249b489011b9a36f46e1854329fe209c3dc8ca91ba606c490c431f9212246c60183cd26d224042f4831f0e5e245c48e8923806e0f6ca7594f4923b542431781ed1f1a048cbe0809a922f542460183dd122e37ec73393ab1086434449592b6922f54241ed8405108a210c41090d129fe37bc70792b703fe380a18fc90926d224040f08917063e24740f88f0c922f0f6c48b892303d63c62495c1ff1c45248e1ed8405108a2084a7f8dd68d3f1a7c36c491b92361cdc48d892329c25dba494d58104d1248e48d8901123f07b4332491d87b600dc2a194f49237240448493691bba36e46eb8039121e537c72f49179c625b9c70249099212246c48b804f1202247432185e928e2013c0f681f11f9924766e28e351c1200e41ed8643079a17a448e872f25ae181248ece0903d638b248dc04f1236245c0278901123a249401b804f0bd207b474c83db29ea07c429e961b1f99245e027891f1fc2013c48b491f809e24044918925006e247c027890103da248a492c1ed1fa5248e6e28e351c8e5ce4704491f9d32537c7f1491d9b8a38d47258e09121f0f6cb73490187924ae4487890106fe016c1f994b3235614cc8e686932f4e300c21e9661121a542496c891d041e4d1c12680a903965aca48ec7170bd24d5c31186f91356441c89d946292373f8448bc1ed1c89244e8948638921f0f24480837f00b652cc5e291cd0ac64ba2486d10f2dfa072c485c25308b924260278f5692032404027890783da076c7de4901809e23fe70481d71c3523f61eb83db1d9123a620888e891f317a43f786450e4a468417982eb0e9a544a448c84510aa2242478c2c717990336066826891db482c05c802c91d30f34090c10d024122f6195852a916f19143929226916b134c899482d8c0e4cf498a42678ede2afa027c04f04ce4b0ca13811711691e3607f8df684cf099c3c6404f809e22da2c0c58110f10e362f8916924b9013e0358f13105a099c1c6878d0bd20f3404384ad014a01ac6908ed5009e081245dc8350f925082416c26711750e361e6806b105a15e40e3838d117922ee03588b3815a2142416c5e9079a099c4598087095a01ac41681c7838e3fb2416c8d1105922ce035885186b6382a416c06b1f1e075c7cb426780d60d7445d88b711d223b4459882d09165a24086943f256a1184133885111c23b5422888f9071e2ed458892bb161643ec8f9485180d607c40ed8f39022640a4219805300d64a84418883510a21f7c932902b2e6640c2133c48b02da0f342f486430a9e156c30282672c361ca438b9607258920b647488f1105923e676a85e924e6159ca5682cd2c36531476d88e11e72142c18e8b9302be2f9a478c8b311da22dc03585e903e2076c79c81190e5e586c2b388f1006e58ac40f95d3205123d607d8efe91e301ac8328f9f11a3014c46848ed916e01aca8488c491d3029c45d48e19dae1b1c76d48dda90626fa45dc1ed00d622ec69c48d9a1b2093c9aa48bb916e01ac45d88d91ece01ac8fa87c303e2) (ReplayFast.packedGroup 6 0x18f2136d0cd04d903fe3c680ff1cc91e3608080fb1f5d1dde3d98f450a1a5eca3a1d5ff0f1a394a399ce5311a6395237ed28301e11b764678e368d5b180c1b1914909a6008c0c245df9e7a39fc79d85ab80123be22d3c7510a421ec22b5c399153114ee0aa8bb889732fd45f8876f172d03fe07f8e0088df11bc52f449d9e7a3d142868aa888df2acc55d43b787e618dc1b484fe871b23dc475846f115d0c7e1cc837285a32ae416842cb85962a8a182cc090e862d8415b8b7885fb0bf48bc8f5485fb39b47218e65109a345a168ca9d05962a2a166c2d116da0b0c5cd4299859a0a6472e917920d10b4616882cb16b90b362868505057341bc8bc8e648533144c7be427b94ea0b4454e4249876e181a0daca9f155611d451441adaa1a4b2c8e641a383460aac0d1824f060a447417941a385e20bbc140911c80cb07fc025402f805e019478941698e663ce2032c02f11ad012e02483e5273a1f5404c402f8bd2012c017864328e2019436e4071a3321cea017c04f00ca3c44032883d010e012c2b7831f009e17a403893d92c3600bc021853d02d2363ca7a8d8282d317a4b0d853d27b2010c0179545010e15bc05288fd0a7653d475e869120c501c6027883d00960194043856f10ca23f40b496e70bbe01c20b4c1eb20a901c602781eb2091019641e8087009615bc2f9805507a217a41f992bf090e01943218777274215ac1664065907a012c2f494ef010e15bc18f806500e24f64b0d802f008614f40d180a52df605a41eb94f51f1a4ca474b41a38dfa53d46aa4071863e0194159883d010e17a402594ef10ca01942b796fb00e205a41eb81a31f1a3a5c12491d083473c64b7d803528820a640ec8e9282d33f6439c8e9e80cb0c7c41e804b00ca068c9ec8043010e15bc69f81691a69068e18f806505f905a6b7381d707ae35ba032c83d0096021c2f494ef07e615bc03282ad27b2586c00780430a7a02940b481b5034606d401981ad07ae075c7ca93291d4d06b60eb901083475b942d385010aee30541ba827b06f105a601985e929de021c2b781af02d23b0483882b91f4105a6a2094f507ae1eda032c865034620f4043804b0ade01c4032816880e320f404383d1257e17a402585f300aa0fcc26a8487091215bc02192e527d60b3421f8071097212cc900975d0b16570c00e93b121721a6422e844b02c2094cac78640834720f404385e9009653bc43280330ade06bc0eb8eb11f320ae481e416983d6075c80040658066150ca7a83d703d63cf2025c04f00963c4441e80652a8a17cc02a83d1010e4afc0b4838d0eed05a6025831f1a5e21940258f19107a01941e5802f03590396395860c80cb012c0278f110be6015441e83d101ca15e40b48065034505a6025831f02d20ace6a981d91aa105a60258f1910ca20f407296fb010e0f4495f85f300aa12342f883f30bd213540b482991e1e076401a94411d250a6674a8fcb006a312a0b4c08700864b943df40e581ca0c7c0258d2e81cb20f42f9805501ca01940b481a280cb021c1e892bf00c2019435640e5907a021c1e892bf08fa0fcc02585f300aa17a415980430f7e13f407c849d1f9e327c7f988111f22029474e91d102461f5c3f480e505323f0224ec2b3107a17a4021924b09fa021c1f987bf00963c6418f81cd048a05540a996fb093a141478b449d8a7a102c5718aef1632212c161955d043619142fe87f90f723d1431485aa859f00d4abf42b390ca012c78c8f0f006a06b66258e7a80970c7c027804b1a6e012c41e85f300aa0acc1c6831f009e029440494b11d05012e0d6831f1a760c7c41e85f300aa012c159838d059e06b4aa28865079600bc69f8d350a8653d4a9383db0a2634aa0d6c5f300aa012c15982cf107a06b41c6c3d10bd2021c1fb83bf091a190c9d0838c859f230c41e41ad907a012caa2849d1ee221940d68033059e150c48d9526893b00cc18f849d101206d4a208e81006655fa404c0331d164eeca20449d863e20f402582b307a217a404383f7077e12342f885f300aa0184aa090db0b161a14395860b0c4a46fc278894885670c7c02782b31a6e0c7c1598d3b063e20f402582b31186551404383d1257e1ddc62b849d1a7e206c35cc1d71acd12766d496e51b0d0ace02788091eb2202441e83d1009e0acc35c925d0a7a14ec42681d720150ace41e804b11862024019883d0096551402780a5093a24ec1598ebc901320f402588c3107a012caa2808707a24afc3bb831f101241ac052893d0066510476e91911dbd202641e804b2a8a021c1e892bf0eee00cc052893b1d02312c0eb90128eef0fcc2f486430b0a5b62359c4330d65012e02586dd809e2142359c891275114ee0eb901e893b3b24625908c80970c7c02582fd83d6075c6b241a3810e0f4495f83f30bd24a5432181a282d3021c1e892bf092612541f985e90c8616149d096d922d205a4bae4175a35a521415241698e3a05a49414065810e0f4495f8493092a550432191692679012e41e808710ca012c1f985f300aa17a426a806500865e7c3df4065907a0f44043853b009617c418f80650c8a190c0e696fb08860e6457b82fd160a17f439a86a915fa05d457042fd810e0f4495f831115ce0bf457d849d057e075c80242fd89c6056c57c8469145905ae09b875909f101be3bb82b51e89019629d8865107a)) (q (ReplayFast.packedGroup 6 0x17a4bc392830d0a05d438342d182aa054c32295db027a047401796810bd202d44c095c92f0654c214dc27b07e600bc16888d30c8a457c4c5803d038201e4a8e9445031a188c013829b2b6e057c0a380ef226a258c54284e3056e29dc53c876d14f9138e79c8515152d0a6e2f4827b11a6180401782d1131600f40e0951d031a008c909805b00f247341f986450f120a6c27884e302c11e26469864504f618041f9802f05a2262c0e0805b00f224ec0dd80a90af226343c4489b9e723cf419e889a9317180432283f3016a440c044897d0b6e058409a81290535234e168827b131601e4053802f007a0704a8e8a99226a022c91b933d11a5263e8a88de6931709ec168898b005e17a405a898f2f1a2074881953f025212443c4498b85a209ec0179681131600f403c97ed12a30fcc045923712a1262e13d83f30bd20b440179681016a5e3440e898b131f44d4be4856a89d313a479c498b92a204a411880ee85a309ec1f9802f05a2191430080152266134c4b5c01100460622168c98b04f60b441f985e9131254748998251049e1b9c4b5863c931700bc13d82d104920fcc38e8989186654748aa8251049e029c2d38911041e05843c2930692d7029c1074249a52209224a8c5e927421c74388928302ea5822168c0b504f60fcc2f4802f2d024e844c0881d05470a8cbf683d507310a8e094953f01de124c3758231135a133a13dc3f3005e254402d893b0c0e191413d811d02a604f40aa82a3038201e4a2286250c462a24168918d059516a65c3821b16710b46045803d02ee15cc01680e906310b2e856892e854700bc1518c3300290a8e08e8645005e548c94880f7235a2a24856893f12c509ee303864512a2016c017803d00d20fcc0b685e904f630cc16891350b5201f4165815f028e0a04197958f06161904151827c8b53016c01e817700f22ad48e68c7700590b2e89a8645005e49dc22185a9059607c4b5c42cb85962a322d4d1351e8a13e43128a5b1e7d13e62d48a6504322952168c27b1866181c32282d102be051ca398281227e053c197866d26da097c9ea42d184f630cc303864507e6254427c8079288a189431182d1120b24145c68b8b12d5241610d896b0ede2cf22d4c21b14da1dd453742d185a23d1227cc27b1866181c322895100b600bc01e807d09f216a40b08905127e04b485645a98c8a00bc295814925225a2a27cc3f31e8a3e0c55c8a5b0c460da427c8bc32c6242b227cc52b0292124427f427b8c0e19144a8898b226a09ec0af8147131201e48a3912d15122d6cbab8a96854742b41b484f884f7262c89a8951005e181c32280a907e6016c49d89890356070403c81bb288a15dc312862305460584280827b0b510a8e0a482a3035a0ad409b8f452eae58da4c5c951005e181c05483f300b624ec4c481c100f206ec4c5898d825606b24c5c03d2a4653c40c64989802a00ba4c3c895223526161f9922d01ee46b40ba863d0542083a4c1d43f13060584079852b235a0eda4c1c443029204b49ea446994562a842348aa491a70fcc02d893b007a17a4a1f88c9099e557c18988d301e523261f980f101ea48b48ba88c893030fcc189955492cb2a4452f821d14d5256e8d69485220d25460178951016a0fcc04480450f7d254605a86070c8a01841f9896512b625b44a8495b8502051cac791be92a330cc05a860712fa19140b081350266027c09491350546258cbba895b0ebe2544334927492b7256cb1b49518c46296c10c895092cb02d4303806107e625b44c046cb92ca18fc3654981816a181c4be864512fe1cde0a38737237d25fe0b08135013e04a489a82a3056a5d5c534821b151d25f6322806101120fcc2f494370c4a30f41bc83990a56138c94d497b9e8a2ae42378f828fcb2dbc3f28b6a92f35d5c5f94673aeae2e5c3398bf492ef2da4518847316d525d654e8dad15150ad65438a7114f60ad45394973816a050caaa486786de28da0cac19510cd25c65748aef16360c8458e48bf939227cc23a88be92df0fcc05a806112db1cdc936496996965e245a6490580b62412427c2a3026e04c424782690d0a114cac0427d94b22ab45558aaf178609f453440ffa15a0fcc1518147109e241449f80ff155a2a0415a8a8e920b0fcc31190f906f1213e08f8f4512ae241418b80ce8b533ce47a2840b109e25a440d85a912d61dbc3b38b8c92d72cfc10d8b8e92d3299c10d8a8a92cf0fcc229848d06f2188c27f42c7a15a0b1a4b2c50d0a26167c72e49639e8a49c4778492f927e24ba00fc96d003e27da4b0d75512b72b0c5628ac092af3ce47a28515127d123e247956e929b0fcc311977f06f1252692a852a89e70fcc31184f2927f2e74b578bf70ed62e6249ecb91173211d451a493b8d8254e2497c2cd1e89246e1f9954109a91e863d0927d0f5523f65be8f391e7a3d142868bb891af016c1f993a110f20da43de44e99e7a4fd444d42c7858e13a45c042c791ae0b1c15d8b7491af2d5c15a8b5c91a70a840ba48cf97762eac23a8a38918707c470e48a5856e2dda44dc59f1c5d224618e8b8885875f2c107863c85630b0c1588b5890cb1ddc79c42afacd22dc41578b828eef1ddc79e483d8f661d3493e481bae9a3eb47ce80fd20b11d0e3a18f38901309a43dbc3990d2509b643b826d039d1e361f983130eb20eda189c3170626) (q (ReplayFast.packedGroup 6 0x92408e913505460a9e47b88e708ea22ba151c55f0f4e4afa074c02f02fe016c01e95f500fa5de42b2824104a630cc1f9893b2d0217a4151811d02aa022c124855f0c0602ec20880e9091e4f52151c0a7005e05fc02d803d2bea01f42b28241049e094c1e98c3304560fcc49d82fd0abe0a8c1539135017a19ec39a820f09f2258a153c3f300b624ec01785650ace5a042f492830176260a151c02f05fa093c129968107e6169c0d69135122202f433d842f054e17241078a83226a3ce473f8f3d034216ac0918f9a835b02ec208874d0f4103fe09f805b005e00f406385652d0206b432285ff0bfa092408e9665059a061407f802302b64afc151831114fd0b361f9803d0c8a5994b4085650bfe09242fe805b02f201e4a2291cd0c4631dc16640ff8bfa17fc32280a907e624ec01785652d0217a414a818501fe008c427896706db17c4a1c42cd805a0a664d38962835b0fcc09f805b127600bc06385652d0217a40d6814d161201d403b815b02861a4c8e682cd2f060c6435687e70dfa550c44a895b05310b362d387b12d5a1d4c3f341ad827e029c02d802f007a031c2b296810bd20b340d6811d027a05540458249246e0e9c150807908be47344c382c68543022c18c8984835b00bc2b3844307e6016c49d85e92f060bf41b681c100f2117ca2291cd058e10b40d6911b18ee50e424882a101e50db6017943d00b600f41f985e900fa0c6435688792a860da4464913508d10b36017813f007a031c2b29681059a047409e815504920e9c30187b30f5e29143a6875306321cb2166c13f014e016c01780c705fa5e0c1668079221a117c8e685a722350bf604582d1a26a23ca166c02f287a159c22183f300b624ec01e85652d0217a403e8319030a21e40118369059a180c38885f712a20aa489a8a7f0bbe3ce2166c3f30bd2550c464843112b60b42163c3f300b624ec01e807d239a05e4068955e81ff14ac07f8160856b5bbc79c42a39e8a245414d895685330b1c432424987e6016c49d808b246e0a8a09fc02f018e1594b4085e9027e02a42ff891b0546047489a8249227e1914b31802f2d0215942ff80a9054617f405a815f028e01842db85610e1e25348838b5b1e8a5d5cbaa4249818e04fc2ff802f0aca0924120817b0306094c05a8285811201843dd85b68493031c09f85fd0c8a02d4142897d12fd04fe1248153027d09be22b80d284d70bf47b6420ba35a0b0a09fc24901f20fcc2f493a1005e031c2b285670a7a5a0405a815501120184936820b2f06047494185c904d630cc2af813f01d21044247886504de3db4bd986dd22f21cca137c2992f660bf2135c0c7016a02241f9802f2d0217a49d097830aca092408e92830b920a8c4c08155027a09ac1668231235a5724bac90ac84d7031c05a808907e600bcb4085e927425e0c2b28249023a4a0c2e482a313020184936814d02aa04f407c85f31e720db48d681752b925d6433d82b509d209bc36a897712f209ac34d867286db159494185e92ba20ddc208831925b6123c14887768633004caab42d196c650e215dd78d051209b2124c02f018e02d4bc18249226a159c2b5424981120fcc2f493a10aca5a0494181292a7e1724a1f80f1235a0924009802705a230cc89f82ba85a306141488289057730143d58962856b3d14bab89792ef62fc2151c08b12610a6e02d83f30c46112c1bc4293a3da3ce213ec4cf01dd09ee30088b5002909260ba86f305425f2c88f4231855e2ddc5af82bb174106b61898a48827f1ecc3d4813f235a03dcaa882310649044634981ac818f00bc088827b04920a1403a80c717820052063c11104f60924142805b00ee4734585815b07e6511431186250d2600bc03a893b00d202a40a6816d02b2050c06e87e70632031c89a831104fa225485640c7818e17a400a82410cda42e4bac836c850b05341f9802f0bd202d44b9815902b6050c03091bf0c4a18a461e837907320a4c88b83c924e60a14887857508ce49241529135056a255a124c111053601d4017814d049244d403b8a9885370a6c1f985e9274204440a6802f2d0202d44b98143103a46fc105887505450a6e1f985e9274209ec088802f0c0a0eac1d3829b007a016c03b92370d2647340ad815902861f9c44a90b90cf605d447e429b8bd218141e4827b0222053405a815b028646fc105887516160e644bd9395131e5d4a13dc111005e056413d871d142a0a6c03a8014853700bc05a8143237e082c43a801484f70fcc2f48645274200bc30283ab053600f402d923700ee1a4c8e680c702b609ea14dc3f3016a056c0a18061237e1ebc3d9863305260de213dc7af0f661d4c8eb411187e600bc2f4827b0df60a6c07c811d02a6055404582d109c618042bc921309a611f43f18015022201e444d90ad16c9044644d89630d960444254c40f1bc1044620588450f9a2154254811124421c6a271c29b023a022c09e827b005e17a4271803d014e13c40e0933d2a3a0634013898489e300bc08e89892a3a093c948882c89c70fcc2f493a1053604f408e827b005e02d449589810416207427188772e1a20b4009953689c700bcbc183f30bd24e84b4089890d524a44ae842d1853604740458155027a054c13d802f2d0217a432295db0e3a1c4491482d1007a016c05384e300f248dc8e6928322362612271d68107e6) (ReplayFast.packedGroup 6 0x17a4be597590c7a49648ba40f1806a00dc67e40e5805e031c52180e5005e031c078969507e617a4bc186130c1a1c64171976903020052309c02f018e5e0c07280f12d2a5a041f985e90ace1594309871906c617f4171976927420aec0c286370d0a00740118191063d184e017856701e203949ab856b8e6e02d20c0c28908d1039606380f12d2a14ac07880e5005e031c2f481810c12183405487190ad617de2f492130b5716dc142c08701690606063802f148600bc06380f101ca0604b4a85670a7a0bfa072c02f018e5a042f4808b257e246c24984952f064a0ca1c80e4830300bc06380f12d2a17a40c086090c1a02a4395871908ce0a1495f856b892e19d4215842724e60e648e6800f26d6018c8e7823b2f1a465a142c011004629340c4978d26a9060601780c701e25a541f985e90ace060438c83630bfa185c9d0856b28724afc2158ca1005e0d8c1e580b48417542c161418181e200bc063969526ae13e495f85650b56082c2ef84e3030205e443b82848bbf220c36a82eb049e1bdc15545ab805e290c05a456ba906456227cc0110046215c48a417d89f22aa2078c02f018e0fcc2f480f10e32180c300872502fa0b8cbb480152f960a240e7417d818e03c4392860107a217a40be9355130202d227ccabb0ef22a420bec0f1018e1c94295817c86930e9c94891cf08620d241b944679106461400a417d818e03c41f985e90c0200bc1e897830e4a180c1d3817d22ca11a400a82e72bd642b4137c4b904da2aa20bec0f10c0600bc063823b26d60fcc2f486012a2e1c94b408637079242b40be41978a26143481981db1cb905f65dc90bb063d04fe850826d0a26184a078c3c9005e031c1f985e9027e02a432285ff08ce08ec078891b02fa188c185976909f25f6c33d887708b905f62f4813f005e031c23380f105ae246c11d823d0bfe02a41e883a72d020fcc23486f92522473c34280a902b202d40a391bf04de4b6a078c13f0c8a119c063802f047617fc05483c907e603c435e8623144a0bbc27c817d2f1a073cbed8197021631da27cc3f3239e546a078c13f0c8a14ac078436da9b65352078c02f018e04fc3228467110617a41f980a9047611a427185ff25220f241e883a712de02d4078826d06da13a2078c12901e113c65ca821f162913a65538a59151e2aac3318aac861f0c3caaa44e3927e224c44f821f2d5e1dcc5d44467827e17fc1e4802f002a119c14487b7039d11a6bc68877039e43340cc864088cf031c01782f3027e17fc9b583c907a20fcc4b680b4851f00bc17982eb002a21dc147810b2f1a0aac33d93d486db3db462b836d108a1f340ae9221006a390a1b6c40507ae3df20aec7cd011e37b209fc3c9074e0eac01780c707e617a49d08607027e08ac11d817b0306057416b82e1299e4b2c016831f18ee051c079415d805e031c303813f030605ec11d822b0a7a0fcc2f493a107920f441d383ab02ba0db41bbc74d0ea650e4965802d017210b4494436d8bd2031c01783a707a20f24303853d027e08ec0ae8a2511060bbc07c852b0a7a09ac196d0ad2f6505761f993a12f9618f40ae94790f5505761158883180a057407c976505de3db41868269287e250c7808d4f109a3ec217fc26b04db5d94784413f818e181c29e83f30bd20f241e89783027e0aecbc6826d05e60bac14880f902ba28940aa87b282bb1eac17f413f805e031c18c97830bd20f2409f8323064e0cac0ae8a25293d05761f993a12f9609a4196814b02ba2522196c399215a2ee209fc0c705e6042c175813f219605543d7413f818e0f441e4813e85ff3014135413f85e6055417980f90c0e14f409f42fd97ea2fcc3b58b96827f42b487d97b304d5031e06380ad027d0b1e31285a8827f031c1e88087257e00bc2f485f3027e306c48d82c7091a0db2163c13f005e159c1cc813f058e17f4322802f018e0f4404392bf2586042418880a52856054c2b2869305fa30cc36a8305049e5d5c10785a885fb1a4c09f82c70bfa191401785e9018e0f4404392bf25860424188814d014a50ac0a9856507e60b341208253049e0a8c1078b2d10ce1902166c3052eae24bc31485a8858f00bc2f480c707a2021c95f92c3014a0fcc02085f3027e306c2b2891b0c16134ca1c842f245a109c215814d285622144cc863d041e093c36c420b8c525974596413f818e0f4404392bf005e010496183f30bd21da430487bf09a6191413d815322665e34588936b031a25340b2942b014a083c1cc8a3d01d22d941ef80ff8eda512a074cf391e8a14542d440c7805e04fc01e80c70aca5a04074913f01fe19142ff85fd2cc6054c124815902be44d41058079030a008c14d92bf06222d6c79c8f450a2a5d52105c02f2d02159401e85ff0492016c8e6807d18ee05e452e40ff81d200bc06385652bfa00bc063813f0aca03a489f85e907e6533c0ac80a7028e03fc89a815f02a60b1c8e286ad04162d6cba98f44858f00bc063813f01d217a41f994cf02b2057c2b2913f014e051c07f913502a60cb416681bb04725e0c47182c6859b159c02d803d0bd201f41669237287a0c6446b42cd88865d42150c3f300b624ec01e9237005a0bfc95f40ff807a1594b4085e90116092491b83a7058e01e415040e9827e016c017803d018e1594b4080ff186609040bf95f504a601f4bbc80e90bfe)))) (q (q (ReplayFast.packedGroup 6 0x13c427482dd12e21be43428431029a016c03e83691f0616842d28bee819b006c017803d018e0014aa383f300b624ec0538bb1041e1f9c3f790ad0a5600544419277003f110caae893c800b00bcb40801b0aca00f40668249018e5a5493b804f0be6039436a8005003e0c8c073814100aa00ec3f98ceb191e33cc2888c9082830fcc02d893b0bd20564258955f242604c4010925481cf0fcc02d893b007a49dc2f4960d0962484c221815f028e008496a8eb709f5007e01780ad2d02159401e824907e6016c49d92770be6007c07381410d0619f402a8350828306ec1f9805b1276029c2f484b1242600840a087190bfa50e4229836f0f7a13b416141418bd20fcc02d893b0962484c010817f26ae0bcc1758151028249544b3831e81cf5a542f4960d0962484c0108023030a110c96a94390e32123c3ab82dd134e09b446a821f11bd007e01780ad2d02159401e824907e6016c49d92770bd2007c0bf81bb01ce02a42fe84f309620baca1c88c11442206422c911e81cf00bc93b803d07e6016c49d96810aca0924056801f02f205fcb4a85e90be6182c38c82a100420eec8ac88c105560ba47b6807500f204f402a9255232d007eb4a85e92c1a12c49098023030a110c00f85fd09e613e4a1c826d091e0b74ba8401f8c164564173826d2ea1001601780c7019a5a542b2801b01ca1b54002852b005e0fcc0538323003e17f4b4a815d02fe039c14d8805298d039e0179695215a05e40bf83f30646029c00f85fd015a527cb408565007a0924b4a82d901ce27dc4f989fb11de1d9c136415d864600bc01e83f300b6029cb4a92770bd20564856844302a6051c00f85fd02ba22fc0bd97b90059057601e960d076e0fcc02d893b014e50f418c82f10f7a083c5129388803f17a4105860a800b031c06696950a560ddc01780c7019a5a5400d90ad0aca039436a816d0be617f4002817f02f20bac512893f01ce265c4fb89fb0dbe007a073d2bf0dee0a82002c5fd005e031c0669695003642b42b280e50daa02b4b40803d0492016c27f92bf053611f449f84e704be0a8c85682eb05e60a5c07c8f6d081621143f4815d000a039c78444e7807a016cb408565049249dc27384430abe0a8c88d80db110913fe4cb821f1259139e0c282eb00460aac37b92be876f0fcc02d893b0d261f9c03e4377805e031c0669695003642b42f4860b0e320ddc0bc89ef05410dde06380cd2d2a0a56856816a81cb43ec06e40cd805e006c02d803d018e0eac1d385ff0c06469407280cd0aca5a042f488b721f603740af829502fe0554179429587e6016c49d803d02aa056c0a482f305de01f41db855f14421e3427380b9125103760e0823b064e037414a40cd8036039401780cd018d0c7ea1c829f2abd033601e805b234a0e9c1d583f3127622dc460861321f61d5ca1c84532b0213dc3f380cd0262557c13483270529039606380e5117a00bc2b2831f018e006c36c85ff01ca49dc19590ad06930564186431f8cea0392186c44317e22f6423a8a4a81cb00bc00d803d00b6469430185ff074e0eac2b283f3127649dc07286d9061a14ac3d583770e9a1d4c221802702ca50e49668268861b00bc2b280e500361b642ff86030f6642b41d5805b07e605ac22f911b00f20dca072c603005e031c11d82f302aa00bc063860304760bcc175824f0bfe03943d786f32a2505ae5cb821f16310396017801b018e08ec0e085ff215a43ec14a80771771006e01780c72d0217a4072801b02d6182430680a90e561c6418686dd08a61234ac09213039e25aa186c5e9005e183438c872b0c1202a4b4082550d0a12342fb416b805e031c00d830d0cc605aa186c30d02d70fcc0179681018e006c1e8978301ca05ac18f834912fa02d21a4c5e92742181c3958c92863f0fcc2299581039e0d22186c02f018e08ec18691b102aa05aa186c01b005e031c11d936b04aa5e0c1e480e52d020fcc303872b0e321a14229831e8037039401780c700361ab4bc186ca803700bc2b3816b01ca0fcc2f485ff0c065e0c9d0801b299e19d418684fe8ceb0c9c063401b87e617a42ff93a1005e5e0c30183a70ace05ac072801b061a0dbc27fd2cb063d0dbe189875909fd0c361f985e9274200bc2b384e708a619d431e9439061a123a00dc0c70c0600bc11d82f305d617fc1d383ab0aca159c0b580e52d020fcc2f488b7021605440a090fb07320a54221836f09fe4734510801b08610dbe1f984e718ee18dc1b7845e82d7039401780c72d0217a40b5869b0c121834054872b0e3213cc36ec91b0d0913ce1f98453091a13dc90984f5003213ca365c6dd01691ab6521802e8d37031c0178a4302d603942f497830d961ab448d802f0ace12c4460869a8dbb55042b046ad805e0fcc2f493a10d591b2e01782550d5b158405a44b1891a12c2331c2892a2d05ae1e880e5074e05ac33180b48d370fcc965867509ee13cc27a467588b22022339c88316220052331d2590c525bfa0b5c02f018e198cbc180e5236e0f241d3968107e6181c39587190d0a114cac084f702d604c4134823b26d60c7a066c23b02f6060c0664663805e031cbc180e5236e0e9c1f986130eb21d5ca1c84532b0213dc0988269064e031c01780e52f06184c3ac91b70eae50e4229958107e60e9c27b813104d208ec9c286032c1d184e2ff83a707e6) (ReplayFast.packedGroup 6 0x1d9c5dd415d8bd200140178553016a05042ff85b70aca013c29e856703224a0c0ca839302ba00ec29581e5a15a2ef415f8b7a836b42048458d9720c62134847415d8bd200140178553016a05042ff85b70aca013c29e856703224a0c0ca812707260bbc0a6815502ba1bc4a1c842b146d065e85685a8832b0fec51286f7055609741069674832330d46648ce119c6006c672415d81f2055413580cd127d05060278005005e049c2f480b507f60cd48d08a250ebe2cb433d815d0281061e83e8d91210a4234426905e82bb159c1c980b50a7a054c0af81592a7e48f417f8a95061a142c8414141800a17a4a7b833523421d7c33d8a25009e00bc2b38127072614f40a08b7d007505460aa8a3682830bbc91e814d02aa116c442413b85d60c1401d4127800a00bc2b385650a7a013c09392c300821b5412783cb0212441c0488f3920a63cf4824884d1af5049e09385ff005e159462286bb000a159c2a9853d009e02d42db92830bbe0c44048803a824f17a409383d10c15049e0178565188a220c00285670a7a013c2f494f723422894093413791063114093c09105d600ea072c0d108c502464418c45060900ee79c8e2d20a63cf4824801b806e540a002c02f0be6001400d8c1b07e61614be286e70c8617a48ad93a10ab65a0401d84170ea2061c2ea92bb0d3a4fb4a6686848077190c1f985e90b0a456cbe293a10ab64a54b409355111a31443c39583107a070c0c384572fb5006e0028643283200ba002c04f0be6001400d80e50e5e024402a803b196a079479c40e5800a049c2b78089003600bc24c816d009e17cc072822b049a095c12c866f00aa00ecbc08cb5041e1b64677895d12b2250436381e50d121b243304127805e006c01e8005180617cc048825b04ae096402a8549246e33b46478c592f0204ec107890281230fcc00d805b127600bc00283cd2d0217a404880e50e521c5c8fc92010d0a008c02d803d079a054c0af84c7084a45541b98079030903960028091079a039407ac15329b103962f48005079a00bc24483f301ca006a073c8f5119a371a048c01b01ea00bc0738023012200f409385fd031a0624141951c824f0fcc00d805b1276001407a8729005e5a0438b86850122039c1e685e9024e1822098c25110f1049e002802f003600f43919483024e300c888872907760084044805b07e617a409884c10976056c53f843102fe0f4c03e836910f104c6043812ba2b2258a093cf4522b212ec0ad89d1142211d446340f5800a32a400283cd0bd203d430640fb810e022471481ff1ba503d60738091005e1594369801b000a0f349ab808707e6009c03c94450c460a62013c08712c6269c314802681cf00bc00d83f300b624ec00283cd0bd25a048fc9213079a1224072c05b1276121ca1c860c818f3c2407d8dec81230fcc00d805b127600bc93b8005079a5a042f4961b0e5e51c42b292012cc20fcc02d811905e613340bf911306f21894013c027043e086c48c4027924208644a2401fa99e0b0a00dc01b005e00142f4801f079a5a041f986090c1a02a48fc80890509007e1308026803700bc2b28005079a5a0400d826104ae4804048401b803600bc2b280052d02009c063801f2401031e00283cd012316acb30402787e617a41329541041e4eba00fc091185d006e0178567000a17a4a2e94710ad600bc002945d0e5e159c60193cb00360c3c05a401b82321cbc1e6923f05550016017801b007a031c00295470fde0fcc02d893b24ee5a0400f84430ce6037403d802707e61d6409b80e50d0a114cb0f40e58bd21c6414f848e804f00f4aa38bb107e6016c49d87e704d204c422c925506e601e4948401f804e007c017801b007a0fcc02d893b000a031c93b8bb10382551c19187ef215a14ac58980e18fce08e422188ce804f031c00287ef0a56009a03dc23d0e561ac2013c02f2d02031c00d83f300b624ec002801f004e1fbc856807a804f00f4aa3808b0216009c11e8177250615cc14e812b01e5009e085803d2a8e063417982e9004e1cac14e86fd024e557a03dc0e1003e00bc00d803d07e6016c06380ad000a1fbc93b80e504da039c0bb80f5005a31dc1b9807b2ad503d655a82e711dd039e017801b007a0014063818d0046007caa383f300b624ecb408079288a4734073872b0e321a140c886011771039e1f9801b003e01e4a228005058e181a072c01b005e00145d880a7003e038407280790b5103961f9820f062a01e425c86252889038600f80c7000a1fbc58840cd832e1ccc0ed90290a0e409a00fc02f003600f41f9805b1276029c06380ad000a551c5d887ef24ee05b42f986112a2e005494888830a5642b4221801f0646455416b82e1076e1f9c107952301ea051c3de8369036a09b407280cd0d8a5d9c0708219162a065458b40e19592038459740e58d8e033658d82191691007e017801b24ee0014063803d08861fbc295818900460054441823d07e6016c49d95472d0217a400f860d257e1c64342842b11320dca00fc02f000a031c9489517003600f4aa38bb107e6016c49d83a7003e042c1b6401f800a031c3f790ad0a56007c300816a803f03341d3802f003649dc00280c7007a110c3f790ad0a560054441823d25220fcc02d893b2a8e5a042f485f301ca289418a82ef029a007a072d0ad0a56220c05684e304da)) (q (ReplayFast.packedGroup 6 0x77c31d817f026a022404e845f085a104427b82ab02aa0bacbf64203835a17a40178553011200742b285e507a20fdc9d0800523421d5ca1c84b1066a013c09a822b000a17a419a93a1005e013c101823b00b1080e044820300b908ae18c872d05560a120d6c5e9034e1da405a41a7834e17fc017801d07ee17a405a8087077e135425841a7a6ae06561e880b4820709741858307122503a6129846117f9007600e8645000a00bc30393bd020603a40ca8565014e44fc0bd419581d200bc00e86450c0e4ef41d585e929ee4e840028335049a1d34a1c8103029e0f4429e97c91952013c053801b02f630cc3d9838f030700f4051815b04a24e5a0bdd43d032903a6017801d0c8a181c9de83ab0bd253dc9d08005066a09343a694390206053cbe480e906520e3c01e8159272d006e83e8e4b210a423400d905e829f00f40e0817911da557a074c02f020600f400e86450bd253dc9d08607000a4ef4126874d066a0f441d5853d2f9232a402780a711f205ec11d920b005a104400480f92c9100260748e491c8a391c6e280091be9040e002801d277a0f440278059003a0cac002801d0c8a181c2f4802f29ee0cd4081817f11f1040e00e8645020600bc02780050c0e14f465485e92f92061c1c993bd049a1d34a7b833527420f441d58553029e028cb1a8183034e051431981ad0455040e00e80050c8a181c2f493bd049a1d34a7b833507a20eac0a7802f0476181c0c185e929ee4e84a1c8005040618ec08181a7028a1044115c2ab05de49b405a4203816a027410192da829f001432286070bd253dc19a88f881d345e47a3401d81d202b400e402791060e3c5888b0b23e5007600e83cd000a00bc02785e90c1a154c2b28249003a009c01783cd0bd218342b2855301ea0ebc26a9200804f17a40278005003a0f3430680270a0208ac0a79756845700bc2b285670aa60f34002804f0232305426584270912480462a8c351992240467040278bd2013c002801d079a00bc306856700ae15942a99357045609ac0aa838f052e1af45129201050a0bbc232817f004d0a5e2f4804f000a0f34017860d0ace015c2b2855326ae269c482862b077e121c25785c324020a3e62a8c351992248c670426b922a24fc35e920108c908ae2f483cd21f6183200ec0e9015a00720f2c22b0099049e267812681cb2e8454882c116ed007607480a7003903460a88dde803b00742f4860d07922ad4303802f01d200f4002804f03ca1af4512862901ca057c0ac830b04d601e4a63955f02ee0344bec426b807a473cab0415183b63c92072cab5007a09ac0398285110605dc01680e500b201d403c815105dd0a16175805884d7016400a88831ec217cc1778155019a25c4115d55d0f1d0796027802f000a03a400e8f612a2a2ec455a803d0456057c13580790502220c0f242818bd206348b583b484d717a494891cf10d64dd4320422b803a08ac1354059829e0162135c52b215a24fa115c673005d04ee9128e5080b338b40ed9002803b03a4053802f000a159c00e8a250d7a03a402c81530616056409d8197871e04da0cad129032904ee0bf82f1238904de01e939700fa0a048f34059805e00142b3838f005e013c00285670a7a007451280e90aca04dc09d817f00b24d5c314852b032d01660178553007a001402785ff00b201f40ad90ad2f663d8202cc059295206562f483a30bfe21e20aec005071d053e0ec81f11c35015e8408e5120c6248c768403ba34218e41fd820e803b00140178567071e00bc00290fb0ace14f4027801d02fe00ec0af90ad032a3d8201dc057007609ac164815d02aa25d202bc2f302aa05747b0401d809e001429e802f0ace064407490fb0aca154c01e801d0456054c0a3815f02b20a040a7861500fa4e5cae880572b560c8c52b826b0e8637e4286819484d749c4728422b800a43ec027822b1ec1039621680e4803b00f40c2801d00fa05640a682f3028109362f483a30bfe4682074c0e904d60f342f4824d0c1909aeb80802e849b00bc00280e9009e02d42b28553079a09262db9201186a076c65940e9800a0e5c074412781de44d207bce490a1a3912074c127005e17a40748769016a051c07b823d86161af41fd86070c52028402e8289239d0796856819481ef049c01785e901d21da40a380b501ee181c0f29103002a473c140870f065d07960a380b507f600bc002804f0bd2198c23491cf03ca431a105cb7d10c9049e0938a250d7a00bc2f480e90ed202d41fd80f7000a181c3118629041608f4124978d050601740a4977d028628da124d1cf15fe4a1c936881b14ad08f61fd936b286e0b32105c2eb04760bbc09e926d00ba5e348e741278bd203a43b480b507f603dc093820d041508ae295815c841b0a0c234420b8c0e00bc1fd8005009e473c7b0815d286e07968918aff1eb5049e09380f7028314ac1654127805e17a40748769016a0fec07b8005009e0bcc00a80f902aa11a4147815d0866420484593f5211d03de01780e90ce5027e01785e90ed202d41fd86052f9618f41d38a1d013e133c07b97ee81d300bc0a092c302a600bc0a0942b07a24d5c020804f000a14f42b381b5024e0e4c0ae8629144a07941e580e882bb28f40ca96af289505060a085ff009e001429e802f0ace06d40938393016a16dc0ae8c4302be03340cacbbf177a) (q (ReplayFast.packedGroup 6 0x7407f82e7030602d47b0852b0be6013c0028057003a00bc300801b224217a403c80ed0c4e42b40ca40ed837600f4890807300ea05848ba89370c82293443588a301da0efa07fc52b005e060c05a803d001206340b380230be6013c0028057003a1c643958601003644847b081870c4e01e451e80ff032b2eec5c3876f1479061e2f9804f000a015c2f484d5077e1a14213842b00ea22120c1c01b001217cc027800500ae007401785e924c202d401e81bb02ba060c35487350cf21b9c2cb86368307006c02780050be6015c00e87190fc614ac05a91211ec242b425c893700ea05820aed2610bd2063429b8878803700242f9804f000a015c00e802f0bd200540ae91ef0a6e060c00d407ba04a01ec80d41838e2e1cbc4cd81e68037013c002802f0be6015c00e801b02ba47bc01192730012005435485e90a5642b42228427253618ac0bd415d809e00bc00285f300ae007437d8009002a220c09a80412e964a448e780872b6a05720bdd55d0f1e2bba0aed2c301f202b408b83932ebe051683e908d067a421209ac04f000a034200dc0090bd2037400d83d5005d03761e88608803700240278005003603740538393272a092206ec009000a00bc05a809d807a17a493086092522473c1d58bb110d621e200dc5f3009e001402b948d0039002601785f3009e001402b801d0bfa154c2b2800902f60342004c005009e04d40568059009e00142f98057003a17f43018177005e04d4056801b0ace14f43978719032200ec04e94db0011027629e856703221044004c09d001100ee2fe85e926aa00ec1d991a08077053ca1c401b805e00142b3838f003500260048ddf128600dca938f568037006c2f4802f000a17cc0278057003a17f401d81350aca0374849889120a903761e980a2803717a401780050be6013c02b801d0bfa00ec09a85670a7a1cbc05680dd04ba028c00d40dd809e00142f98057003a17f409a80ad005e17a41b1803b01ba1c6439785670a7a4d548d083b300360644051963503064e5c0a2814d013a10441374135800a17cc0278057003a17f43018177026a5e340ef935522c218e209ac5e9005e00142f9804f00ae00742fe803b0c0605dc09a815c82ef17a41fd85b710e646820aec567072617f429e815d144a1b9c9aa831722920974add80a3211a40847659055159a3e8a0aec393016a4b0ca158117147a06d429d8771171104d62f4802f000a17cc0278057003a0d8c2fe803b0ace0e4c29e872f0796061c051825d26aa5fac8d0403ba2ca44ac128824f26aa00ea04ecf6100f618fc83d407b8a261434841405780aa337a00ec0050bd200741fb805700f619143a894cf23424bcc44b82c280f717a403d860d013a029c03d809d00ae00741fb85e9015a083426a8019005e15942b38553007a00142f480b901a70e3ca2640b987ee06ec0ef916b066219043ac823a80f70f24002838f01a60274017801d00ae181c1d38b13079a0f2409a83f70bd2051c0af91b9151223043118757228e02e4aba807b0d0904d601e91cf2899034e1e483ab005e027402b801d000a093435e87590eae50e40a7809f82b2065a04ec5e9013a183404e801d013e069a04ec02f00ae00741d3809d032a04d411e815f24b102760d3802f003a001412687570d7a50e41fb80570bfe02743ac83cd074e0e5c589804f01a6094419380a30455034e09a83f700ba057cb0c92da813f02242b78005005e013c29e8567040502762f482ba80af00741fb8005005e17a402b86450ea21ebc3d591a12f9618dc28c94790fde18142cb83c90cd619e41c78b09148a05d48f9809e80af0274053809d02ba01e42f480570c1a00bc0ae804f000a015c069809d02ee007211dc0b90d0905de33983cd074e4a3c2f4876907ee135402c971f00f608ec44a879701960eac01e807302aa46c40bb802c84770fdc26a971f0376070401e820f04d202e4198823b0d0901ee221807a84770e9c1d583f72aea059c311868a82bb015c2f4815d079218320d6d135071905760ae80570e9600bc002809d00ae17a43b480d3251e009c00e83f7007a135402783ab17624a448e7826b10d601f432087590fcd034e3038057800a00bc2b3838f00ae029c04e4057805e159c04e8005009e17a406985ff015a015c10681ad22ce05fc4d38805050906b606985ff005e159c04e8005009e17a402b81ad041b00bc2b285670aa600741fb8005009e17a41df85f1091a0a3c25841ad807a0064bd884f882f717a404383d10bc9034e017801d07ee17a49d0800523421d5ca1c8335013a05ec05cc1c10376557cb8f920b0fce115405c80d282f7013c002809d005e00741fb85e9274246843ab943909620cd49ab817b0756220c0d6825101463d6a0d6c03d24164e5c2af815b028610b427b409d800a0e5c0d6809d04760a5c00e81352f1a0fdc2f4952323aa0a6410682830c52017214cc5e90c1a548c0178769000a013c9b595950c5249640aa91b100b10a5e00e823b035a027401785e90ed200140278015239e220caca826ba2462bfc124ce4b03b6408211dc09d0c0d08ae8499055210a1c0c5e6409d805e4a3c00e81ad011215bc002804f0a7a02742ff82038ac230646648ce12b7e33a401a85132a4d027601785650aa600740d680890ade00141fb85e9274217948d0833509620f443ab94390406) (ReplayFast.packedGroup 6 0x159c15286f504c223a202fc09100be0244069801702be054c58980052b12258c4b08293017f01ac02c409181a6005c00280bf07a24b0ca1580ad1852182c08486070bda0aa42b3856504260e4c048820a82d72e244788b66817f034c00b80b5000a181c2b2816b0ec249ac12782410be60c1414280bf1e7105ae00b8103180a258a069c017000a034c1e892c3285630a430581530212181c37a856504260244432830502de0a52048d16701223d14bab81e481a7034c05a9277162605da0a7cadf005a450c37c414ba1f604d45888883007a016c0c5910b0da646341bc866d121505063b0875b049e19a436a413fa98a49ca09ac3a30761034e00b800529ee181c2a98565016a016c06990bd230a05bc1bc81d10281034e856852b02d5005e30385670296005c06994710232199cb1140d39486181c2b3853d0be602d40c880bf1972076c61c40178296290c30385650ace001400b83cd28e20464b118c29077a4ac4a62838f01a60c8c05a814f0269034e3038567071e0014a2182f3180a05fcb1a909321664294b528eee802f052c52180b5002e04ec0f18f6c802f05c41918a43029602d4069955f000a084c01e860702f2005c0bf8565188a159c19180052b12181c0a982f1055619ec91e815f027d034e0b883271486052c05a83232416181c01e856701a504fe00285f32ea6006c09f849f017e25a47698207213905c6521814b016a001430385650be605c412786d50302301431a8155065906060c0813a82e3290c0a580b5000a17cc3b08171180a3d840c0c0bf1ed905c630385650da5052e52186070ace53dc0a597a71276016c1cc414b8c0e1594aa18171079a51c408c9623077a4ac42f684cb08520604193832302961cb496582ab0abe0bc20c0c2f30abe016c05a41718c0e15942b38181000a05c4303856525620ef42a994f7215a14ac05a805b02d642f4a79845e82e3181c2b2856702e206066228177a15a14ac1a441718c160eac303855329ee0014856852b016a016c0b590bd2b26117a00dc01b1eb105762ad801c828b0ebcb6c4137821206ca049d6fb012504962428a92820743ec33940ff8ab64972076c6c1031d0026b92800881d320140b840e18aa621ba06ec3e32f1503461e691f8819b020440540b9815217e2051c6950cc1027e0049298813b0df42a6407b8102074a02bc50f0735013e1bf84a080775da400f402f84ca00ea002c009005e013c002942701a100ee130820f0249007695d90d90386005200dcefd1bbd00262f9804f000a015c00e80090bd2191400d80dd0075006e00280090c8a00bc2f482f900f6006c04e80ad2586159c1c9887728560534b5e409da21a006e0178005001219142f9804f00ae00741b185670e4a027404f838f0035027e017807b009e00142f98057003a002432287230bd20be496180f90df6051204ec0050bd2002432285f3009e015c00e878123420ebc01787110d7650e417c85670e3a1c943918c33063203a436c407b809e00142f98057003a002401dc72500b1002601780090076017e0a992c28077013c002802f0076159c00485f300ae007402f8bb100b24a3c2b3866305c608e400a405f8ace01148aa8015031a0a2406688772f1a017a01dc5f3009e001402b801d01da00ea00dc0a304a2006a01dc03b014e00bc2f9804f000a015c00e803b01120274070800907f60fbc2f483930492027c30080b90b6e173406688772f1a03fc246807a813b00ec05380050be6013c02b801d00760274017800907f602241f785e90726092404f86010b6e310c0c080b9802a0b8c13d409f85764e5204ec5fd0c0605da01dc0090be6013c0028057003a00bc01d83f7016a00f405c809d0376027c09b82e305021af40814137ad56451c51f91330501040e01e872b0e320b8c19182750475027605c803d013a18040c340b9807a0fdc2f485530aca17f48d080e127421d5c011914905c602e40c240e18bd2154c2b285fd0c06179201dc04f000a0164027802f000a17cc02b801d001202d401d83ef064631e40af81bb051242b4070409f851217a40ae926105c6533c197403b807600bc02780050be6015c00e932f001100ee027802f000a17cc02b801d001202d429e85fd0206064404f828900761c64197409f8be6013c0028057003a17f400481030a7a0644017809f016904d60ac81368037059495440098be6013c0028057003a00bc004801b07ee04d404383d1258615bc3c887e3002a065c947819500f203320cbc135014a04d4056802f026a0104004801b010e15bc2f9804f000a015c00e83d107ee1e4496187e30bd2063429b8165002a448406e83932f1a21d4107942b0c82112c51b4195808a0f241fb85f50f7d061e1fb85e9002a062435484d50046059c3c885e0830719ac33c873481ff1cac02c40cd84aa09940e7407b8d0a55d42c691232e1a4dacaca401b800a00bc00d807b251e01e413c407b805e03349618117005e033496180f90be6013c0028057003a006c37d80ff00f602b4066407ba856010489083cb2f1a4d5403d40ffa102423c19e908a80f70e4c0ca975703b201ea066c02f019a006c002928f00f25952066c04f000a03342f98057003a03b63978058819b03b405385f3009e001402b801d0276006c890978d26aa14ac1c980cd032903b6027800500b217cc027800500ae))))) (q (q (q (ReplayFast.packedGroup 6 0x17e07780518eca00142f98055002e014402f8071015a04dc79e810502e207ac74f417198de07ac6ae4105a0e63fec7748dab007252ba038c05f0eca17cc02a801700e2041474f4071800a1d942f98055002e014402f8071015a4d2c42190d1246635740eb8d6e80e341cc7fd90ab2e723ba202fc0510eca17cc02a801700be05c409b807102f305e40ec81eb1d2501c609b80ad022e1d041eb850d040e05fc203884b108621fc868861b25ea4adc2f3811f030207ac0388d46830302b46b2417fa7ee48ca09bc11707a21cbca3895430c0e17b42658137034505c602f87410a1a01443b285f300aa005c002817102ba1d041eb850d080e212c430817928be0764756417985be3a520aec3d102ba30a45fa815f04362e8a0b8c74107ae14343b2820702ba05c4203884b10862184868923321ca00040bc81eb2a4a02b46be417982f2517c0568d5a82f302b46a941718e8205c40f5904b2752210c05690d1246635e20b8c50d1fae3f2c9d4885d28bd05761e8811518522fd45a9815f22962e8cb96821f164d017e02887650be6015400b800500be057475081d71d69057600280ad07ae14340ae8171080e211442388210f8a1a349cf81eb1b0105c60eb901682bb0f5c2868d610092102c42190d128763f1a02fc0510eca17cc02a8017000a017c7718ec3000a0f5cab28ea080bf3c7405686911a8501463b285f300aa005c028805f024f2054707405f8eca17cc02a801700a2017a082c1d71d5d017e0f6815c80a3017c3b285f300aa005c002817102f2049c28683d703da1264103806b2f86243c0f584071096210c43f90d11076075c951920d2466439495b852f1a0601442be886d0fd604140bf8e311c5a0e1406e417f8232084c5354179800a1d942f98055002e017c0b88dd703b63a4c1eb850d080e210c868884b10fe0f3410390e5241a00042ec94710c124b5c0f0417182e20f5c28681ed1c8200e40bc81eb1c6505e61e6872f023254a4a7a84330a7a58920bbd4710866588a0b8c79b1c25017e3b285f300aa005c02f817103da20520b8ce0f02bb076c7e1412783da204a02fc12700be00e40f681d72a4a387a093c7650be6015400b805f024e0ccc0ae8dbd1d3a1e8c2f38e9282bb1d942f98055002e017c09383d70a1a081c203884b10fe48342f38e0307ae5344bb74127800a049c0ae81ed1ba1057601c800503da537c73141279c265d8c7fb405f8eca17cc02a801700be18bc71d405f80be00143b285f300aa005c0939433080e212c43f815d000a1c3490685e703da38620aec6651c0d049e72081ed1fb903be0028f6a81cf14ac5fa40e595e25c0c59340278792001460289a3016a1d84377875b04ba093c302867b0de249a40e5929b07fa0dfcb7e90b91839005e0138a43002e0f7c7a24017804e290c00b92c307a2001408b915d02a650ac8ab814b0d761a7407292ae804f009c00b80e70e5e258a073c0b5000a084c856852b168e2ee410c853e803b1a7400e846681cb156c87d40e197ea2b4c26c8be481874c9425983fd253501ce5158abb08ea2a82013c01701ca1ca439780b5000a455c077802700f201d4039816f2b6e057c0a98147046e030c1e68609255e039c99b40c3800a455c50c954f0e5e117c63b80c2804f039407780170e521cbc1e680b5000a009c2ad97430baa0e1407041218296267c25f40e187a618242f5859a804f039400b87290e5e1c5c1e680b5007a00148ab80272b6e057c0a9814702b2440411b91552fbe03849008685098e039e21280c381865d5c0ec81f11bb1030e5f28ad317ea292c5548b7f09b2030c37282bd0fe1009e07280ef000a005c8ab814b02b6001400b915701ca03bc0a58149016a049c00291570296130425d9273004e1404394872f079a084c1e986092522176429a812116463bec19981a101ce102c421815d063a2cd410c8af082bb3cf44478f9c829712e40a587790ee2301a0a5c4b917461db45cf412781ca03bc00b872f000a455c29e856702e2049c28084c10292553c0138efb042606840a580e781ce3ce20a5d527006e04ee6ec81d91bb5049e00b80e502e2154c2fd856701de1cbc38b80b5007a00148ab8a1909725d5c0a5951d04aa23a4068891107fa058402d84c300fa0d9c44240ef802e057439486d281cb03940ac814702a6057c00b95b7016a05dc8ae949101de471403c825f251e5e5c9ea40efa2aa524485680ef024e2aa2077d155000a455c8a483190dd603bc09d913514ee12720bbc0e5002e455400280b522ae0c9c8ff916502f201e40bb4179800a03940af8213215a2d1c10c8b1881cb001400b915701ca005c0ae948d002d042e08580f282ef2f2c5e7815f0eda2ee20b8c72f0e2e444440e810d0916098442d416f97122f2c3b78bce82971f9415888a48277057c0a3815301e61d0c9e840e5a15a14ac25c405f8a26143483440279576099c5484017a832017cb80805f079a005c00280270ace49cc09f843d2366181495886ef046e301462481db1981009e013805f079a005c11b80f501230f341dc8489090e50e43024027804e039401380171e8a017c00280b500b60f34a7b86070c1615941de8091060a157c88d837306f20f4cb8540e5827601ac84f8e5a804f017c01383cd000a30a460240d3855e0392013c0d321f6009c05a40d3800a052c05a40918bda) (ReplayFast.packedGroup 6 0x37a20cbd6e927f106562e08186832701ac6ef419180d6077470d412986fe016c01f8128831f07d46f6418d83da34ba0c3c1f50e15060e2848bb883031ecc11987b082ef016c21484250e9200b20b3c3a32965055e0ee8f2681834f0419585272bb603020a0c0ad026900a62938727005104de02d838b221a16f4ba4938c826b07d40de407da75a07dc03e41339ef607747954129ad4e0e8c8d5837325be164a090c43327863d02085d4df020b0004b6f40e58aea03b2070c42501bb1174129825f025e0176977805c81a7210c86890e5000255fa061c213168d030639391b3008a0f1c19587ff2786149c244848724021ecc915816728f224e40c5407b8fbe01ea038c76500a2034c03880c1000a455c03580c30e8205540af8abf174624cc3978729097649ccb29824516e60b1479b40c380d60144069807101c2030400280c3097649ccb29817681871d9429580718a1a01ac002876501a6455c5fa874113de014406085590be6015403880dd19124fe40528ce70185037603592b90be6015400280b501ba3d7c04ec09d2ca60fd4b4e407180d614345fa87410ab21bec002807119124fe4359908880e300142868bf50e8201ac39f86fb0eca03948ae81051c9e415c0389088820b5044b2940e58eca042ca4890d9172e09441278291163208741088b4681c3055427e40c1818200143b280d322ae03843a0815b149e050429540e181c2030403580050eca034c8ab805102be039405381050e5212ec36993e52e3617ec82b83fd063a0482082c7650a560302072c0c102be00143b280d322ae0144295872909761b4c93981cd01260392070c0c10eca034c397852a8183001428681050e821d1439f86b500d61d94069915700a20cfc09980c10e5204d405386d317e2052c094814701c22b4c88d81230e763c1a09ac765291a04d45f8814b0aa2440c5f58b190b4a3e02060c0050a1a034c3b2915700d6041439f874102661d1435a8183026a01a40538c8b291a2fc40a5814702b24404a738ad3149616545a380c104fe1f845f641358eca52345f8814b028e0564880910315a6292c2ca8b19018209fc5f685a3032615fc67c824a82671d9439586d302170ab45f8814b05ca0b8c16d814702b22aa45b58b7f15a6292c138868f0445034e02880d30ab2181a069c0050a1a034c3a0810500a20f243b28005021604dc295410b87921d94614813281a70014028850d0302042c1e48765026a021c021942b1266045c05693b902be0734099876124d61bbc3ad80bb04ba1814334965b048a49a41a580d32c6a417209ac00500a214340c0810b00d60f243b28933026a04cc3b0926b0dde562412786051346055c2b380bb02aa034c01383f520ad06060c08051088214341e48765000a042c08c813502661d8493586ef2b12093c302911d05d906062868765000a14ac08541779c9e07b47f3410b8eca2fcc082810b0ece2c4c5f8415d8ac618120abc567047d04d602883c90eca0014a6290fb2e6e463436993b927ca04d41a9825304a219b4007839708ba14d41bc41058eca2fd4ac491570209050639484bb0da62f7c23a8c06826f5314b9b81552c4504ce0af8c0482171d9408541298d8e1aba085c2fd020b0504bd940e7806e55c206ed54119cd02ee377875b0de20efa041c84b108621fc41d80dc80bf0fd4030874107ae1434421813709be20ec0fe8577237e13841bc405180be3d94041805f00a2001405d80e71e7a02940ec8e2081cf0294b1d8e3b0f0600d4a7a853d08f102ee02f80bb03e23cf205dc08300be001408c919d0176076c81f40bb87b200dc397817726f1020e02f8f6500a2017c04180a51bc9020e02f808303b640ca041c05100be5d8c052919e80bf020c073805f020a1d040288765000a566c05d810b021a597c0898667088e1aacae0408382660ccc02f810500a204a4041410b9e720c740858f26810702946fb8e1d0106120c0c3410b84020574a458ba32202042a094c105081d039e073810500be01440528e531c6e11fc1998e1d010a061a073c05f020a01440c080e71189042e100958d16a5039e3a08765000a055c09481db204e141c073926b0eb61bc40854157831a0ccc03f8157030e409ca7283e30a0e3e5c65b901b01fa029c6b587f503da328c8bc84372d3506363a08765000a01841fa818d250e522c0ed90270a0e039a0c6c33300fe055c793818787c608b20c0c10502ff076c80641579f52120c7d341339e9204160288765000a04143b0958922ae522c0538133237e4dcc1c88bcb179a1dd45c4410580be14343a0805117ea055c053810482e3075c70441578a1a01841fa943703fa102c09bc3f500c214341f187411096210c26f887f107615dc9068379073e2422082c391179d017e0778051000a017c37480a5020338cc0ec8e2680e3040419e405f80a202941eb850d000a3d4c02f8deb0e5e4ecc203405f800a01441eb8f53014a017c7318071014e3452038c3d72995017e0ed94d120710146028805f0eca33b400b81c680bf01443b2800500e2017c3a08105022e4b0c09b8f39063a084c472815c820b1d044728765000a041479c831d02ba522c0ab8ba282bb2d4cac48b34820b1d940028a43022a057405686350a0e2d4c6cc8feb229606bcb968b2680e3014403881ed06b501c63b280711152382a038c383002d)) (q (ReplayFast.packedGroup 6 0x6ce7618037270655fc771415783c6064c0f180b70006029c0ab806b03b607c40f68f370e4a50647de415780d600141c78e8307b6055c0359061006e4dec9c190888243076c80540b783c6000c09081bf19e2068c7c383f106fe016c8d581251276029c05b946728d23a340d98f84837f078c090800303ea064c90483f106fe016c1b98459024a24ec8d580a728ce080c0df820d183e37240c783c70fda42fca5986ab0a6249a41e9856c841b0fc48d580a728d20dfc0d984d08407016c1f8893b06fe02dc4dd9644837f0dfc2908bb2831f16240df87e72df904860f1818f030e37a47a880a71d1a3e1c1ed81211ee5063e0f18003031e3e1c24c96b708861484101418f831e000c29084990886078c0fa8ddd0a1e082e21c8bd88407143c5ec41f7825a56e20f1c0ad0951070e1c28c27038651120f0c7af0f664324a3c823083a34ae4002818383063daa0e1c45908a6160c2c483250516151a09bc1ed1fc102de290837f016e1a4c3f38125118102de9b4875100b614841bf96fd239a1a4c9b084590649028e09b936280fb121409692f129d2032cae7401787c202da001c0ad0006005c03e80a3035207846f640a380fa064c03e80170006396c051816b83c206a2051ce55000a39641f192b91cae3914959883310fe558c70e407d802e000c0e181e30be60f2401f92b902a20dfca59927700b601f40f093b903a2126428481ed17722d9c5e5815f097609cc0b580a317990546035815083cb01ac7af41e38386000c00b806b035205420e3c06b1f79070e7b28003002e070c0e3927703c207b47f841e18a660f2495c85270e464ad407a814d216e5bf20e3c0030386071c7ab80ef07c64acc419887f2ac63c9a0e3c01700064ae467787fd2149070e0018017257206a40028f6b014e060e7b381831ead06a61e4803f25720dfca598bc500b6158c222842502ee0ecc1b94183a1ce3a12014c2631219005e0d480170006001401481c31bba379419985f300aa37ac9d58c251bda210c9958527021a060c6ea8385111e0e746ef41c3802e00a40d484432d722eb41c281928353005c0018005005206a47218e411c76029c06cc5091b86102c10392cf1086002c86892b71be615ec06c41a9814e005c0148003000a58ec2f980550352070c1e685270e465d140e38e6b1cce372cb6f890f0002383c9bc809122a5071e39183cd0a4e53a42848403108643446f58db9257a37520e1c0170052000c002963b038639ac72e81b91b95070e001801700520014b1d81c2835306a473941c39bd6378c9d588430a124decb988001259e36fa0dcc10526f500a66f08017814e070c2078017233a103c00181c30052005e00185f300aa071c0dc801703a307b47fe4029800a17cc02a93ab03da210c0e880290232077e0f88f3483a3005c7ef402980d60f342f980550a4e1c8c95a974529d202440148f8d1d2e4fec7e541cf87b658820dcc5270371071e00183d70a12100c42294230e5e1c8c93841c3881e000c00281c3233a00dc0e383d903b64dec81941c7a156537c77441c38606103c00181c30be6015400b9074838700dc1eb850926f6100c42288210e0214f430387250b3d06d61d68e9a8353311c72d8dd3002e243c70a4157840e5bda099ce4521ce395a094c129075604ca0a0c3a3075e1ffa099cbc506fe00fc09481a9076614c48d540038006055a083d55f076d00a608c852727861c9c19580290d421ebc93582ed275a0a1c0b0831729464d1436c84890ffe0e8c61389251c69000e09c81071d1a050408381b502660f5c0018db5208a245c97c40038006071c0998141020e06d40e1852707ae07446af81cf0072074eae693c283a30f5c01a8739080a4de40d788430866434499c91d11f25073e3cf8d5e838f5a840dac107015a0682090c03703e204849bc41078006041c0da81c38082045ca0d41b586aa000c08381170e1206d40f781dd1f9106d609980030282041c1e783d7022e149c9e493c30e4e0cac21994e90f5e432c17693ad038605820cac06b1c35041e0a081330006065445596a1027206d40348119055a0f5c24c852727860cac01484330d8607d4284840115522e5c4238107107e1fac123847a836b07d46e94195ad4205040018195026622ac0c783d7278600a435081c7278610cc0fa81d12226111c0da81ce83a301ac1eb8df5024609da0e7c3d703ba101442190d11c464efc6ea800124fd072e86582ee838f10cc350931d0387047c13b414182823da20ddc1c52cf505060018141079e045c960959e80cf096c12c806709ad05060a096a0836b309c24383a30ffd06ae0568de08007065400181ab1ea1030e10380c28357000c7b9813303560f5c09c8003036a06ec1eb93a9108a210c41090d12612537c000943b1ae506eea658d26836b02b409981ab00060f5ca688de883573da4001c00302af06546d04003800604e40ab813307ae06d405681bb0356348c01a81bd95ea4de20d5c06b07ae1e4c01a979b009231bca20853d03ba4d6481c81ab043a4074284903b03fa16142ea84210c721e2c5cb41bb8f2600d40dd93bf1dbd06ee87b877a8007000c0ab407b866601ec9194003800604ca0dac135026606d40fa8003182d06d60ca9776834701ac7ae4195832a068c2278f4103b23cba0d9c2071675069e7a081f12ec1068e0ca81a1ab4e) (q (ReplayFast.packedGroup 6 0x3640d54103800a039a06cc0a701b100561c281c5007a06ec0ad80db029a03d42d6801481df0f5c0e740d981b2084c2078083007a016400180a901de07140a881bb070a1a8c06d815b029a056407a86bf0b6a16b43f380150187040c32d83cd0185040e393814127861eb46138755221d0056acb801481eb016ca228c1d18564842077c0d9081e020c02c8003003a196439180e70dd24ecc9a540e7879a1c8c29380a92a1250d43ff93cb24d6122424395230f5a1aeca1c40d9800a03640ed81f50c41013e00280ad009d0366002840f00d603649b481db03ea408a06cc059081e035c1ed80370006074c00e40d7800a401a066c05b07e624ec01e810681871cbcbd4409b826a56c2041c083013602b46ee409b923e020e05680a70106375c0eb80ad1bb1020e45680c300b2000c066809b01ae193c0f681db070a3a4c7e38fc9040e07c47dc95091f86143404193aa81af02b4bde409b819a22b402c8003003a19642938723079a53a40ed81ed1d263f1c7c582072706026c0918fc2819b02b400297bc8187030c05680cd01a706540358170819b22cc061c0e7115901f61f9805b239a51148c0802a80b302b4053805900fa38e40ed900e80fb078c02c806b000601f46e18e3507b6030c7208207019a034c32783851c86144c9a1884b010621fc71d83f1288a15dcaa58e1881a7000c0f1805900fa370c06180cd1c82081c00e80d90a1e38ec29084432d72084c5a040cd9c82081c1ed806b1c6a38fc32c8385019a38ec1f894450a1e15dc06b8406819b0f6c9d4847f019a210a061c05900fa028e002888b1c7d01f602c830280eb0014b5d405980b201d46f1407983ea421a03acbd300b3078c02c8075000a36e40858dea80eb01643a3406f80d606447264059aec6078a028c1ff040e389a027c8ab034d009e0f581f31fdd007632f80050cb9000e027805b00f200142f9801d25720f24b8d8bc50aa2078c02a8051087a000c1f8893b23562f6c87e90bd2d65000e0018765003a013c03c92b900a201f4b8d843d0a6617cc0f1805524ee001405380ad004e1cbc38b84bb22ae4d1c11b814a80a3007402781a900f1009e1e4876501ea009a00ec04f00b601e4002800300a2029c1f8893b00b20074056851b042601bc3868515168d01be242851b2a120f3403780750a2a54f45a3884504021f34410921b1b7d01d63748dd080df0fc4242851b2a120f342f980550eca01d41038953168e1e441df85eb100e114c23692b1021a054c39482a9166a2d440378b3080eb14549ef8b47108a07fcae28e26803b02b4001805900f2029c002940f07b2084c00e80751b8638e470c870d2a02020428985e712aa21145a3883702aa29ac221849b168501d60618db8803b0c0c0ed8059000601e4002804f0146503c1ec8765006e534428a94f50a7a181c00e8075070a56a203ac76500ea1b1c81a40a3a81e0f6405380a301a621246de95651b91034e1ee80c38186378a051c91f2ec65db202cc04f00b601e4001805107e224ec05380050eca016405183cd2a12146c2428f390426239418e8953166a1e441df85eb100e114c0b4803d246e054c23640a380b201e40538005042623942218b85168501660778078809f029c02780d3015a01ac081404f80f2034c002800300b204cc95c8765027e025403580ad0a2a0794103804f1c961b1c051404f840e102c425887f0ace01ac1ed92b90eca076c03a97c90c0e176437d861b20421dbc027413381a602b403588ff01cf07b40ed81c681a7034c03c800500061d9402c92b901ce029c099813f042623944708b4e8267029c0da40e7800a029c76c40d380f2016495c800301a602b40738133020b4ae40ed901b21ce40aa073d2b90eca04fc04a800521461b1c109902f03fe2d3a069c0ad104d016603c800300a2034c02c80e6820737140ed8ea880b302b4035950900b1039e001807900a2034ca848f39015a076446140d383c6029c0358e8300f2001400181e300d602b40a88e471c9e38d4061c0d32a0102de3a0931280fb0dfc03e40a384262d3a03ecb0b00fa5bf2047c3db07ae372a03ec03f014501e6056807880eb040c5e5807517e101e60c381a080eb01e40af8b25043e2e7a027c5150d8e59648dd4003815a078c00180a7016e001403a806b00fa4ae41e4804f1ba6394473b83f106fe46ac5e2820721fa2cea027c06b009e3b4493b91c2809f4ae41e4806b0be6015404781db040e409402d83f123562f1449d930321fa013c4a9929a811f425c93b81ed1ffd01f66f6800500fa5424938407d814e01f47628ef301ce3b9203ec3db03b64064a688f7680eb02dc03a816b0006078c05b800500ea01ac1e492b90a42029c04780c30a1e391ca8484850e4638b403e80f503c1030e72780c31b89023e0a881e280eb000c0f180b7000a029c03a8ddd108237ac0479379020a36e2047c433262e5ae203ac003016e078c2f9805502ae023c1f8800500e9023e02d83f1127614840e14075814e01d404781db1d4d023e29093a7108a1f347a996df0002023c07c82d518021c9419582f328f21eca03ac0a7006e4e0c03a81b307b206f203ad383006e14841ed81bf040e4d2ca7a809b108a212c29e811f0f9a21fc99e860726ee13ec39287870f0203e439e915102c2187403a887c837f0f6c01b94f503e214f430387251e85) (ReplayFast.packedGroup 6 0x142f980db00ae416c0ec80c280af036c07a8101006a015c961410187fe00140808fd103ae4022080c3ff000a07ac0ec8fc681eb017c1ff80050201036e0538f2903b23cea066c7d525f101fe0668f7480bf05441ff800500fe017c08181db269631bc42281f128461cbc752405f83b6017c06bc3ff000a3cc202fd54100fe17cc02a83ff067e4d2c42281f128461cbc391927100be035c79e407f80fe036c07a410383b63ad407bc3db274e1ce442182192c2d03d61ff85f303b6030c01a83ff000a537c74740db87b2076c637803526f63ab203fc0f72696211c3e2884b0f720f64bcd803526f203d406d83ff067e029c03f8399187a15dc7b881b72aee47ea03fc84b10fe1a5c29e81ed108a0f6403083f529ca01fc2f9833307fe1674bd2852b215a10d407381fd04364b240bd8b970ba22e1a07ac0f501ef03341ff80051ee9033601a83ff000a033207ac3ff2dfe07f401a833f07b24d2cbcd9379108a212c42381ed10fe1ee43e280f50b3a06dc8fd90db0aee55da07ac69729ca01fc2f98333086a039e07385e3106e186c30c86e30a5a499a073c6b50d6e187206dc3ff006a001406d80cd1ee9036e9a5884510424c242cf40d98b3a0e6206bcb29233612141e683f901120efc2f58791000a5bfc229831525621d748ed8211262e069435080ed21b6193c2ea40d38ea2192431b40cdaa5a4dea064c3ff1c36394407b8df5010a179c9c740c3a06e001481c405781f2015a05ec8410f49029e1ec94ca8147114c184405daa820fd403091b3008a02249398795264a14e49b395b52ed6094c12f80c900b9026e03083f52dfe022424293670c5a0de42299541264a2f6c95893170e52174a047c3f5078e24ac8df812f029204f403a84c6810701ac6c9407d848a10fc19c407580c2022421e80bd08ba00b41a693f080e349cc20188450f9a488407c92852c2a4c62037d1ef0486442ca66405b87fe399c0388e7280a34bbc1fa80612a8202241088251034a014202cd78d23b501461bc911b033d013e29081f6807f18b487e85dc804f0f242b18026805748846ec402986fa594c2ac968d0bad009e9588810803b0ffc7a280711e79005676780051d99000e001802900024ae405681e300de078c000800300524ae40134003800200540568003003a013c03e802b013600fc08180d2807f00ac001801d0002005432c805100e900ae03e804f000202b40c981a90006000400a80ad009e01f401f801d032602a432c8059005500fe03e804f0002005405680030152020c02d80a706fe06a40948659007e473422688b1011e379428293a9108620ec26e8db9024637f40ee81231be1020e056807d0326013a03ec003003a005403e86590002013c035808301ce026c4834083800601f432c8001035205440274051865602a41e381190e4e05049e187ff00ee0ee424480a7087a149c1e394e909aa014203ec0052b7900fe1bf805b239a446c01f808300f900ae02d83f3127600aa03ac32b00e9013e02781aa80570fcc8d5858b0c460dfc02d91cd065600fc05481292d22148422983a72eb21c54460811100560a441db404f814e013a04dc3c70a661ffa027c04f0006000404d8659014649dc83f81051d8d028e001801d002a026c32c80010792028c3ff85330305028e001809b0cb2000402781a9026d026e00280ad013501f6a6d83b680eb0f1c08c87270a4e53a403a404f815a3784053804e80ef0f1c3f6404f8006013c32c835d03a20002028d22b2cae079c028802b12222b4203ac1cb0f5a30b4179404f800a2eda00ac0a7002900a600092b926d201d200ac001002a013c000837f00b6000c1e38533217e01dc03e94b300ea007421e9277256a15440a68721217a46ac60e8c2b07e200a2027c04f035201d6000837f007e000c05486590cb601d4b7e80db01461afc2d6818f178a0d641d183a7184e519c88740a386fe016c8d58c1d1856059a041c1c126d20dfc02d91cd22360fcc49d8693007e022c4c6845f178a0d641d381770aea117412f872c80fb0f1ca59843d06fe42fc02d80750b5a5bf460e80db261901de00083c7296610f421f853300b600fc00180a926d20fcc00e91ab1276149c30f858b0c464bdc342802100461c4c37c814f29361eb203ac5b90b8a46ac1d18bc480b30dfc02d91cd07e6116409294670199005600a805900d63cdc00092b900d646f200ac05900024ae417d801480b301dc0c180d70216035c0d5403d8fbe582a013c1f5034500560138f388003029c000808300b202b403a807d00d646a401e800301524da40dd8385002a084c06d815b029a056435180f50d7e16d42d680c280eb016405680010106000c00e8075014619640818e1903b238aa051c001015a028a03ac05900060074000808300ea196408181de80eb000403a407d815a00040bf8e368003029c06c8083007a016400180a9020e000403e811902164da40dd838501b6056c0ac80f50d7e16d42d685890187030c3f3410b815a064a03ec003002a01de05680be8003041c06c808300b202b40018069003a149c000811927860cac393810308661964037807d00a2047c03b88a10f3101de1ed827680a301dc0b0400180b2000c00e8527020e0364056804f108219643918db9079a02b40288405108a210c41090d1278a00041a293790a7a10cca9184c4820f)))) (q (q (ReplayFast.packedGroup 6 0x14600380ad1ab2075c6b5404f800e34e2021c1b10a8632f2020d6d501c900fe10a84f4805738446de81731a0100560038f6280173784003c3ff0006001c0fa800b0e16001a005c015000e1514005844f0c1e001a00ec1cd129d002e0f98007800e002c041806b002a0ffc002800b000e36546c1801d00564b0c60c87d31b1a03e42b3850f032e12040848d4c803b002c0038d570016001c00e402b8016001c68481db1ad100760eb8d68801701ac0038f5d000e028c005806b000e029405e400b800e01ac0a88dde800f001c6a0801d000e0154005802b07fe0014b80804f042632240208d29012635d40ff803e80835c04027804307960acc028820703ae0ffc0029701009e084c64480411ae101461ff80052e02013c1098c891a3a346c6928201008306c401f400b87fe001400e80070056014402092c3079604240058d7d03b235b2005cd4307b234649a596df108a002c69885e703b20d946a54051800e00ac02780430796029a027c0150d723552015d683003b029402a80071a82013c028801d009e01441ff800507921b8402296ff00b200aa028c18d19f9013e00a8d07004f076c6b34007804e001c74683db28b23cba01fd701191207341ff80430796001456c865d0e46021c08b852715ba294403e8ad715aa0b4c15a402787fe001400380bf004e010c1e5833b24b6081c11a402787fe02d4003c0a50342029401380bf00aa001c00ec3ff000a01141e486e124e6159c02e806107ea5504b6a801d01c20de200ed10b217a0622003c027017e015401f800707fe001403083f52a820224bb7952d003a4c9421e804f26ce30f41bc8699069a1174050825f00a1013e04483f52a824c949b3848b087e480496f806d0b1e01d48df8253232900760e696fb079201841fa95410112013c61e83792236566c00e91bf24da50dc34c84c6803b446c1e483ff000a4bbc22e866d0cf6121ca43806f069e0074280852700e219743698b2300b500762628c150e4602e4122801d15d60adc572406fa7d64c04016404faa820fd404483c907fe001403092df009e004c03691bf24da50dc04796e30b86132424386990cba1ca4972934080db001431690fd013d013e03083f52a820224a2393eb250a43f49364007800e0ffc002941701ad001e01f8027009e01b404285e703b6001ca8f812680db5bec9a58843108e1f14036800b009e076c96e8126809f20046ec403f804e02fc02a965306fa4fc421283ff000a55041fa80dc804f0294013402ba4e6159c1fa808907921e44030954100dd009e1fa8089017e0f243c883ff000a0184aa080552dfe009c022805d0ace49cc37080592daa4dc41bc84530485009e02a80bf004e0ffc00280d703b6075c70940278056009cbb7402b87fe0014aa08089013a026a013d68f004e075c0ed8dd6804f212c3fc88450f9a0ffcb7f83f501120f243c8800500c2550406180c50056034c01f80c906f2521caac8453004e4814a1492b1009e1cac2e940d386fa30f48a591a6819307f41e4800500c20fd4aa080892df600fc11083790636114c1778bdb0e4a1cac32e92ae805703e401540c59c2e07b47dc40c383e207ac70140bf818a005406180bf1ea2010496183cb022e00541ff80050192034c80b81d920a1034e00a968f108643449198e808193403c0ec904a818b029405fc0bf002a076c6ee40c3802a3c3c0eb80bf802a3c8a02bc58507e648ec9cd845c802b005402b407f87ee034a00ac1dd002a34c202bc057002b03dc05f807f002a07bc08b81dd0e121a1a00ac01507fe5a8205fc01507fe04e41678e8680ff005436640579a8200561ff8005002a350c02b807f017e517400a80c303ae34ba061c0151a6102fe02b807f022e4b0c00a80a79a6207640eb8d5280ff015c05280151a760f640dc8d1880bf15dc43d405780ae005467e4057845e005602b805f00fe029c1ff8005022e4b0c03580bf1fce06bc2f98739014a005205fc117258601ac01a83d92f364de429e84332f1e2142053c06b006a0ffc00283331c9e0f649bc8433017e044c9e195090192392203fc07f00ae01ac05280a7017b31bc74140a780ae028e03583ff000a3d7a03fc06b00ae017c72383ff000a029c727405787fe001402b83cd018a02f403f811b0d1a1cbc4119193108e03bc202407f87fe001406280a301de02f403f8057022e4b0c202884321a2030c75092f91f8d028e05e80570be601541ff8005010f0f3404383f1090a0efc2f58791022e146c95a8807236a028a062c0a5017b0ffc002807f00be37aa03fc057006a0ffc1ec979b26f214f4219807f017a5e3c05a40bd80ae02f4b80807f18de05e205ec07f18de017c062407f87b25e6c29e8057006a4de4219807f0232585203fc0a500be04ea02bc05f00ae01fc06c80bd079601041ff80051e3a06bc0eb87391d6902f601a83ff000a02f206ccc6f00fe015c06c83cb008239ec0eb8e7c81b331bc02b805f1b7101fe02b807f07fe00147a181d91e61030e0d781eb0e723aea03fcc6f0675015e1ff800500fe015c03083f5011200d42f983ff067e0ccc1ec934b2f364de4422884b0d2e1fdc43f80a701860f4406d816d0082043c79480850402179caa588370aee11f42118c3d06f20efc63b8aed02c6075411280d901cd036e78a81d71e51030e1ec803526f2017cb1f405787fe) (q (ReplayFast.packedGroup 6 0x113c04e404f83e60222000c001009d00e60008095001e00e40b6805303b601bc2f994e51a6202b601b8333040e0f9c040923303f61f5c3ee882110fe0d1406e921e80df025401c805303b60004037957b015901be04a803900a601bc00080e724661f5c0fa87cd10424ddc90f80f908661b447b940e783b602b60fa8d7280a7025401c820700de147c1f58025001e02b407286510ab62fe4870933d0bb2014c09040e5812a00944af40ad812a00e40128001004f076c013803103f6404a037c0950072009400080ad03b601bcabd807080df025401c804d03b607c404e950900dd01360ed804c815b076c0364001812a02b400040518cf6014205fc37b017d038e1dc814481930324b4a40e1819203fa062c0c506bd036606497aa81870314be240bd81924ef205cc0c926ad02d606492be8143124ca0a409b95360012047d0e9000901e636d800480ef03242bc4061a1e2001202fc6470009015621f91d280a319c40cd403f818a4a2201cc025002a034c6ee957b19f900ae030957b0135000601280b300010096007802b00a253043088025017a00fc1c480391ef202e47ad403f81661844a6080bd00ee00e68738d37006207ea012d4c10c2202cc012849900720154018803e80ab076c6b890e71ad100fe25a81db036e3cb2012d4c1004a0154947837b00be02cca60968724e64a3c2b383eb0a3e0f0430891b3090a1e548da92b10836181438b803f0b32079a02ad4c10c22147c1f583c10cae107c1bd80b300aa00c425a81b700ef3cb40f48f7e80ab023c2428d3721ce02d46d7402581660fac28f94c1004a159c94792732d0e194c1bd805f090a49ec8da9324804b02cca6080450c2e147ca6080450c2201dc8fb91fd0aaa009402a4077a9820dec02ac05500ee401a012c025007203b424287130e9e0284b21405580f201547b840b789a61cc2051d4c521f64f4a047cd8d1b4a368c1048d6c80bf3ca47ac8adb1ee1014604f802a809b07d404740438006013a015c00f0016530400a84990c2200ac02180bd1bbd010e3088ddf00735304061402b90e2379a014cbcd1376134c39893dd0aba0d4a007c05900a2003c01c80290056010c05981ed123e55ec3fd404383da081c3088ff303ea3fd432880b91fc60e045fc8529016e3fe2015c015008602cc015957b0b9d010e703957b0166340201cc00f00b2014428f8043016600e448f81db2eda55ec0f68d508073005402684392af6340401c81ef1a262fe49db834323064392026c02b1c0d010e007805900a200a605980d9039a0054014802b00725e4421c81ef1a22344c0d880430a861b1c68b8653161a58cc59040299c0e10e4014402baf22341a014ce071e321d8c680400f80b2014402688030056017c1c380b301c652d40518651001e03841f4837506e6162492f802904a60722070c01501c6028c2ba86510c220384a56850301ca1d6cbc88d091a2e11445f440e5840e0e1c308852904262ce2071d7910e3d0386bc88d0e814f14a48f1405f8056005405981cd2f2218446878d1108fe140c10381b103de344c05385291a2e1d040708d0906f6009405f844d00bd029e687861116322b5c329948b1a2e1d0458f402b802a0f9c707847f0a0602cc68092330fb21f6c417885f297238241f4837b014e00aca5a9353001e14a41b9963d121100ae1bd802b0aee02fa053c1cd2df62bec00ec41d0039013602c804d014e147c1f594b72b49029e1f5851f296e1a0405340d78782107c4d98bbd09a6458c39886a72f09029e1f5851f296e1ed2026c0590166038c02681ed0166035c3fd404d8166073428f80e5014e5e441f580b30a3e0f0468882070362039c684837b2826107c68b85110d8e2c6c4968ad7291a2c4c3c897070099039e8738d10814f073468096fb014e0deca098afb0a223852072cdd72f2202cc38f40e380a200540f680d71ab503861f3945108a2594202cc00300b2013a06ec4350876039a028c49900a2034c0c697910f39036e0ed807081b3063406bc0312df612d2069c0b3000503261e28004818b0fb400240c3808a00941bd925308a65bd48fb40bf87d20dd4b68800f24a502f61f4837b23ee011401292530aaa109422e82630b2a4e6a053cf1921ce3822051c3870ab25e1202dc51725a10056028805b0162005202dcde300a3016c02880b100ba013c08b870900b101ae0ec807c80b35e44035405180a20164005403f807e13da02cc05b1b72149467e8059014e0fa41c091d926a6028a050c13d28b5016602c95090275016629283c32f2237a46eb80a129821cf46ee945b027a016205cd5cb01c502d62ed820700a7014c07194490fb21cf441793e309e9029e6ef84ab22ee48ca051cde51bda1d04050c0491b6637a2003c00711c9027e003840e813b001c79c409b800e342a049c0071b39023e003902c8113001c7b44087800e366a042c00720cd020e0038f4880fb001c793407b800e3d9203ac0071ed501c60038d6a80df001c813406d800e4032035c0071e2501860038e3680bb001c742405b8166001c0d54055a1ce3a1a028c0510162015202cc03524661f5c410924300f5015602880591bce36e402a8ddd00b633f202ac05506f633f4bc888a71bad016e07881fa80ab379c02a8db880b302cc0284055a1ce377a028c0150016045c3848007036a001c02897911e25) (ReplayFast.packedGroup 6 0x53048ee80530a0201141f28049010207e422894b9106220d442f87c90fbe4a5c0fe804b08fe136c02b8838809750847fa40459c9a0814708403587ca00e400e8035008a012c84893812971012e02594b9106a1f248fa404b806201948114045803a37a201ac03300520f0401c801d06f65b5c05d80351efe00c40db93f3009500d673780351ce900e600e80d31a8100a600e8088804b0fb42928082803b07d4019800b07da0f04012801d0c960e1c053841f007200a47364039801600cc00e80b3005e0e1c1f683c10c96107c01280a729824edc0148e511a2e385445d921c8053126437f8028805f161405f401dab3a22245f08033004a011400e85030932002c1f68881036e077471486ff0d8e00bc20d8419007100760ee8e23004a002c294801d008a140c32681dd1a0606dc58c887708c22f942288e1a808b02cc005401d804a140c24c803300160f041f6837b2dae02cc67e804900aa1bfc022801d01ad011637f847f07ca0774281804524a610cc252885910a62184868809904361dfc3638e2280ab07741e096d71c5100be1e080a323ee23745e88569016d0096019800b07da009432583872982014ca9040259bca00cc00583e5016602b4012802f1c8e52e441a87df25f2387a017c03300160fb4292802f184a018c02a850b0139018eb44808280ab39444688e00805f002c29283ed0c9a5ef404a802f0066011406086170106018c4688dd4804b02cc05683c106f60094b6b80550177531487d90fe80ab399472f8035ad96107401a40258a4a0fb41bd97a700a602a4041852300aa073401296fb07ca491457d81230a16380202ac0a906f6148c1f697a7008a595c2aa9253087a015400c89b311ba0dd41b9850b08ee189485c80fb145d02b61f68d0d181a302c292808319fe02b44688d08815b14946058d11181a0fb41bd852300a6345c28586c7015a34040e6854103622c6cb328b14815b0dec29183c107da0114b2b80a30aaa494c4f98054813b377c1d28dd481070f1c045933b010617bc02a4087902e0bdc09e803680af1764b4240358a16435a019c03500665aea01ccb1916222fc201acddd006756f40438043007200cc28f804907da00d402b8e4d1cc210e49848bd7103e39bc325971480af00d428f83ed21ee377c6f3864b2e2a207c9848de2806b00d46ef83e11b4e1f0440f834306e20d82019c087007200cc7268e69297220d43ef8056806700e4043809d1bc600cc984409d80860f0c2928087007200d46ef83e100660d0c219933b013a1f041b088350fbe0bd497f409da1a220ac932964c80c738b40ec8e1a8067207c01990d110560f94a5c92f91c3500e66f48be1007237a202bc3e525f2389201cc04307da0274325854f070244242c2923b0d265e9c03180570a3e5c4422983a9007218dc3ab8c230d9d015e1c0923b07da192c0298057084a18c46f1409d810e43dc6f3408d878612b2043c087045e0232049d13512c9023667e80878166010e0218069042d009e32683ed004d000e04580030b9101960db8064810b03542198473117d020e045848b077d01f631b836927f901ee00283ed00be17a402c80b880eb09449cc88788083109c02040718d4a14c42b8406f89ca13bc442406d8aae44ac09886d680d700141f685e900be18dc1e286050f5e1ea42d8828d0d3d016e2ad92ab14fd01668d0833526a9013e1c084a2809b00141f683c500be17a41df84bf01c612ccaee8078808350440ae8444807b37ac0fa8f8480731d641d483a707560fb420a841306265d6201bc3c30da25c3c02d4033903e43440fa84091c9100ae0008d42804f1d4428e84bd248e0ee441a803d09f500960198dd6802b00046f5400f800201d2006c1dd00f9001e1bd83c124a601041ab400389261254a1c933c80030054003957b00060004059822e8007001c006800129ca0254046800f02da17cc001802a800f0254000808d004a0c0a000c007016200046f280150a06126404a802508865ae40068007078a00043088213040e252c59b8b41081a14a405d8ded0e822d12003c00d00b2002c961942b1486042409e809d002a000404a86110426001c03d85031592048c0ec8ef6802b00dc04a8015004e0234007816d001a53942f980ac806f034c04a822f002900ae05680da804f00ac01b8095002a02340128039004e3d2c04a808d001a1844012870d0a4a2fe469a92970fb220bca5c8f46804f025400a808d004a00dc0134039812a0054046802500d900de059802b812a00540468038801b013c035802b009a0034037957b2b5900360158095001e05b403583330102005401b8071009202b4919822704520032038c09500560134ad6801480df37a4015c1f500d6013403784390bb60ccc015800107ce0204038847f0a06227440683a1103e21fc37d86ff0e0a0d049848d171a0a344429486550656575c8bd4071aaf6343a037c09503ea0052036c0011e9901ae02780e480a714941e1841e809f02c4015404d816600ae04a802b011a00540278003009a55ec049404d812a023400a800100a60ccc04085db113a207c984804c80a755ec043404f80a6013c015404d83ba01c2015c095004a000c026802b002900e60128082800300e40588001007201ac08a84fd010501ae035809c8003025401c808d002a55ec0004053810a0774036404f809e))) (q (ReplayFast.packedGroup 6 0x16c403c814902aa056c01380d922ba452422d86eb09a61bb407981ac804f001c00180c30b6201e40aa80050ab6017c2f483ed2f96026c04a914b041d000e0108007000601ec0474003800e023c0168007000a017c05980210012003424c84430bd20fb49d080b90df61b9c9aa893706021a9412f8257049e456cbc6831501be162c038868506c6000c01a87e3004d00d629e8499078a058428084191532250cb5980f108720d1c1df882508fa4cca016c007011e00bc003805f0bd200141f686372f96026c05980210012003424c93a1012a01c41b18617000600d408e801f005900d601780070042003400283ed00be17a404a8719007200ec01a4039800e017c2f4800507da4e84017863700e202cc1b186170e3250e4be5809b00420024006849908860254173820f04be093cbc680df004f0614030842b004d00d602f85e9000a0fb49d0863700e202cc1b1861700065f2c04d8009005b12642219175041e097c12780df02c2140420c8a9904da250c21c8bdd27fe5d9c64884ea804f05544424021800e00141e2805f0bd25b5c010802d0b8e009c302402d800e023c00684990886001c0028529078a02cc0108bf9004a02542f4805f07da5b5c2d88878804b098ca1495688043001c00283c500be17a404a80210c0a00cc003805f000a0f142f480210c0a1c74b6b80b3072a003424c8095004a110c00283c52dae02cc1ca802900be17a4302871d0e221c9429483ed27425a04016863b10f209440b281992b02251c120818b0856004405a402d86020e54221859106d208cc442814d182221d434280a1012500a600283c52dae14a402f80c50f620da433b4021800e00141e296d70a52017c04a802100521e0405c4029812a001c00283c50a525b5c0598021072a003424c8443017a1c7401280c9017a017c2f4800507da4e841b186170006047489a80290c7621e41288165255900a6180859106d208cc442887512c9008602f85e9000a0fb40358033003e1ec2009c11d01160efc075802c801b004c006976e8027001c0708095000e003400980350052017c2f4800507da4e841e280091ee2008401f807902aa010c9ca88632f1a06749aa80388087452433e84d3000644d4471403f801a02540038013006a00a40048f7100424574221800507da0f1402f85e9072a251c01f887906d201148ae8043226a11bc43b887508324f52021c3ed0116134c89981750832221443a814304f900fe02f800507da0f148a485650cfa134c028803e8043001c0068443012a004c01a800900521c6400283ed00be17a4047805906c64e8439585530c2e1a140018049004201e40ad814902aa057c0218a2500e605bc136404394823c02010c04306d200841dd8430809300141f6805f0bd218dc8ad950a8087001c047800507da0f1402f85e9012a0efc071842b085e0dac2af803b00860ba4022c4192725010e5129487013500fe08e82d0806b001c05980048027038400940278f0216ec0614013800a0f1405996d708860e54b4080290e3a1c443928005016614a41f6805f0bd200cc00980b50116047489a975080274e84009811d004d00ce38e800507da017c2f487810db2026cbe596ce804f4e840099135092e10acac0888510f2056443a818112c9004e941849304b630449ea400d800e00141f6805f0bd20254029800d0026009c0148717011e16c401980c2804f001402f83ed0166014c1ca80290e52009600283ed00be17a404780710ae221e433f89468027001c2f4800500be0fb40598053078a149404a8013029a00d41c0855b0c0a1c5c26184b7004e01840088025110a118412f82630ebe00e6107809a806b001c02f800507da004c0a680b300a614942f48395001200bc38b84c3123a2212019d15b0ebd00be003802980be02e2009c00701c2004a013c05f0bd200141f693a1078a0efc01f80e3090e12cc12d8c110b764f52009c095000e00141f685e900be005c0098717007602cc029852512c600241ca805f003a4564608804c802714941e295f10c0a004c2644025a576525200ec05f0bd200141f693a1078a002400e915901220efa00ec05f0bd200141f693a1072a0024b40915901a1005e29283c5182a1cbc08c95f10c0a004e243952a801b32a4003c0070162022400380b10019001e019801d0086147c0038025030e004c0148747006200d400b90911f6642bc1f0802701fa120464390b50f961f3c01c87d0802f00d40148747006201240198043003a147c0c38013000e0fdc0db91af0f861f1c3e087cd10c243440228027012e4994869802f07721b1c00b873d206e144410d877c808b3e946439086807320ac3e290f50a220d8425340358e8e00a40198043003a147c012818700263dfc02481b7235e1f046d38f5c802700cc00e80430a3e00940c38f7f0066007402183c10a3e00940c3837b2d2602ec6f480290062012400381b7235e1f0c3e681db002600bc3638bbb0a223dca017d0b1190e3eda009c3c12d26004c8224029808602cc0c38d40804b0f04b694013815e02a41fb851f090a46d43638013137e2eec23991e1175d004e05780a907ee147c24291b50d8e28ec4df814d23c21b42003c51f07820fdc045812d189e12449c285f12372230439680250026001c065401d803a3dec019802907820fb401c8049003a00d4017864b070e) (q (ReplayFast.packedGroup 6 0x3c001800106f60fa49478011039a02ec7c08f89036e2c0a008c6530a524d42004c009001a001c0188011261220a43e4939d103e43440018001281a08648e44011800e00440018001101d00460038005001e000c0008f750dd21494397967f02323f94af886670891001e00280b1000d003e0078001000600f2006c00d01660012007c0b100090036001802a801300040018f52800f000c00a4005801e000e00380050162001c006800507da000c04a8011296e00242f4800507da52dc03c837b00be0f14302856300ea1b62008c005078a017c2f485292e6e52d49e68011004100360018007000a0fb402f8095003a01e4a5b80b30026005c04785670696073400d892702b2003200bc079000a02cc047800506f6017c2f483ed27420d3c033979e8027001c00283ed00060074a5b807906f6004c02f85e9005e01640474013800e00141f6805f0bd2025400f802f000e1c8c39280050006007403c837b07da017c2f483c5002e05340118061253600640088012804721a40208884802f00bc00387230e4a0014001801d00f20dec1f685e9078a00940458023295a44d400b88ee8047006cb208022804b00bc0038723000a000c1f6805f0bd20f1494d8041000e000c00e800507da02cc03c837b0bd24a6c43494b724e6073452396fb066e34fa00ec02f0006001c002805f00420044a5a8027251e02cc0af81cd0039008600285290a3e14941f683c500be17a494d84d3004a057c0aa802900420104bc24021800a0fb41e2805f0bd21564010402980be038c2f4800507da4e841e2858b0052010487f40298ac64524af3928325ca480c2158cba804f001c012c4190009008e04580230022006400991352e9d00868d08335019d000e00380050162000a004c033001100760068934803722fc00d89d508ee22e200dc08508e2232a00bc8f708d623aa006c21f133d000e003800507da0f1402f85e9012a000c28f9711001a005c2dd85c700fe181409890d8802f017c00283c52e2200243a8803300d5003600380050006147c02f83c52e2202cc1f685e9012a0034010801b01f205340a9801708860384047853d0b62172c061806f077e4564493801d22f2362c0d78fde803b38540eb8e28802f001402f81530a3e17a404680170255006e0038003001a001428f8bf900be0f14b88801d028e056401284430036161c01d401b800e001428f8885089a2fe402f83c500ee0fb42f480c30c7601bc0fe83bf054e5b2400d4025806e481a00ec095000e000c0068021000a147c5fc83c500be02cc03b83ed0bd200943028027088600a489a826d01c21cac0a59159008e007403394290b021792014c007000602540068021004e110c0128005078a017c059851f2e220fb42f4817d00520074a14802d0b7e21e2016d58312c900a604a80070006003401080050a3e2fe402f83ed0bd200b2013c00500be147c03b85e9011a005c01b9159240e3d140a180c70719009600283c500be02cc28f971107da17a42d880c30c76456c0128443003a50a41074025800a147c02f83c52e2216c406185e9011a005c074915900b63d12010c00500be17a41f6801f8ea2007c2d3400d800e0034047401d82c243e4442400d803a110c00180070bd2001402f83c50a3e5c44059839500421d5c04a800d07da4e84012814d02a601bc44280b508a60da48ac863b10f23e0c12c81992872249cb7d8ca6804b00742218003000e17a4002805f078a147cb8880b3072a00843ab8095001a01dc1f693a1004a05640378885016a114c1b482a7117e18ec43c826d22d60964288892728725b12012c01d0886000c00385e9000a017c1e2851f2e2202cc1ca80210eae003403b802f0d4a45240128029004e09b44a185110415009e0be80271f0500a6af38005078a017c2f481cd28fa5a0417488050bc9009e4b28633156d009600e8003000e17a4002805f078a147cb8880b3072a00843ab800d005e4524af3853d08861d6403b83ed274200941369159077e01bcbbf84b1285221d4b628a46804b05f415c401d800e023c00385e9000a017c00b8003011a0f14059851f2e220e54006801d02a604aa00ec007000a17a4001808d0022006402f8017078a147cb8880b3072a003496880370e52481c9d885710c2e051c00e89628043147c1f6863700fa0da422188850286221a006c005010e1d4422180288007001c00283c500be17a404a802100060034012802711b21812013c0050bd2017c02783ed00d9009600283ed078a017c2f4809b01865f2c2d786052d9e4362006c007000a000c0598021001a126404a8027004a01e40af81550292023c03c8a25000a17a402f804f07da4e841e285f30ab6155c2a58047006a00e49aa8785049e58e201cca2500722f5494182ef226900e61df80f3134609b201ac0350c6616cc4b240258042001c0028003016617a402f804f001a12642218095007200141f6805f0bd2009443c803ba732023a01cc095000e00340108003004e055400285e900be013c24c844307da0f1401c9769299e19ec067845b01165d3c4a1843913a100e600283c5016617a402f804f08860fb420c802510f24e643029355126e097c1279716806b2894071915b077e4d5447d88db11ee0c8446f402da5163d82013c007011e000c00380c3004200142f4805f009e003424c83ed078a) (ReplayFast.packedGroup 2 0x6001400081db000d000e0558002800b02c40024001800236e2003c0011cf90016000805c8007000402e809f014a002a000c007001200140018001001a5304407400d801e001c006803100060004a068f5f1f023cc406691e8801f00340348009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37274 : (runProg 6 (evenMask 217) (s37274,get4 s37274 0) p37274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R Z7578 u85 85),(R u1 Z3 1)⟩,⟨(R u24 Z1152 24),(R Z4680 u56 56),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5863 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2793,Z6931,Z2793,Z2793⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,Z7775,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1421 91),Z5131,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),(R (R Z6212 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z4192,Z691,Z691⟩,⟨(R u27 Z1571 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z6717,Z2435,Z2435⟩,⟨Z3173,(R (R Z7182 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z925,Z4480,Z925,Z925⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨Z2621,Z6837,Z2621,Z2621⟩,⟨Z3291,(R (R Z7288 u10 10) u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7601 u85 85),(R u65 Z28 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4726,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u57 Z2067 57),Z6032,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2834,(R Z6966 u85 85),Z2834,Z2834⟩⟩,⟨⟨Z352,Z3881,Z7811,Z352⟩,⟨Z1489,(R Z5161 u56 56),Z1489,Z1489⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,⟨(R u121 Z2975 121),Z7093,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z735,Z4270,Z735,Z735⟩,⟨(R Z1629 u16 16),(R Z5404 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u80 Z2471 80),Z6740,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3197,(R (R (R Z7216 u10 10) u74 74) u85 85),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z977 91),(R Z4540 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5748 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2651,Z6869,Z2651,Z2651⟩,⟨Z3307,Z7358,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7626 u85 85),(R u65 Z67 65)⟩,⟨(R Z1356 u74 74),Z5022,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2164 u108 108),Z6086,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2858,Z6999,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,Z5190,Z1510,Z1510⟩,⟨Z2371,(R Z6448 u85 85),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7133,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4370,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5552,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2554,(R (R Z6761 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3219,(R (R Z7245 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z1029,(R Z4580 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1932 101),(R Z5774 u36 36),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2684,Z6890,Z2684,Z2684⟩,⟨Z3351,(R Z7495 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7739,(R u65 Z127 65)⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2221 u108 108),(R (R Z6177 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2915 57),Z7024,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨Z1538,(R Z5342 u36 36),Z1538,Z1538⟩,⟨Z2407,Z6572,Z2407,Z2407⟩,⟨(R u57 Z3112 57),Z7160,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z826 80),Z4420,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1787 u36 36),Z5606,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2583,Z6804,Z2583,Z2583⟩,⟨Z3262,(R (R Z7264 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1101 22),Z4632,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u37 Z1971 37),Z5814,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2710 37),(R (R Z6909 u10 10) u74 74),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3432,Z7531,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7586 u85 85),(R u1 Z9 1)⟩,⟨Z1164,(R Z4696 u56 56),Z1164,Z1164⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5871 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2802 u86 86),Z6950,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3854,Z7785,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1425 91),Z5137,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R (R Z6224 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),(R (R Z7048 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4216 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1585 91),Z5382,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2440 44),Z6722,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3180,(R (R Z7187 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z932 u86 86),(R Z4500 u56 56),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1857,(R (R Z5713 u36 36) u56 56),Z1857,Z1857⟩,⟨Z2630,Z6844,Z2630,Z2630⟩,⟨Z3295,(R (R Z7292 u10 10) u74 74),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7607 u85 85),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4914,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2100 121),Z6046,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2841,(R Z6970 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z386 72),Z3886,Z7817,(R u72 Z386 72)⟩,⟨(R Z1498 u85 85),(R Z5174 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2353 u38 38),(R Z6406 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2979 121),(R Z7098 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4280,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1645,Z5415,Z1645,Z1645⟩,⟨(R u80 Z2481 80),Z6746,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3201,(R (R (R Z7221 u10 10) u74 74) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z985,Z4548,Z985,Z985⟩,⟨(R u101 Z1892 101),Z5752,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6874,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3311,Z7372,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,Z7688,(R u1 Z89 1)⟩,⟨(R u27 Z1372 27),Z5033,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2168 u74 74),Z6100,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2890,Z7004,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z550 91),(R Z4108 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u22 Z1514 22),Z5228,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2378,Z6536,Z2378,Z2378⟩,⟨(R u44 Z3072 44),Z7140,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4384 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1749,Z5569,Z1749,Z1749⟩,⟨Z2565,(R Z6766 u85 85),Z2565,Z2565⟩,⟨Z3234,(R (R Z7249 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R Z1036 u88 88),Z4594,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1937 101),(R Z5780 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2688,Z6895,Z2688,Z2688⟩,⟨Z3359,(R Z7500 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z7754,Z141⟩,⟨(R u91 Z1393 91),Z5108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2227 44),(R (R (R Z6181 u10 10) u74 74) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),Z7028,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z650,Z4156,Z650,Z650⟩,⟨(R Z1547 u86 86),Z5356,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2415,Z6600,Z2415,Z2415⟩,⟨(R u121 Z3136 121),Z7165,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4436,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1799,(R Z5621 u56 56),Z1799,Z1799⟩,⟨Z2587,(R Z6809 u85 85),Z2587,Z2587⟩,⟨Z3267,(R (R Z7269 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨(R u22 Z1105 22),Z4648,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u101 Z1985 101),(R Z5834 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2729 101),(R (R Z6914 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3443,Z7538,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7592 u85 85),(R u65 Z20 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4710 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u72 Z2046 72),(R (R Z5964 u10 10) u74 74),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2806,Z6956,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z284 72),Z3862,Z7791,(R u72 Z284 72)⟩,⟨(R u91 Z1429 91),(R Z5144 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z6292,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2951 57),(R (R Z7052 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z706,Z4242,Z706,Z706⟩,⟨(R u91 Z1592 91),Z5390,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2447 44),Z6727,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3186,(R (R Z7206 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z941 27),(R Z4516 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1866 u108 108),Z5718,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2639,Z6852,Z2639,Z2639⟩,⟨Z3299,Z7314,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7611 u85 85),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4987 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨Z2849,Z6988,Z2849,Z2849⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4052,Z7841,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u22 Z1502 22),Z5178,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2358,(R Z6414 u85 85),Z2358,Z2358⟩,⟨Z2998,(R Z7103 u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z757 80),Z4292,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1659,(R Z5528 u56 56),Z1659,Z1659⟩,⟨(R u121 Z2516 121),(R (R (R Z6751 u10 10) u74 74) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3205,(R (R (R Z7225 u10 10) u74 74) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4560 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1896 101),(R Z5759 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2676,Z6879,Z2676,Z2676⟩,⟨Z3315,Z7391,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z7695,(R u1 Z100 1)⟩,⟨(R u91 Z1380 91),Z5074,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2175 44),(R Z6118 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2897,Z7008,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z558 91),Z4120,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u22 Z1518 22),(R (R Z5273 u36 36) u56 56),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2382,Z6554,Z2382,Z2382⟩,⟨Z3096,Z7144,Z3096,Z3096⟩⟩,⟨⟨(R u80 Z816 80),Z4400,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1755,(R Z5582 u56 56),Z1755,Z1755⟩,⟨Z2573,(R Z6793 u85 85),Z2573,Z2573⟩,⟨Z3245,(R (R Z7254 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4606 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1941 101),(R Z5786 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2692,Z6899,Z2692,Z2692⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3792,Z7759,(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),Z5115,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2235 44),(R (R Z6192 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),Z7032,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z666,Z4164,Z666,Z666⟩,⟨(R Z1551 u86 86),(R Z5369 u56 56),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2421,Z6618,Z2421,Z2421⟩,⟨(R u121 Z3143 121),Z7171,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u22 Z896 22),Z4448,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1812,(R Z5648 u56 56),Z1812,Z1812⟩,⟨Z2591,(R Z6814 u85 85),Z2591,Z2591⟩,⟨Z3274,(R (R Z7279 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R Z4660 u56 56),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u101 Z1995 101),(R Z5847 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2740 101),(R Z6919 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3465,Z7545,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7596 u85 85),(R u65 Z24 65)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z4718 u56 56),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u72 Z2055 72),Z5996,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2829 u56 56),(R Z6961 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3874,Z7803,(R Z323 u8 8)⟩,⟨Z1455,(R (R Z5153 u36 36) u56 56),Z1455,Z1455⟩,⟨Z2329,Z6364,Z2329,Z2329⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4258,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1603,(R Z5399 u56 56),Z1603,Z1603⟩,⟨Z2464,(R (R Z6731 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3193,(R (R Z7211 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),Z4528,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1870 u108 108),Z5735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2645,Z6857,Z2645,Z2645⟩,⟨Z3303,(R Z7328 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7621 u85 85),(R u1 Z45 1)⟩,⟨(R Z1331 u10 10),(R Z5014 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2128 44),Z6072,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2854,Z6995,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z447 65),Z4086,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,Z5184,Z1506,Z1506⟩,⟨Z2366,(R Z6420 u85 85),Z2366,Z2366⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7124,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z4302,Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5544 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2532 121),(R (R Z6756 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3209,(R (R Z7240 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z1013,(R Z4572 u36 36),Z1013,Z1013⟩,⟨(R u101 Z1901 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2680,(R (R Z6884 u10 10) u74 74),Z2680,Z2680⟩,⟨Z3326,(R Z7490 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,Z7719,(R u65 Z117 65)⟩,⟨(R u91 Z1384 91),Z5081,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,Z6138,Z2214,Z2214⟩,⟨(R Z2908 u88 88),Z7014,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4140,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1529,(R Z5336 u56 56),Z1529,Z1529⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨(R Z3102 u108 108),Z7150,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4410,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1762,(R Z5594 u56 56),Z1762,Z1762⟩,⟨Z2579,Z6798,Z2579,Z2579⟩,⟨Z3257,(R (R Z7259 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),Z4616,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u37 Z1961 37),(R Z5798 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2700,(R (R (R Z6904 u10 10) u74 74) u85 85),Z2700,Z2700⟩,⟨Z3385,Z7526,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3820,Z7764,(R u72 Z186 72)⟩,⟨(R u27 Z1401 27),Z5124,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6200 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2939 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u27 Z1560 27),(R Z5374 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6693,Z2431,Z2431⟩,⟨Z3155,(R (R Z7177 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z913,Z4464,Z913,Z913⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨Z2600,Z6829,Z2600,Z2600⟩,⟨Z3283,(R (R Z7283 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨(R u22 Z1114 22),Z4668,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1999 101),Z5851,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2781,Z6927,Z2781,Z2781⟩,⟨Z3550,Z7556,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R Z7579 u85 85),(R u1 Z4 1)⟩,⟨(R u24 Z1154 24),Z4684,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5865 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2796,(R Z6946 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,Z7782,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1422 91),(R Z5134 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),(R (R Z6218 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4198,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u27 Z1572 27),(R Z5379 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2436 44),(R Z6718 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3174,(R (R Z7184 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z929,Z4486,Z929,Z929⟩,⟨Z1851,(R Z5703 u56 56),Z1851,Z1851⟩,⟨Z2623,Z6839,Z2623,Z2623⟩,⟨Z3292,(R (R Z7289 u10 10) u74 74),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7602 u85 85),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),(R (R Z6034 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2837,(R Z6967 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z380 72),Z3882,Z7813,(R u72 Z380 72)⟩,⟨(R Z1494 u85 85),Z5163,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2348,Z6394,Z2348,Z2348⟩,⟨(R u121 Z2976 121),Z7094,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨(R u80 Z1635 80),(R Z5408 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2475,Z6742,Z2475,Z2475⟩,⟨Z3198,(R (R (R Z7217 u10 10) u74 74) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z979 91),Z4542,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),(R Z5749 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2656,Z6870,Z2656,Z2656⟩,⟨Z3308,Z7366,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7629 u85 85),(R u65 Z68 65)⟩,⟨(R Z1357 u74 74),(R Z5025 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6090,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2886,Z7000,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u22 Z1511 22),Z5191,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨Z3052,Z7135,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4372,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5555 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2557,(R (R Z6762 u10 10) u74 74),Z2557,Z2557⟩,⟨Z3220,(R (R Z7246 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z1030,(R Z4584 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1933 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2685,Z6891,Z2685,Z2685⟩,⟨Z3352,(R Z7496 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7740,(R u65 Z129 65)⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R (R Z6178 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u57 Z2923 57),Z7025,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z640,(R Z4150 u36 36),Z640,Z640⟩,⟨Z1539,Z5345,Z1539,Z1539⟩,⟨Z2409,Z6580,Z2409,Z2409⟩,⟨(R u57 Z3117 57),Z7161,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z830,Z4424,Z830,Z830⟩,⟨(R Z1788 u36 36),(R Z5608 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2584,Z6805,Z2584,Z2584⟩,⟨Z3263,(R (R Z7266 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1102 22),(R Z4636 u56 56),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u37 Z1972 37),Z5817,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2712 37),(R (R Z6911 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3433,Z7533,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7588 u85 85),(R u1 Z11 1)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5954,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2803 u86 86),Z6951,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3858,Z7786,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1426 91),(R Z5138 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),(R (R Z6225 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2948 57),(R (R Z7049 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4224,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1586 91),Z5383,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2441 44),Z6723,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3181,(R (R (R Z7202 u10 10) u74 74) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z933,Z4504,Z933,Z933⟩,⟨Z1860,(R Z5714 u36 36),Z1860,Z1860⟩,⟨Z2632,Z6847,Z2632,Z2632⟩,⟨Z3296,(R Z7307 u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7608 u85 85),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4917 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),(R Z6050 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2842,Z6982,Z2842,Z2842⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3890,Z7835,(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1499 u85 85),Z5175,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2354 u38 38),(R Z6408 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2980 121),(R Z7099 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4284,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1648 80),Z5416,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2482 u108 108),Z6747,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3202,(R (R (R Z7222 u10 10) u74 74) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z989,Z4550,Z989,Z989⟩,⟨(R u101 Z1893 101),(R Z5754 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6876,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3312,Z7383,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,Z7691,(R u1 Z90 1)⟩,⟨(R u27 Z1377 27),(R Z5038 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6102 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2891,Z7005,Z2891,Z2891⟩⟩,⟨⟨(R u91 Z554 91),Z4110,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u22 Z1515 22),(R Z5231 u56 56),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2379,Z6538,Z2379,Z2379⟩,⟨Z3074,Z7141,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z813 80),Z4386,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1752,Z5570,Z1752,Z1752⟩,⟨Z2568,Z6768,Z2568,Z2568⟩,⟨Z3237,(R (R Z7251 u10 10) u74 74),Z3237,Z3237⟩⟩,⟨⟨(R Z1037 u88 88),Z4596,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1938 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2689,Z6896,Z2689,Z2689⟩,⟨Z3372,Z7512,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3784,Z7755,(R (R Z163 u8 8) u36 36)⟩,⟨Z1394,(R Z5111 u56 56),Z1394,Z1394⟩,⟨(R u44 Z2229 44),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),Z7029,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,⟨(R Z1548 u86 86),(R Z5359 u56 56),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2416,Z6606,Z2416,Z2416⟩,⟨(R u121 Z3137 121),Z7166,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4440,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1801,(R Z5634 u56 56),Z1801,Z1801⟩,⟨Z2588,(R Z6810 u85 85),Z2588,Z2588⟩,⟨Z3268,(R (R Z7270 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),Z4652,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u101 Z1986 101),(R Z5839 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2732 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3452,Z7540,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7593 u85 85),(R u65 Z21 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4712 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u72 Z2052 72),Z5974,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2817,Z6957,Z2817,Z2817⟩⟩,⟨⟨(R Z298 u86 86),Z3864,Z7793,(R Z298 u86 86)⟩,⟨(R u91 Z1430 91),Z5146,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),(R Z6350 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2952 57),(R Z7082 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R u91 Z1596 91),Z5394,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,Z6728,Z2449,Z2449⟩,⟨Z3187,(R (R Z7207 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1867,Z5729,Z1867,Z1867⟩,⟨Z2641,Z6853,Z2641,Z2641⟩,⟨Z3300,Z7317,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7618 u85 85),(R u1 Z38 1)⟩,⟨Z1307,Z4988,Z1307,Z1307⟩,⟨Z2117,Z6066,Z2117,Z2117⟩,⟨Z2850,Z6990,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4060,Z7845,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1503,(R Z5179 u56 56),Z1503,Z1503⟩,⟨Z2361,(R Z6416 u85 85),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7104 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4296,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5535,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2523 121),(R (R Z6753 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3206,(R (R (R Z7226 u10 10) u74 74) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z1003,(R Z4562 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R Z5761 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2677,Z6880,Z2677,Z2677⟩,⟨Z3316,Z7392,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,Z7699,(R u1 Z101 1)⟩,⟨(R u91 Z1381 91),Z5076,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z6130,Z2207,Z2207⟩,⟨Z2899,Z7010,Z2899,Z2899⟩⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,⟨Z1519,(R Z5294 u56 56),Z1519,Z1519⟩,⟨Z2388,Z6556,Z2388,Z2388⟩,⟨(R Z3099 u108 108),Z7146,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4406 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1759,(R Z5583 u56 56),Z1759,Z1759⟩,⟨Z2574,Z6795,Z2574,Z2574⟩,⟨Z3246,(R (R Z7255 u10 10) u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4608 u56 56),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1958,(R Z5787 u36 36),Z1958,Z1958⟩,⟨Z2693,Z6900,Z2693,Z2693⟩,⟨Z3380,Z7522,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3795,Z7761,(R u72 Z173 72)⟩,⟨(R u27 Z1398 27),Z5116,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2236 44),(R (R Z6194 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),Z7033,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,(R Z4174 u56 56),Z668,Z668⟩,⟨(R Z1552 u86 86),Z5370,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2427,Z6626,Z2427,Z2427⟩,⟨(R u121 Z3144 121),Z7172,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,Z4452,Z898,Z898⟩,⟨Z1813,(R Z5649 u56 56),Z1813,Z1813⟩,⟨Z2592,(R Z6815 u85 85),Z2592,Z2592⟩,⟨Z3276,(R (R Z7280 u10 10) u74 74),Z3276,Z3276⟩⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),Z4662,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u101 Z1996 101),(R Z5848 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2753,Z6922,Z2753,Z2753⟩,⟨Z3512,Z7552,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7597 u85 85),(R u65 Z25 65)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z4720 u56 56),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u72 Z2056 72),Z6014,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2830 u56 56),(R Z6962 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3875,Z7805,(R Z324 u8 8)⟩,⟨Z1470,(R Z5154 u36 36),Z1470,Z1470⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨(R u57 Z2956 57),Z7087,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z717,Z4260,Z717,Z717⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨(R u80 Z2465 80),Z6734,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3194,(R (R Z7212 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z970 91),Z4532,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z5736,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2646,Z6858,Z2646,Z2646⟩,⟨Z3304,Z7347,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7622 u85 85),(R u65 Z62 65)⟩,⟨Z1344,(R Z5018 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2131 44),Z6080,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2855,Z6996,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,(R Z5187 u56 56),Z1507,Z1507⟩,⟨Z2367,(R Z6434 u85 85),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7126,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z776,Z4304,Z776,Z776⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5547 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,(R (R Z6758 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3210,(R (R Z7242 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1018,(R (R Z4574 u36 36) u56 56),Z1018,Z1018⟩,⟨(R u101 Z1902 101),(R Z5771 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2681,Z6885,Z2681,Z2681⟩,⟨Z3337,(R Z7491 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,Z7721,(R u65 Z118 65)⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2217 u108 108),Z6154,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2909 u88 88),Z7015,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u80 Z596 80),Z4142,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1530,Z5337,Z1530,Z1530⟩,⟨Z2403,Z6566,Z2403,Z2403⟩,⟨(R Z3103 u108 108),Z7151,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4412,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨Z2580,Z6800,Z2580,Z2580⟩,⟨Z3258,(R (R Z7261 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),Z4620,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u37 Z1962 37),Z5799,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2703 37),(R (R Z6906 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3386,Z7528,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z187,Z3822,Z7770,Z187⟩,⟨(R u27 Z1402 27),Z5125,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6202 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z4182,Z679,Z679⟩,⟨(R u27 Z1565 27),(R Z5375 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3158,(R (R Z7178 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z918,Z4468,Z918,Z918⟩,⟨Z1845,(R Z5665 u36 36),Z1845,Z1845⟩,⟨Z2616,Z6830,Z2616,Z2616⟩,⟨(R Z3288 u56 56),(R (R Z7284 u10 10) u74 74),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u22 Z1115 22),Z4670,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z2000 101),Z5852,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2784,Z6928,Z2784,Z2784⟩,⟨Z3563,Z7559,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R Z7582 u85 85),(R u1 Z5 1)⟩,⟨(R u24 Z1156 24),Z4688,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5869 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2800,Z6948,Z2800,Z2800⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3835,Z7783,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1423 91),Z5135,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),(R (R Z6220 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),(R (R Z7045 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4210,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1580 91),(R Z5380 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z6720,Z2437,Z2437⟩,⟨Z3178,(R (R Z7185 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨(R Z930 u86 86),Z4488,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1854,(R Z5708 u36 36),Z1854,Z1854⟩,⟨Z2626,Z6842,Z2626,Z2626⟩,⟨Z3293,(R (R Z7290 u10 10) u74 74),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7604 u85 85),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4730,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),(R (R Z6036 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,(R Z6968 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3883,Z7814,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1495 u85 85),(R Z5168 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2350 u38 38),Z6398,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2977 121),(R Z7096 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4276 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1642 80),(R Z5412 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2476 80),Z6744,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3199,(R (R (R Z7218 u10 10) u74 74) u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z980 91),Z4544,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),Z5750,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2662,Z6871,Z2662,Z2662⟩,⟨Z3309,Z7367,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R Z7631 u85 85),(R u65 Z71 65)⟩,⟨(R Z1358 u74 74),Z5026,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6094,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2887,Z7001,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1512,Z5192,Z1512,Z1512⟩,⟨Z2376,Z6510,Z2376,Z2376⟩,⟨(R u44 Z3064 44),Z7136,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R u80 Z809 80),Z4378,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5558,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2560,(R (R Z6763 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3221,(R (R Z7247 u10 10) u74 74),Z3221,Z3221⟩⟩,⟨⟨Z1031,(R Z4588 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1934 101),(R Z5776 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2686,Z6892,Z2686,Z2686⟩,⟨Z3353,(R Z7498 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,Z7743,(R u65 Z130 65)⟩,⟨(R u91 Z1391 91),Z5104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2224 44),(R (R Z6179 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),Z7026,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,(R Z4152 u36 36),Z642,Z642⟩,⟨Z1542,(R Z5348 u56 56),Z1542,Z1542⟩,⟨Z2411,Z6584,Z2411,Z2411⟩,⟨(R u57 Z3118 57),Z7162,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1791,(R Z5610 u36 36),Z1791,Z1791⟩,⟨Z2585,(R Z6807 u85 85),Z2585,Z2585⟩,⟨Z3264,(R (R Z7267 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u22 Z1103 22),Z4640,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u37 Z1973 37),(R Z5819 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2714 37),(R (R Z6912 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3437,Z7536,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7589 u85 85),(R u1 Z18 1)⟩,⟨Z1194,Z4704,Z1194,Z1194⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨(R Z2804 u86 86),Z6953,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z247,Z3859,Z7787,Z247⟩,⟨(R u91 Z1427 91),Z5139,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R (R Z6228 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2949 57),(R (R Z7050 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4228,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1590 91),(R Z5386 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z6725,Z2443,Z2443⟩,⟨Z3182,(R (R Z7204 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨(R Z934 u86 86),Z4508,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1863,(R Z5715 u36 36),Z1863,Z1863⟩,⟨Z2633,Z6850,Z2633,Z2633⟩,⟨Z3297,Z7310,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7609 u85 85),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4942 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6052 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z6983,Z2845,Z2845⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3891,Z7836,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,Z5176,Z1500,Z1500⟩,⟨(R Z2355 u38 38),(R Z6410 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7101 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4286,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1651 80),Z5417,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2490 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3203,(R (R (R Z7223 u10 10) u74 74) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u24 Z995 24),Z4552,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1894 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2674,Z6877,Z2674,Z2674⟩,⟨Z3313,Z7384,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7693,(R u1 Z91 1)⟩,⟨(R u91 Z1378 91),Z5039,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,(R (R Z6104 u10 10) u74 74),Z2170,Z2170⟩,⟨Z2893,Z7006,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1516,(R Z5248 u36 36),Z1516,Z1516⟩,⟨Z2380,Z6550,Z2380,Z2380⟩,⟨Z3089,Z7142,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4388,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1753,Z5571,Z1753,Z1753⟩,⟨Z2570,Z6770,Z2570,Z2570⟩,⟨Z3239,(R (R Z7252 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨(R Z1038 u88 88),Z4600,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1939 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2690,Z6897,Z2690,Z2690⟩,⟨Z3373,Z7513,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3786,Z7756,(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),Z5112,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2230 44),(R (R (R Z6184 u10 10) u74 74) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),Z7030,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z657,Z4160,Z657,Z657⟩,⟨Z1549,Z5362,Z1549,Z1549⟩,⟨Z2418,Z6610,Z2418,Z2418⟩,⟨(R u121 Z3138 121),Z7168,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z883,Z4442,Z883,Z883⟩,⟨Z1808,Z5636,Z1808,Z1808⟩,⟨Z2589,(R Z6812 u85 85),Z2589,Z2589⟩,⟨Z3270,(R (R Z7271 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z4656,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u101 Z1987 101),(R Z5843 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u101 Z2734 101),(R (R Z6916 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3456,Z7541,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7594 u85 85),(R u65 Z22 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4714 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u72 Z2053 72),(R Z5978 u85 85),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2824,Z6958,Z2824,Z2824⟩⟩,⟨⟨Z300,Z3866,Z7795,Z300⟩,⟨Z1446,(R Z5148 u36 36),Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z6358,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4246,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1597 91),Z5397,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2452 44),Z6729,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3188,(R (R Z7209 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1868 u108 108),Z5732,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2642,Z6854,Z2642,Z2642⟩,⟨Z3301,(R Z7322 u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7619 u85 85),(R u1 Z39 1)⟩,⟨Z1329,Z5005,Z1329,Z1329⟩,⟨(R u44 Z2119 44),Z6068,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2852,Z6992,Z2852,Z2852⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4080,Z7850,(R (R u72 Z402 72) u88 88)⟩,⟨Z1504,Z5180,Z1504,Z1504⟩,⟨Z2362,(R Z6418 u85 85),Z2362,Z2362⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7105 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4298 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5538 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z6754 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3207,(R (R Z7238 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1005,(R Z4564 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R Z5765 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2678,Z6882,Z2678,Z2678⟩,⟨Z3317,Z7394,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,Z7701,(R u65 Z115 65)⟩,⟨(R u91 Z1382 91),Z5077,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z2902,Z7011,Z2902,Z2902⟩⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,⟨(R u22 Z1520 22),Z5327,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2389,Z6558,Z2389,Z2389⟩,⟨Z3100,Z7147,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4407 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨Z2577,Z6796,Z2577,Z2577⟩,⟨Z3247,(R (R Z7256 u10 10) u74 74),Z3247,Z3247⟩⟩,⟨⟨Z1068,Z4610,Z1068,Z1068⟩,⟨(R u37 Z1959 37),Z5789,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2695,(R (R Z6901 u10 10) u74 74),Z2695,Z2695⟩,⟨Z3382,Z7523,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3799,Z7762,(R u72 Z184 72)⟩,⟨(R u27 Z1399 27),(R Z5117 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2239 44),(R (R Z6196 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2937 121),Z7035,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z669,(R Z4176 u56 56),Z669,Z669⟩,⟨(R u27 Z1554 27),Z5372,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z6682,Z2429,Z2429⟩,⟨(R u121 Z3149 121),(R (R Z7174 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u22 Z901 22),(R Z4456 u56 56),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1814,Z5656,Z1814,Z1814⟩,⟨Z2593,(R Z6816 u85 85),Z2593,Z2593⟩,⟨Z3277,(R (R Z7281 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),Z4664,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u101 Z1997 101),(R Z5849 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2758,Z6923,Z2758,Z2758⟩,⟨Z3515,Z7554,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7599 u85 85),(R u65 Z26 65)⟩,⟨(R u24 Z1206 24),Z4722,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u72 Z2057 72),Z6016,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2831 u56 56),(R Z6963 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z332 72),Z3879,Z7806,(R u72 Z332 72)⟩,⟨Z1476,(R Z5155 u36 36),Z1476,Z1476⟩,⟨Z2341,Z6372,Z2341,Z2341⟩,⟨(R u121 Z2973 121),Z7089,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4264,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 Z1621 24),Z5401,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2469,(R Z6735 u85 85),Z2469,Z2469⟩,⟨Z3195,(R (R Z7213 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z971 91),Z4536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5737,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2647,Z6860,Z2647,Z2647⟩,⟨Z3305,Z7349,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R Z7623 u85 85),(R u65 Z64 65)⟩,⟨Z1351,(R Z5020 u36 36),Z1351,Z1351⟩,⟨Z2148,Z6082,Z2148,Z2148⟩,⟨Z2856,Z6997,Z2856,Z2856⟩⟩,⟨⟨(R Z455 u74 74),Z4092,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u22 Z1508 22),(R Z5188 u56 56),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2368,(R Z6438 u85 85),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7128,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4308,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5548 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,(R (R Z6759 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3211,(R (R Z7243 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1019,(R (R Z4576 u36 36) u56 56),Z1019,Z1019⟩,⟨(R u101 Z1903 101),(R Z5772 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2682,Z6887,Z2682,Z2682⟩,⟨Z3339,(R Z7492 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,Z7728,(R u65 Z125 65)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2219 u108 108),Z6162,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2910 u88 88),Z7022,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u80 Z608 80),Z4144,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1532,Z5338,Z1532,Z1532⟩,⟨Z2404,Z6568,Z2404,Z2404⟩,⟨Z3105,Z7158,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z822 80),Z4414,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2581,Z6801,Z2581,Z2581⟩,⟨Z3259,(R (R Z7262 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),Z4624,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u37 Z1969 37),(R Z5811 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2706 37),(R (R Z6907 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3388,Z7529,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z191,Z3823,Z7772,Z191⟩,⟨(R u27 Z1403 27),Z5126,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,(R (R Z6204 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 Z2941 121),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨(R u27 Z1566 27),(R Z5376 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R (R Z6714 u10 10) u74 74),Z2433,Z2433⟩,⟨Z3160,(R (R Z7179 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z923,Z4472,Z923,Z923⟩,⟨Z1847,(R (R Z5668 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2618,Z6833,Z2618,Z2618⟩,⟨(R Z3289 u56 56),(R (R Z7286 u10 10) u74 74),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1148,Z4672,Z1148,Z1148⟩,⟨Z2009,(R Z5853 u56 56),Z2009,Z2009⟩,⟨Z2790,Z6929,Z2790,Z2790⟩,⟨Z3564,Z7560,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7585 u85 85),(R u1 Z7 1)⟩,⟨(R u24 Z1158 24),Z4692,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5870 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2801 u86 86),Z6949,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3839,Z7784,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1424 91),Z5136,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R (R Z6222 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,(R (R Z7047 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4212,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1584 91),(R Z5381 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,Z6721,Z2438,Z2438⟩,⟨Z3179,(R (R Z7186 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨(R Z931 u86 86),Z4496,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1856,(R Z5710 u36 36),Z1856,Z1856⟩,⟨Z2627,Z6843,Z2627,Z2627⟩,⟨Z3294,(R (R Z7291 u10 10) u74 74),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7606 u85 85),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),Z6038,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2840,(R Z6969 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3884,Z7816,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1496,Z5172,Z1496,Z1496⟩,⟨(R Z2351 u38 38),Z6400,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2978 121),(R Z7097 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4278,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1644 80),(R Z5414 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2477 80),Z6745,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3200,(R (R (R Z7219 u10 10) u74 74) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z982 91),Z4546,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),Z5751,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6873,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3310,Z7371,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3691,(R Z7632 u85 85),(R Z87 u74 74)⟩,⟨(R u27 Z1365 27),Z5029,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6098,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨Z2888,Z7003,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z548 91),(R Z4106 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,(R Z5204 u56 56),Z1513,Z1513⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨(R u44 Z3069 44),Z7137,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4380,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1737 u38 38),(R Z5568 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2563,Z6765,Z2563,Z2563⟩,⟨Z3233,(R (R Z7248 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1035,Z4592,Z1035,Z1035⟩,⟨(R u101 Z1936 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2687,Z6893,Z2687,Z2687⟩,⟨Z3357,(R Z7499 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3776,Z7745,Z139⟩,⟨(R u91 Z1392 91),(R Z5105 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2226 44),(R (R Z6180 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),Z7027,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z643,Z4154,Z643,Z643⟩,⟨Z1545,(R Z5353 u36 36),Z1545,Z1545⟩,⟨Z2414,Z6596,Z2414,Z2414⟩,⟨(R u121 Z3132 121),Z7163,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4432 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1796,(R (R Z5613 u36 36) u56 56),Z1796,Z1796⟩,⟨Z2586,(R Z6808 u85 85),Z2586,Z2586⟩,⟨Z3265,(R (R Z7268 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨(R u22 Z1104 22),Z4644,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u37 Z1974 37),Z5820,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2716 37),(R (R Z6913 u10 10) u74 74),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3441,Z7537,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7591 u85 85),(R u65 Z19 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4708,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2044 72),(R (R Z5962 u10 10) u74 74),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2805 u86 86),Z6954,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3861,Z7790,(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1428 91),Z5141,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z6262,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2950 57),(R (R Z7051 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,(R Z4240 u56 56),Z705,Z705⟩,⟨(R u91 Z1591 91),Z5387,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2446 44),Z6726,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3184,(R (R Z7205 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z935 u86 86),Z4512,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1865 u108 108),(R Z5716 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2636,Z6851,Z2636,Z2636⟩,⟨Z3298,Z7312,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7610 u85 85),Z35⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4969 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2109 121),Z6058,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,Z6986,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z392 72),Z4050,Z7837,(R u72 Z392 72)⟩,⟨Z1501,Z5177,Z1501,Z1501⟩,⟨Z2356,(R Z6412 u85 85),Z2356,Z2356⟩,⟨(R u121 Z2982 121),(R Z7102 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4288,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1654 u88 88),Z5525,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u57 Z2499 57),(R (R Z6750 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3204,(R (R (R Z7224 u10 10) u74 74) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4556 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1895 101),(R Z5758 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2675,Z6878,Z2675,Z2675⟩,⟨Z3314,Z7387,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3727,Z7694,(R u1 Z92 1)⟩,⟨(R u91 Z1379 91),(R Z5053 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2172 44),Z6114,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2896,Z7007,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1517 22),(R Z5264 u56 56),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2381,Z6552,Z2381,Z2381⟩,⟨Z3093,Z7143,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z815 80),Z4396,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1754,(R Z5581 u56 56),Z1754,Z1754⟩,⟨Z2571,Z6778,Z2571,Z2571⟩,⟨Z3240,(R (R Z7253 u10 10) u74 74),Z3240,Z3240⟩⟩,⟨⟨(R Z1040 u88 88),Z4604,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1940 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2691,Z6898,Z2691,Z2691⟩,⟨Z3375,Z7516,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3789,Z7758,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),Z5113,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2233 44),(R (R Z6190 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),Z7031,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,⟨(R Z1550 u86 86),Z5366,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2420,Z6614,Z2420,Z2420⟩,⟨(R u121 Z3142 121),Z7169,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u22 Z894 22),Z4444,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1811,(R Z5647 u56 56),Z1811,Z1811⟩,⟨Z2590,(R Z6813 u85 85),Z2590,Z2590⟩,⟨Z3271,(R (R Z7278 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R Z4658 u56 56),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u101 Z1988 101),Z5844,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u101 Z2738 101),Z6918,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3463,Z7543,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7595 u85 85),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),(R Z4716 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2054,Z5990,Z2054,Z2054⟩,⟨(R Z2827 u56 56),(R Z6960 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3868,Z7796,(R Z322 u8 8)⟩,⟨Z1447,(R Z5150 u36 36),Z1447,Z1447⟩,⟨Z2325,Z6362,Z2325,Z2325⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4252,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1598 91),Z5398,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2463,Z6730,Z2463,Z2463⟩,⟨Z3192,(R (R Z7210 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z964 91),Z4526,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1869 u108 108),(R Z5734 u56 56),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2644,Z6855,Z2644,Z2644⟩,⟨Z3302,(R Z7324 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7620 u85 85),(R u1 Z42 1)⟩,⟨(R Z1330 u10 10),(R Z5013 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨Z2853,Z6993,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),(R Z4084 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u22 Z1505 22),(R Z5183 u56 56),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2365,(R Z6419 u85 85),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7106 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4300 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5542 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),(R (R Z6755 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3208,(R (R Z7239 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4568 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1899 101),(R Z5767 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2679,Z6883,Z2679,Z2679⟩,⟨Z3321,Z7396,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7703,(R u65 Z116 65)⟩,⟨(R u91 Z1383 91),(R Z5078 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2211,Z6136,Z2211,Z2211⟩,⟨(R Z2907 u88 88),Z7012,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u44 Z574 44),Z4128,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1527,Z5333,Z1527,Z1527⟩,⟨Z2392,Z6560,Z2392,Z2392⟩,⟨(R Z3101 u108 108),Z7148,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4408 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨Z2578,Z6797,Z2578,Z2578⟩,⟨Z3251,(R (R Z7257 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),Z4612,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u37 Z1960 37),Z5793,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2699,(R (R Z6903 u10 10) u74 74),Z2699,Z2699⟩,⟨Z3384,Z7525,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3818,Z7763,(R u72 Z185 72)⟩,⟨(R u27 Z1400 27),Z5120,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2242 44),(R (R Z6198 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2938 121),Z7036,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨(R u27 Z1559 27),(R Z5373 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6690,Z2430,Z2430⟩,⟨(R u121 Z3150 121),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z911,Z4460,Z911,Z911⟩,⟨Z1815,(R Z5659 u56 56),Z1815,Z1815⟩,⟨Z2594,(R Z6817 u85 85),Z2594,Z2594⟩,⟨Z3280,(R (R Z7282 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨(R u22 Z1112 22),Z4666,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1998 101),Z5850,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u22 Z2771 22),Z6924,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3519,Z7555,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7600 u85 85),(R u65 Z27 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z4724,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,⟨Z2833,(R Z6965 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u72 Z334 72),Z3880,Z7807,(R u72 Z334 72)⟩,⟨Z1477,Z5158,Z1477,Z1477⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨(R u121 Z2974 121),Z7090,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,Z4268,Z724,Z724⟩,⟨(R u24 Z1624 24),Z5402,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u80 Z2470 80),Z6738,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3196,(R (R Z7214 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z973 91),(R Z4538 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),(R Z5747 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2649,Z6862,Z2649,Z2649⟩,⟨Z3306,Z7354,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7625 u85 85),(R u65 Z65 65)⟩,⟨Z1355,Z5021,Z1355,Z1355⟩,⟨Z2160,Z6084,Z2160,Z2160⟩,⟨Z2857,Z6998,Z2857,Z2857⟩⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,⟨(R u22 Z1509 22),(R Z5189 u56 56),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2369,(R Z6442 u85 85),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7131,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4312,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1712,(R Z5550 u36 36),Z1712,Z1712⟩,⟨Z2553,(R (R Z6760 u10 10) u74 74),Z2553,Z2553⟩,⟨Z3214,(R (R Z7244 u10 10) u74 74),Z3214,Z3214⟩⟩,⟨⟨Z1025,(R Z4578 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1904 101),(R Z5773 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2683,(R Z6888 u85 85),Z2683,Z2683⟩,⟨Z3341,(R Z7493 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3754,Z7737,(R u65 Z126 65)⟩,⟨(R u91 Z1388 91),(R Z5084 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2220 u108 108),(R (R Z6170 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2911 u88 88),Z7023,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4146,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1533,Z5339,Z1533,Z1533⟩,⟨Z2406,Z6570,Z2406,Z2406⟩,⟨(R u57 Z3106 57),Z7159,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4416,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1786 u36 36),(R Z5604 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2582,Z6803,Z2582,Z2582⟩,⟨Z3260,(R (R Z7263 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u22 Z1100 22),Z4628,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u37 Z1970 37),(R Z5813 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2708 37),(R (R Z6908 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3390,Z7530,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3824,Z7774,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1404 27),Z5127,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),(R (R Z6210 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨(R u27 Z1570 27),(R Z5377 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z6715,Z2434,Z2434⟩,⟨Z3172,(R (R Z7180 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z924,(R Z4476 u36 36),Z924,Z924⟩,⟨Z1848,(R Z5689 u56 56),Z1848,Z1848⟩,⟨Z2619,Z6835,Z2619,Z2619⟩,⟨(R Z3290 u56 56),(R (R Z7287 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u24 Z1151 24),Z4676,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2011,(R Z5857 u56 56),Z2011,Z2011⟩,⟨Z2791,Z6930,Z2791,Z2791⟩,⟨Z3566,Z7566,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37274 ok37274)
