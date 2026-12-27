import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 8781541969884674048014) (lf 57349)) (node (lf 88253503491431971867082756) (lf 123158389325868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 7084387479601361141788) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 13288128563) (lf 1876069) (lf 1876069))) (node (node (lf 1122313) (lf 3359031) (lf 130852219371546) (lf 1122313)) (node (lf 4094042157) (lf 1144019867797536832) (lf 4094042157) (lf 4094042157)) (node (lf 13490512009) (lf 9297996775047603634216) (lf 13490512009) (lf 13490512009)) (node (lf 16913375466) (lf 630578719991365640) (lf 16913375466) (lf 16913375466))) (node (node (lf 1812111379) (lf 3506547) (lf 140752253354076) (lf 1812111379)) (node (lf 417811) (lf 85771571003420) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 1144024268192858158) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 9445624753240890982408) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194837147) (lf 1035935126880305176) (lf 8781641078763290329156) (lf 120407194837147)) (node (lf 16711622825) (lf 136352864796792) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1112466082901360648) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 8117414146134136815628) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204359) (lf 3227913) (lf 108861583835156) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1135014320159031342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806492703664705568816) (lf 9150548916650155622428) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1099008066820260004) (lf 16577822828) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 110511187435657) (lf 3260741) (lf 96768029491236) (lf 110511187435657)) (node (lf 59926403915789) (lf 139651399532611) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 9150548923247225389096) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983726) (lf 6936642379230459625480) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 3441021) (lf 8781496945983028166692) (lf 99516071190675)) (node (lf 134702859460773) (lf 1134993977180651550) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 1144024268998164538) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 639588118269378572) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 878307490923020316) (lf 1062971565098647632) (lf 33537050976269)) (node (lf 35738222026805) (lf 1135033559599251558) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 1112511163147206668) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138711704186634747966) (lf 1071933684510752780) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 7231970434992514236436) (lf 2483134469)) (node (lf 1384489) (lf 1135006071473012788) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 9150341752166807830558) (lf 581699) (lf 581699)) (node (lf 843877) (lf 135801497845808) (lf 843877) (lf 843877))) (node (node (lf 1206988891270258692) (lf 3260753) (lf 129754184122416) (lf 1206988891270258692)) (node (lf 131404458745999) (lf 1117010364661170262) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 864793387331960876) (lf 16040714439) (lf 16040714439)) (node (lf 892977) (lf 107761266884616) (lf 892977) (lf 892977))) (node (node (lf 5838725143) (lf 9664815148) (lf 8781713118765142343716) (lf 5838725143)) (node (lf 1515687) (lf 102264245534764) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 1117009269243183188) (lf 15101239449) (lf 15101239449)) (node (lf 8389615723) (lf 7231817308207136849932) (lf 8389615723) (lf 8389615723))) (node (node (lf 990878240020267148) (lf 1035935127282958366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33538661785629) (lf 6862945485923151052828) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 81369229582356) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658083965) (lf 84671925010446) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1153002877057892372) (lf 1006706695)) (node (lf 828759099802173604) (lf 1144021520219095098) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 864783491727196200) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 120958292295760) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 3211615) (lf 130855037943876) (lf 6420178585566483398790)) (node (lf 4362477613) (lf 1117018065000661092) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 1008922871206674476) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 792708306576998408) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 123158389719136) (lf 8781532987974186729532) (lf 10268893333)) (node (lf 3825639449) (lf 1008905282241953844) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 8412724220483030745172) (lf 8255152219) (lf 8255152219)) (node (lf 70926889492541) (lf 6493992581253686394892) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 855771350710796430) (lf 1026927928699289640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 954848888547016732) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922204) (lf 135800021450778) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034753) (lf 738668409583337486) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 8707854072781503954958) (lf 286727)) (node (lf 88255274414894044026257412) (lf 136348770959404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 1466448) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188972292462395396) (lf 3391803) (lf 738675006653104154) (lf 1188972292462395396)) (node (lf 3020201997) (lf 117661167083606) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 1008916278968844328) (lf 745551) (lf 745551)) (node (lf 7449960551) (lf 8781280757807751200776) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 3375481) (lf 130857722298476) (lf 10403111059)) (node (lf 1466515) (lf 864776900026302492) (lf 1466515) (lf 1466515)) (node (lf 134705007206549) (lf 9372080992216517935150) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 1152996279988125704) (lf 7852433461) (lf 7852433461))) (node (node (lf 6862900449933387776138) (lf 1135014318682636312) (lf 8781713136357328388164) (lf 6862900449933387776138)) (node (lf 4094124059) (lf 1117009265485086804) (lf 4094124059) (lf 4094124059)) (node (lf 12839366271999406669852) (lf 16577003528) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 8191237151226128269324) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3244301) (lf 129752305074196) (lf 1335435)) (node (lf 3154452519) (lf 864790093830291508) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 9298167905236374257692) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820014244) (lf 17180917811) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7379382255801213173892) (lf 3211591) (lf 11006509092) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 1026937272601968724) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9371954888128416448552) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 8781316786604770230280) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 3383707) (lf 8707745998485074772004) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 837761899331797032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 9150620990736868098106) (lf 15101255893) (lf 15101255893)) (node (lf 2040055) (lf 8781289767206029213708) (lf 2040055) (lf 2040055))) (node (node (lf 10478164998020038606868) (lf 963877533110681628) (lf 9445795936206219739228) (lf 10478164998020038606868)) (node (lf 33539064504365) (lf 900812294651707416) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 12013649934) (lf 1826911) (lf 1826911)) (node (lf 141304358985951) (lf 8781641047976964751372) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 8117450179329202356244) (lf 4630814725)) (node (lf 2751766537) (lf 878307492936286266) (lf 2751766537) (lf 2751766537)) (node (lf 1859779) (lf 1116979577059901470) (lf 1859779) (lf 1859779)) (node (lf 843817) (lf 990895278289027123) (lf 843817) (lf 843817))) (node (node (lf 85771370446980) (lf 3490133) (lf 108864268189756) (lf 85771370446980)) (node (lf 1071961176731410574) (lf 1026943869671735392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 1135009369000722476) (lf 16040714383) (lf 16040714383)) (node (lf 663601) (lf 122054918258696) (lf 663601) (lf 663601))) (node (node (lf 14429659287) (lf 95667175841838) (lf 8117450194722365145136) (lf 14429659287)) (node (lf 1466535) (lf 117657408553004) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 1026943873765376096) (lf 16711950537) (lf 16711950537)) (node (lf 16980599019) (lf 9445426597056309575692) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651824268) (lf 107213658357800) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 95509714830349899919687724) (lf 7895963154052764991516) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699579551) (lf 990890334245060628) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 96766553096206) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 8781650059574266019860) (lf 4764852231)) (node (lf 828759099802157192) (lf 954870336271843392) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027736550504384708614) (lf 1008898681950535720) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846282987) (lf 140746078945331) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 122059079008326) (lf 7600842271574514024582)) (node (lf 97318524493969) (lf 1117019164512288870) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879316) (lf 1008923970718318636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056403) (lf 7305757404690416893960) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 136349106659448) (lf 8117459212916736180292) (lf 12416393365)) (node (lf 8120705081) (lf 954865385248292922) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9372062998708729348180) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 738667310071709708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552427150) (lf 1134999474403246120) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135011022429913244) (lf 1134992876326191132) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 17248821471) (lf 11006271524) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 792711605111881742) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 84672327663636) (lf 548899)) (node (lf 125906229436579) (lf 139647305891884) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 1035937875927810076) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 14765416540) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92918464454791) (lf 3375425) (lf 8117414153830718210074) (lf 92918464454791)) (node (lf 7315234829) (lf 125357748478052) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 1135017068535447592) (lf 876635) (lf 876635)) (node (lf 110621361574202983892762670) (lf 7231763262812585050120) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190509587) (lf 3473785) (lf 792723699739787300) (lf 46731190509587)) (node (lf 33538661720085) (lf 1008892088102420508) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672326) (lf 954873084245606452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114389) (lf 8781713103371979554824) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539877081226) (lf 85771235459100) (lf 1071965570347958342) (lf 8043618172539877081226)) (node (lf 138001528627387) (lf 1117010364996714582) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 98415418146824) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 891789697402585100) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597603) (lf 3162383) (lf 7231862348601457147924) (lf 1597603)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 9150620974244193681436) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 882803944261713956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793767399556) (lf 3195211) (lf 130852890460196) (lf 7379454317793767399556)) (node (lf 7449468943) (lf 1117009268907638868) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 9298194933431208296488) (lf 5436465167) (lf 5436465167)) (node (lf 7449976881) (lf 6936669400828223897608) (lf 7449976881) (lf 7449976881))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 990882084149657636) (lf 7822122132367603810436)) (node (lf 466995) (lf 963862688898400296) (lf 466995) (lf 466995)) (node (lf 15101255881) (lf 1035937878343729216) (lf 15101255881) (lf 15101255881)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1026927927893983260) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 1144024266716463128) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 135799216144398) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824383) (lf 9445732841830971326476) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3277083) (lf 891794095449096212) (lf 13221568645)) (node (lf 97318121824421) (lf 1008908580441292858) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459221259480481796) (lf 1026930676807270430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8120999977) (lf 107764152664132) (lf 8120999977) (lf 8120999977))) (node (node (lf 1216014782356905990) (lf 3490135) (lf 129754989428796) (lf 1216014782356905990)) (node (lf 26941189365801) (lf 1117015865977405536) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 116561655005228) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 6493992579054663139336) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 107214867136570) (lf 999895880608383024) (lf 14429708439)) (node (lf 2023615) (lf 138548129792044) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 1035953272043389028) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816731) (lf 107761535320076) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 878300894658461736) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 9150341751067296202780) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 10335182874) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023611969) (lf 9530114062) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 96767358402586) (lf 11208302727)) (node (lf 7181131821) (lf 1008913531800387648) (lf 7181131821) (lf 7181131821)) (node (lf 127008023109831) (lf 1144006672784916520) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1153057309192093790) (lf 8389501029) (lf 8389501029))) (node (node (lf 97316510998665) (lf 3244397) (lf 14764703824) (lf 97316510998665)) (node (lf 97318457376912) (lf 1135043458626453624) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916741) (lf 1135030259721961516) (lf 14295916741) (lf 14295916741)) (node (lf 1728691) (lf 8117450172732132589576) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 756688309610414104) (lf 9445624786226239815748) (lf 32437673631771)) (node (lf 12953526453) (lf 1144016569598197818) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 9150621011627589025888) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 7231916387398939181068) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 98965375057964) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 9150368772665060474908) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 12013928496) (lf 7181475939) (lf 7181475939)) (node (lf 141304358772929) (lf 882783597659455502) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 90169885884436) (lf 1204357)) (node (lf 125906229436549) (lf 1026916381881040942) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 8412670146501176623132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134706081079461) (lf 16577708126) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 92919001325701) (lf 3547567) (lf 891797393983979546) (lf 92919001325701)) (node (lf 33538393350157) (lf 136352865214584) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 9150539916047970631720) (lf 1925327) (lf 1925327)) (node (lf 140203773452495) (lf 9445372551661757775880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 3219847) (lf 7231970443788607258660) (lf 46732801187861)) (node (lf 103916265447589) (lf 86871082631198) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 1135017069340753972) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 78074720927756) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069845) (lf 810733704162213916) (lf 8781713137456840015942) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 1144037460319125600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 12013633548) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 8781541968785162420236) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 7231916391796985692180) (lf 1409359877)) (node (lf 11745419399) (lf 1026919680415924276) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151792) (lf 9372080982320913285148) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846502) (lf 135800692539428) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 3342667) (lf 108863462883376) (lf 1155085)) (node (lf 105015240155279) (lf 1008923973604081750) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 864790088797028396) (lf 7449862223) (lf 7449862223)) (node (lf 8657952849) (lf 9445426594857286320136) (lf 8657952849) (lf 8657952849))) (node (node (lf 7822230220957885309060) (lf 86871083409438) (lf 1153011673150914596) (lf 7822230220957885309060)) (node (lf 417831) (lf 1134999474738790440) (lf 417831) (lf 417831)) (node (lf 14430052505) (lf 9372062987713613070400) (lf 14430052505) (lf 14430052505)) (node (lf 17249018041) (lf 8191020978444014092300) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572181645) (lf 1144000076588236828) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 9150296715071022415900) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 12013699092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 81373390077966) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 990873288056635412) (lf 11074183301)) (node (lf 97318121808009) (lf 1116999922454822970) (lf 97318121808009) (lf 97318121808009)) (node (lf 954873085387358340) (lf 9298194927933650157598) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449976939) (lf 1112519962998456388) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 3244381) (lf 13153992772) (lf 96216999387271)) (node (lf 3288719401) (lf 1144037463741677664) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 136352864600108) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8117306057544056471560) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667218452) (lf 13423370384) (lf 8707854091473201627184) (lf 1261038683667218452)) (node (lf 9076653869361316282518) (lf 1116988374764159022) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 1117019164847833190) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372081034554964132026) (lf 122055186694156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076303) (lf 109964250382376) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 810733698323677212) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 738675004706947098) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067553) (lf 130851414065166) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 10335420442) (lf 13355835527)) (node (lf 1342130966965370924) (lf 1116998270033264704) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8486466154191170060422) (lf 900822191330246696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 76974940848136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96766755192972) (lf 3285391) (lf 17180917840) (lf 96766755192972)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1117019159478976556) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 9445615746041636225032) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426366930962) (lf 109964250251288) (lf 1071964470836330564) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 117661167124566) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 9298276032309361573990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 8707655913298387664908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29140078370853) (lf 107215269134380) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 7084360458003596869660) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 12617932860) (lf 15772475619) (lf 15772475619)) (node (lf 141303956119745) (lf 9445615749340171108366) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 990869989521752078) (lf 155653)) (node (lf 88255274414894044227608610) (lf 125353654517804) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 900822190524940316) (lf 12953575583) (lf 12953575583)) (node (lf 6778806341) (lf 13289021510) (lf 6778806341) (lf 6778806341))) (node (node (lf 22541666164743) (lf 3424567) (lf 140747824168986) (lf 22541666164743)) (node (lf 3288702989) (lf 1144021520621748288) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 900825489865179176) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817700) (lf 8117197971152999383048) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10134659219) (lf 3539315) (lf 129757271130206) (lf 10134659219)) (node (lf 1482931) (lf 783712106733486108) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 9150539919346505515054) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 990866690986868744) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776339) (lf 1116976279800709144) (lf 9445723865418042146884) (lf 102815008776339)) (node (lf 16711622809) (lf 138551888052348) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1112467182413004808) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 7305793435686459179020) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335431) (lf 3326217) (lf 9932767252) (lf 1335431)) (node (lf 1026919682161262724) (lf 1144009972192886830) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664571351088) (lf 9371909845535072895004) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1062975421309026468) (lf 15972810803) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 110512261177481) (lf 3293509) (lf 103365099356196) (lf 110512261177481)) (node (lf 59927477723149) (lf 139651400097918) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 8486511172588747358248) (lf 1794187) (lf 1794187)) (node (lf 1076488969238724782) (lf 7231790284410349322248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516339626131) (lf 3506557) (lf 882795692287361060) (lf 99516339626131)) (node (lf 134702859460757) (lf 1144001176435408926) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 9150539925943575281722) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 8117206980551277395980) (lf 1040503) (lf 1040503))) (node (node (lf 51129237020685) (lf 109961632899100) (lf 1071978764487606352) (lf 51129237020685)) (node (lf 35738222026797) (lf 1135043455203901560) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 1153019920293822476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634616894) (lf 1152998479011381260) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8117414150532183326740) (lf 4630618117)) (node (lf 2751782921) (lf 1135014320561684532) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 963857187447603230) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 882808893070671932) (lf 8121016421) (lf 8121016421))) (node (node (lf 702640716170477700) (lf 3342673) (lf 130853695766576) (lf 702640716170477700)) (node (lf 855780697969049742) (lf 1117010368419266646) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 109963645501484) (lf 13893165199) (lf 13893165199)) (node (lf 8657936465) (lf 108860778528776) (lf 8657936465) (lf 8657936465))) (node (node (lf 10268893331) (lf 9664225324) (lf 9445795905419894161444) (lf 10268893331)) (node (lf 1515671) (lf 105562780467244) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 1135023667752697940) (lf 16711852233) (lf 16711852233)) (node (lf 8389615675) (lf 693631313797922828) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282651873428) (lf 1116979578335592478) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810925) (lf 7084306414808068325404) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 98416223453204) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841377) (lf 6051225688587089690638) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 8707854076080038838292) (lf 1543577607)) (node (lf 792726454291169416) (lf 109964048818240) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12027736550504854511682) (lf 109962437427240) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726115) (lf 135805524607056) (lf 15906726115) (lf 15906726115))) (node (node (lf 7600770206283894702214) (lf 3277151) (lf 140750642741316) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 1135032459752079460) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045637) (lf 1026937269984591916) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023651) (lf 8117360100739585015816) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 125353990381668) (lf 8781641074365243818044) (lf 10268893321)) (node (lf 8120639541) (lf 1135006071808557108) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 9298185950421209350228) (lf 6241869851) (lf 6241869851)) (node (lf 70926889361469) (lf 6936714439023520940044) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999886538786652302) (lf 1035935127954047016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864795044787683484) (lf 1008892084880769052) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1585337444088922192) (lf 999883785980239898) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926620958785) (lf 8191093037137563779086) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 8781641049076476379150) (lf 548871)) (node (lf 88255274414894044227608580) (lf 136352529055788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 954873082634993692) (lf 17114325179) (lf 17114325179)) (node (lf 6778560549) (lf 974928) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188972293469052934) (lf 3522875) (lf 8707601877799440515098) (lf 1188972293469052934)) (node (lf 7315234853) (lf 117661167542358) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 1026930677478359080) (lf 876623) (lf 876623)) (node (lf 8523735143) (lf 9445363544462503018504) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 3408249) (lf 140753327095916) (lf 14161240211)) (node (lf 1482805) (lf 109961632940060) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7084387492795500675124) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187076642734132) (lf 8191345235418162102280) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8043492070650799079562) (lf 1143997877564981272) (lf 990900775847329862) (lf 8043492070650799079562)) (node (lf 4228341787) (lf 1135023663994601556) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441861148) (lf 1112479277041090568) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 8707745985290935238668) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3260685) (lf 130851816718356) (lf 1597579)) (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 9371954881531346681884) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 17181335680) (lf 1892455) (lf 1892455))) (node (node (lf 7379454313395251101828) (lf 3227975) (lf 120957285662756) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 1035944471856726100) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 8486529186987256873000) (lf 5436465223) (lf 5436465223)) (node (lf 909421) (lf 84671522357256) (lf 909421) (lf 909421))) (node (node (lf 117110136316053) (lf 3408255) (lf 891802891542118436) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 864783497096069160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 9298276008120105762874) (lf 14430150857) (lf 14430150857)) (node (lf 2089207) (lf 9445372553860781031436) (lf 2089207) (lf 2089207))) (node (node (lf 86322065875085) (lf 1008892087766876188) (lf 9445804943405474496604) (lf 86322065875085)) (node (lf 33539064504349) (lf 900818891721572376) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 16577052686) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887647) (lf 9445723834631716569100) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 8191237155624174780436) (lf 9463472261)) (node (lf 3288670217) (lf 109964250529850) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 1144001175226777630) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 1112510066856788028) (lf 8121016361) (lf 8121016361))) (node (node (lf 1171471) (lf 3359063) (lf 12617121852) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1026943873429831776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 1144016568389681196) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657707057) (lf 129751499767816) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671546515) (lf 107214061830190) (lf 8191237171017337569328) (lf 10671546515)) (node (lf 1466519) (lf 123154966773804) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 1035951073020133472) (lf 15101141145) (lf 15101141145)) (node (lf 16980599003) (lf 90169349013516) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 783718703467708456) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 8264898035527627112476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194702) (lf 1112510064172433428) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 103363622961166) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3260715) (lf 9445732846229017837588) (lf 4764917767)) (node (lf 3154485283) (lf 963875882702389312) (lf 3154485283) (lf 3154485283)) (node (lf 127007486189767) (lf 1035920280117411880) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 1112518865097424988) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3359079) (lf 129755660517446) (lf 79724190736521)) (node (lf 106114751783057) (lf 1135033563021803622) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308434414017740820) (lf 1026938369496236076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 8117414143935113560072) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 136352529252472) (lf 8191246189211708604484) (lf 12416393353)) (node (lf 3825541145) (lf 1008908580776837178) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 9372081013107238862932) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 8117306059743079727116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140077751713934) (lf 1135014319756378152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671898681500) (lf 1144000075715149852) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 17248821469) (lf 12013830180) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 8117360104038119899150) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 6936669407425293664276) (lf 9518817198302440767492)) (node (lf 99517145063557) (lf 139651063988268) (lf 99517145063557) (lf 99517145063557)) (node (lf 9371810785588751483038) (lf 1117002669220626460) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497681061) (lf 16577691740) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 92919001325703) (lf 3408193) (lf 8707709964190497603610) (lf 92919001325703)) (node (lf 33538393350181) (lf 125357748936804) (lf 33538393350181) (lf 33538393350181)) (node (lf 1486246157188972610) (lf 1144024267790204968) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773485287) (lf 639585919246123016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 29139004497941) (lf 3506553) (lf 8117360116132747804708) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 1116978479159509020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 1008916279774150708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 9445804897225986129928) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 107212853051420) (lf 8191345269503022563398) (lf 1286173)) (node (lf 138001394393243) (lf 1144031962760986710) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 135798813491208) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 8117459182130410602508) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 738671708118220820) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 963869285632622644) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 9298194926834138529820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 891802890870874148) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 3244363) (lf 140748495257636) (lf 1155211)) (node (lf 91277957943850287122137102) (lf 1135023663659057236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989319) (lf 9372080988917983051816) (lf 6375989319) (lf 6375989319)) (node (lf 1056879) (lf 7231817306008113594376) (lf 1056879) (lf 1056879))) (node (node (lf 7822230220957885309074) (lf 107212585435160) (lf 999889283538616356) (lf 7822230220957885309074)) (node (lf 516153) (lf 1008898685172187176) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 1144024269400817728) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 7231790286609372577804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230797) (lf 1116978478823964700) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 6198817663272125448220) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 990869989521514510) (lf 52232909938719) (lf 52232909938719)) (node (lf 140203773386943) (lf 8781713105571002810380) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000375941) (lf 3293467) (lf 8117459186528457113620) (lf 10000375941)) (node (lf 92919941079177) (lf 1026922978950807610) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 1144024267119116318) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 991273) (lf 135802840023108) (lf 991273) (lf 991273))) (node (node (lf 1216014783430647814) (lf 3539287) (lf 130854501072956) (lf 1216014783430647814)) (node (lf 35737416622125) (lf 1135030260728823904) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 123158724870188) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 6936714436824497684488) (lf 1007699) (lf 1007699))) (node (node (lf 14429642887) (lf 105562781081664) (lf 1062946276331094064) (lf 14429642887)) (node (lf 1368215) (lf 139647641436204) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 1117018065336205412) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816699) (lf 108861046964236) (lf 17114816699) (lf 17114816699))) (node (node (lf 87421577519247) (lf 864783496760524840) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 12013748250) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658067577) (lf 120955809267726) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 103364428267546) (lf 13355786375)) (node (lf 3959808035) (lf 1026926277485690944) (lf 3959808035) (lf 3959808035)) (node (lf 8486466157489772093634) (lf 7822203205952626606120) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693613) (lf 1153052355081388083) (lf 7315693613) (lf 7315693613))) (node (node (lf 792713258540826760) (lf 3309933) (lf 14898937936) (lf 792713258540826760)) (node (lf 105564995960976) (lf 1144050654123114616) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916693) (lf 1144037459110920236) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056518695862450) (lf 8191237149027105013768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845128286226) (lf 864774700667502616) (lf 990899676335702084) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 1116998270368809024) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 9298194964217533874272) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 792710505600253964) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15235063971) (lf 107214463729708) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 9297942725255005323292) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 11812134960) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 8117450176030667472910) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 96766955749396) (lf 1335429)) (node (lf 810740302977712260) (lf 1035935128356700206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 96718788228421268288241712) (lf 9150539909450900865052) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497435301) (lf 15838576691) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 110511187370117) (lf 3178821) (lf 999883785980477466) (lf 110511187370117)) (node (lf 59926672416781) (lf 138551888011388) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695883) (lf 9298113868637915480104) (lf 1695883) (lf 1695883)) (node (lf 140203773452463) (lf 5682263782215928414216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 7305757420083579682852) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 963857191340261406) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038151) (lf 1144024268595511348) (lf 14967038151) (lf 14967038151)) (node (lf 16443547861) (lf 6493893502061884063756) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 837755301926486044) (lf 999920069864292432) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 1035953268285292644) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 16577036300) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 990868890010124300) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 7305703368091958116372) (lf 2483101701)) (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231119024) (lf 756691601769955358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108012517094375590) (lf 999889285216452644) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 147336437276676) (lf 3178833) (lf 11811815472) (lf 147336437276676)) (node (lf 131404458762415) (lf 1008923977362178134) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 109963242799148) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 90169080578056) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 107212988088350) (lf 8707854084876131860516) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 1144006673993547816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 1008922878186094676) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284664) (lf 9445399575458545303564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 1144021518205829148) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 9371657643955939688476) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 16577101844) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 666610815545278478) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 999880487445594132) (lf 13221666949)) (node (lf 101716168319113) (lf 1135009370007896122) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026930679425286276) (lf 9372080983420424912926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 108863664291910) (lf 893035) (lf 893035))) (node (node (lf 96217938927759) (lf 3277149) (lf 120959433146436) (lf 96217938927759)) (node (lf 4362477615) (lf 1035953267949748324) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 138551887888428) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267))) (node (node (lf 10330428896601853558792) (lf 116561319952468) (lf 8781641067768174051376) (lf 10330428896601853558792)) (node (lf 1515577) (lf 1144009972528431150) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1144040762612105318) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 963877533915988008) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 837755296490553372) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 846761396367941658) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658067521) (lf 140747018862606) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 120956614574106) (lf 13355901063)) (node (lf 1342130966965354530) (lf 1116999922857476160) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8486466157489704943750) (lf 7822257249148155150376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 6493884492663606050824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96766755192968) (lf 3482023) (lf 122060555403356) (lf 96766755192968)) (node (lf 434227) (lf 702645114417414168) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1135043453861691436) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 891787498379329544) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426501148690) (lf 1008889888743620632) (lf 1153029265336959044) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 123158725263456) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 9372081023002843512934) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 8781442889593360089100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 55528357437477) (lf 13423370284) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 900818891990007836) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 16577429564) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124410592) (lf 891790796914212878) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 286725) (lf 1157563659344150720) (lf 999877188910710798) (lf 286725)) (node (lf 88255274378863047984037892) (lf 125357412614188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8264979100320919928860) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 16577511494) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740061028098481635332) (lf 3522871) (lf 6936714446720102334490) (lf 9740061028098481635332)) (node (lf 7315267629) (lf 116561655455828) (lf 7315267629) (lf 7315267629)) (node (lf 110514207752328) (lf 8265006128515753967656) (lf 110514207752328) (lf 110514207752328)) (node (lf 16913375460) (lf 8190984947447971807240) (lf 16913375460) (lf 16913375460))) (node (node (lf 10403094675) (lf 3195253) (lf 130856782774366) (lf 10403094675)) (node (lf 1532083) (lf 810733704497758236) (lf 1532083) (lf 1532083)) (node (lf 134705007206597) (lf 9298194936729743179822) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 999873890375827464) (lf 7852564565) (lf 7852564565))) (node (node (lf 120407194820755) (lf 1116999920173121560) (lf 8781650085962545086532) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 139651399680126) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 9127223304) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 882782498147827724) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597575) (lf 3178765) (lf 120956211920916) (lf 1597575)) (node (lf 1026919682362613892) (lf 1144021519413788718) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115691421873) (lf 8412724189696705167388) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099004218327990436) (lf 15973376110) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 110512261243017) (lf 3342661) (lf 107763145932836) (lf 110512261243017)) (node (lf 1433647) (lf 1008922874092453972) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 9150593959243499175976) (lf 1925259) (lf 1925259)) (node (lf 1144045712696787118) (lf 666607517010395144) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108525670547) (lf 3539325) (lf 8117450188125295378468) (lf 117108525670547)) (node (lf 134702322458773) (lf 92368640770088) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 9298113878533520130106) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 8190993956846249820172) (lf 974951) (lf 974951))) (node (node (lf 51131384569877) (lf 109964250284060) (lf 9445732885811436437596) (lf 51131384569877)) (node (lf 35738222026781) (lf 1144050654458658936) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 1153057303689166860) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457101795695841518534718) (lf 8191345237617185357836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 26940786647049) (lf 1144013270727770164) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 1008893184392396830) (lf 1630403) (lf 1630403)) (node (lf 6913040425) (lf 1112496872717058108) (lf 6913040425) (lf 6913040425))) (node (node (lf 79174300680324) (lf 3391829) (lf 140749300564016) (lf 79174300680324)) (node (lf 1071961176731410598) (lf 1135024763170685014) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 1026922976333217836) (lf 16040845519) (lf 16040845519)) (node (lf 1056849) (lf 9127460872) (lf 1056849) (lf 1056849))) (node (node (lf 10671562903) (lf 13087408172) (lf 9445804912619148918820) (lf 10671562903)) (node (lf 2023609) (lf 13422952492) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 1144030867007455316) (lf 14295834777) (lf 14295834777)) (node (lf 8523833403) (lf 8117261023746805940236) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 1144001176099864606) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810909) (lf 900812294920142876) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245099679) (lf 81371847065620) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841345) (lf 693632413309550606) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 8781641052375011262484) (lf 2617319431)) (node (lf 828755251310133384) (lf 109964250579008) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027664488512300269574) (lf 954855485616783400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 130849266335795) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 13288210502) (lf 7600842263877932630150)) (node (lf 11215908654132681343016) (lf 1135032463510175844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995510293) (lf 1117009263874179116) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 8191147077034557440008) (lf 2023603) (lf 2023603))) (node (node (lf 101715094446217) (lf 125357412974692) (lf 9445795918614033694780) (lf 101715094446217)) (node (lf 4362543145) (lf 864793392700719162) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 9150621005030519259220) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 7231862344203410636812) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581552459926) (lf 1116985075893731368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671898730676) (lf 1035913683047645212) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321437) (lf 1112511164086730778) (lf 15101321437) (lf 15101321437)) (node (lf 8657838145) (lf 9445471634152094990350) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8781650056275731136526) (lf 286739)) (node (lf 99517145063587) (lf 138547794247724) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819226783) (lf 1008916278163537948) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 2023504) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1188972293469052932) (lf 3309885) (lf 7231916395095520575514) (lf 1188972293469052932)) (node (lf 4094009357) (lf 123158725222496) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 1035937876733116456) (lf 745539) (lf 745539)) (node (lf 7449927727) (lf 78074452492296) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 140753461313646) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 954848892573876252) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002017000365523092) (lf 9297996781644673400884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980582645) (lf 9445723832432693313544) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539944263818) (lf 756690508633669660) (lf 999907975236288582) (lf 8043618172539944263818)) (node (lf 94905178124558541550665754) (lf 1144030863249358932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 1112497968739041288) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 8781532961585907662860) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335443) (lf 3293453) (lf 140747421515796) (lf 1335443)) (node (lf 11342766243) (lf 109963243511860) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728441) (lf 9150611967044938924060) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 17181892736) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 122056797306916) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 1035944475614822484) (lf 3154436111) (lf 3154436111)) (node (lf 6376005711) (lf 9150611973642008690728) (lf 6376005711) (lf 6376005711)) (node (lf 8657952877) (lf 6051225685288554807304) (lf 8657952877) (lf 8657952877))) (node (node (lf 117110136348821) (lf 3441023) (lf 8117459195324550135844) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 109962438246440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 954873085050912832) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 5682263784414951669772) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186389) (lf 1008913529384468508) (lf 9445804952201567518828) (lf 103914386186389)) (node (lf 68723570860085) (lf 9150395792063801491480) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 846754799298174990) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 8707863078881247084556) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 8781532965983954173972) (lf 10000343173)) (node (lf 3825541129) (lf 954865384912748602) (lf 3825541129) (lf 3825541129)) (node (lf 1459221260487139394) (lf 9297942726354516951070) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 991333) (lf 1071960072789655603) (lf 991333) (lf 991333))) (node (node (lf 25840603750407) (lf 3408215) (lf 120958896275516) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 1035951072684589152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1135012667535654956) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 130851011411976) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 107214464483380) (lf 891809488611885104) (lf 14429642899)) (node (lf 1564839) (lf 125353990062124) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 1117015866312949856) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 96766418878476) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 878297596123529256) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 8412471988117571960860) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265145767599913156766) (lf 1112511163684077588) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083937) (lf 107761669537806) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9445795896623801139220) (lf 9597689991)) (node (lf 3959808045) (lf 963877535526600768) (lf 3959808045) (lf 3959808045)) (node (lf 127008023060679) (lf 1116985074618040360) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930565189677) (lf 1071977664975962163) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 97316511015053) (lf 3309929) (lf 130855172161606) (lf 97316511015053)) (node (lf 106114751733905) (lf 1144040762276560998) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509764628) (lf 1144031961552699436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 138551552508028) (lf 8707755023276515573828) (lf 828746454143238280)) (node (lf 8120639529) (lf 1116994971833925690) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 9150621006130030886998) (lf 14832853147) (lf 14832853147)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 1144006673658003496) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 900815593455075356) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 16577232932) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358969569) (lf 7231970431693979353102) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8117261028144852451348) (lf 1106053)) (node (lf 125906229469349) (lf 109964250431534) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 1135017067730141212) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 14898937907) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110511187370119) (lf 3440961) (lf 882790194729222170) (lf 110511187370119)) (node (lf 26941055082509) (lf 126457260564582) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 8265096200508301541416) (lf 1695939) (lf 1695939)) (node (lf 131407411994799) (lf 8117206978352254140424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 3539321) (lf 8191147092427720228900) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 1134992877669023772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 1026930678283665460) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 5460875833932270125068) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 783712106397941788) (lf 8707854103567829532742) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1117015862554853472) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766813) (lf 639588116323221516) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 8191246158425383026700) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3244303) (lf 8117306064141126238228) (lf 1089541)) (node (lf 11745419427) (lf 1008905281906409524) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 9298275991627431346204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 90165322604580) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171595) (lf 3260747) (lf 103365904662576) (lf 1171595)) (node (lf 97318524477583) (lf 1135023667417153620) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 1116988373152940076) (lf 7449731143) (lf 7449731143)) (node (lf 909393) (lf 7305604282303086018568) (lf 909393) (lf 909393))) (node (node (lf 7822230218758660702340) (lf 85771571781660) (lf 1062939679261327396) (lf 7822230218758660702340)) (node (lf 466967) (lf 1035920282936459304) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 9150593972437638709312) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 666609716033650700) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 7895918118056491204636) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 693635709898276884) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 9445795892225754628108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3326235) (lf 8191246162823429537812) (lf 11074117765)) (node (lf 97318121824393) (lf 1026927929907249210) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 9298113863140357341214) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843396968488) (lf 1112511166905303108) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1216014783430770703) (lf 3178845) (lf 140750105870396) (lf 1216014783430770703)) (node (lf 3288719405) (lf 1135030264486920288) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 125357748158508) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 7231862342004387381256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 107215269789760) (lf 1071953475720052784) (lf 7895918115861830975622)) (node (lf 2023591) (lf 109962840899630) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 1135032463845720164) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250171) (lf 9395896332) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076311) (lf 878307491728326696) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665309) (lf 9371702679952213475356) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 10335739930) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 122055320911886) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 107762474844186) (lf 10134610055)) (node (lf 1342104577880981538) (lf 1026927930309902400) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7896134315035445444742) (lf 9297942731852075089960) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 1153057310265835630) (lf 8389500973) (lf 8389500973))) (node (node (lf 79724123619464) (lf 3342701) (lf 15838576720) (lf 79724123619464)) (node (lf 864788446912512144) (lf 1144050657881211000) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121510330785989) (lf 1117018059967332396) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033204142098) (lf 878307490654584856) (lf 999906875724660804) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 1144019868133081152) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 9372063005305799114848) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 8117360102938608271372) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1017911383462019235) (lf 102263909990444) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9371729701549977747484) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 16577331248) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751809) (lf 8191237152325639897102) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 103364025614356) (lf 1597573)) (node (lf 1026919682362613922) (lf 1116988374428614702) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 11806492703664705601592) (lf 9298113862040845713436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705543946405) (lf 15839158380) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 110512261111941) (lf 3195205) (lf 1062934181703188506) (lf 110512261111941)) (node (lf 33538124849165) (lf 138551888470140) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794243) (lf 9371900844932887904296) (lf 1794243) (lf 1794243)) (node (lf 140203773255855) (lf 81372987424776) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 8117414159328276348964) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 1008893187614048286) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 9298023806540972556346) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 6936615359831718608908) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 878304192388087836) (lf 1071977664975962192) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 1117018061578109028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 98415686582284) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 999876089399083020) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 792714903646765076) (lf 4630585349)) (node (lf 15503515783) (lf 1116991672963498036) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620096901296) (lf 900812295054360606) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108016365720617126) (lf 1071946878650048548) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 147337511018500) (lf 3211601) (lf 120958090969136) (lf 147337511018500)) (node (lf 131403519221903) (lf 1026938372113596502) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1135006070465789996) (lf 7449731087) (lf 7449731087)) (node (lf 1056877) (lf 96766150443016) (lf 1056877) (lf 1056877))) (node (node (lf 2080579607) (lf 92368641548328) (lf 8781641061171104284708) (lf 2080579607)) (node (lf 1515699) (lf 95667175669804) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 1026937276695609428) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 84671790792716) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 864777999202385950) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 756690502258327580) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195679) (lf 1112492471986126868) (lf 123710025195679) (lf 123710025195679)) (node (lf 2105473) (lf 8117234003248553295886) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 1062930883168305172) (lf 13221798021)) (node (lf 101716705222793) (lf 1135014320964337722) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 810740295393443880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909419) (lf 135802974240838) (lf 909419) (lf 909419))) (node (node (lf 113810124972175) (lf 3342685) (lf 122058944790596) (lf 113810124972175)) (node (lf 35737416605737) (lf 1035953271707844708) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 139651399532588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 8707601867903835865096) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218440) (lf 117660831580246) (lf 7305793462074738245692) (lf 1261038683667218440)) (node (lf 4362543157) (lf 837768496401563700) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 1135043458961997944) (lf 6376104027) (lf 6376104027)) (node (lf 70926889607261) (lf 130851279847436) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 122606218043535) (lf 1008898684836642856) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 864776894657429532) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 891797393312735258) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889394241) (lf 6936714440123032567822) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 122056126218266) (lf 13356032135)) (node (lf 1342130966965370914) (lf 1135012668542779456) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512069) (lf 8486340035802906968104) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 7231754255613330292744) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 96766755176584) (lf 3359091) (lf 129757136912476) (lf 96766755176584)) (node (lf 483379) (lf 711654512695427100) (lf 483379) (lf 483379)) (node (lf 14832803989) (lf 1144050653250650156) (lf 14832803989) (lf 14832803989)) (node (lf 8121131061) (lf 8117459179931387346952) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421711769747) (lf 1008913529116033048) (lf 8191345268403510935620) (lf 87421711769747)) (node (lf 16711688377) (lf 125357748519012) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 9372081032898448162936) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 7231970430594467725324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894308389) (lf 116561319460908) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 8264952078723155656732) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 13154803780) (lf 15772442787) (lf 15772442787)) (node (lf 1157564759124410560) (lf 8117459183229922230286) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 1152999578523009038) (lf 155655)) (node (lf 88255274414891845003001860) (lf 126456924258348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 655411) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188963496369373188) (lf 3359035) (lf 7231862351899992031258) (lf 1188963496369373188)) (node (lf 4094009381) (lf 116561655914580) (lf 4094009381) (lf 4094009381)) (node (lf 647235) (lf 954873083440300072) (lf 647235) (lf 647235)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3252619) (lf 140752387571806) (lf 14161191059)) (node (lf 1466531) (lf 837755302262030364) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 9298276001523035996206) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 1062924286098538504) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073901723) (lf 1134990678310223896) (lf 9445732872617296904260) (lf 120409073901723)) (node (lf 1531963) (lf 1008922874427998292) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 12013600776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224522429) (lf 8117450174931155845132) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204363) (lf 3195149) (lf 122055723565076) (lf 1204363)) (node (lf 1368103) (lf 878304193998700596) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 9150593952646429409308) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074083391570215076) (lf 16577839214) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6198790635083801870468) (lf 3162439) (lf 108862657576996) (lf 6198790635083801870468)) (node (lf 3288719375) (lf 1008922877850550356) (lf 3288719375) (lf 3288719375)) (node (lf 1053962173398139018) (lf 9298167911833444024360) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1144045712428351662) (lf 8191020976244990836744) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516339658901) (lf 3359103) (lf 8191237164420267802660) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 783718703803252776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 8486511182484352008250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 8707502790911056789516) (lf 974935) (lf 974935))) (node (node (lf 51131384569869) (lf 954870333855924252) (lf 8781713149551467921500) (lf 51131384569869)) (node (lf 68723839311931) (lf 900805697581842456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 9529876494) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358985967) (lf 8707854071681992327180) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 882786896194338836) (lf 4630683653)) (node (lf 3288670245) (lf 864793392365174842) (lf 3288670245) (lf 3288670245)) (node (lf 1728707) (lf 1026907583170314270) (lf 1728707) (lf 1728707)) (node (lf 991335) (lf 891816085010481203) (lf 991335) (lf 991335))) (node (node (lf 85771571798154) (lf 3424597) (lf 107764756545596) (lf 85771571798154)) (node (lf 1071953480082833550) (lf 1135024766928781398) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 1116994970222805036) (lf 14966972559) (lf 14966972559)) (node (lf 1056817) (lf 120955406614536) (lf 1056817) (lf 1056817))) (node (node (lf 10268893319) (lf 95667176431662) (lf 882802289357127728) (lf 10268893319)) (node (lf 1564851) (lf 116557896908844) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 1144031966519083094) (lf 16711852185) (lf 16711852185)) (node (lf 17114833147) (lf 8707556834106585333772) (lf 17114833147) (lf 17114833147))) (node (node (lf 8117414155484147122316) (lf 92368305225768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 7822176177757792567324) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612319) (lf 135799618797588) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658083961) (lf 90169483231246) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 9445723839029763080212) (lf 4764803079)) (node (lf 828759099802173576) (lf 954868683447631936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027736546106338197510) (lf 963862685005742120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 135805658841168) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574581174410) (lf 3490145) (lf 120959567364166) (lf 7600842271574581174410)) (node (lf 106114751783081) (lf 1144039659006836836) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879364) (lf 1135023662652096556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 7231970428395444469768) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 126456924602470) (lf 891820483728162884) (lf 10268876937)) (node (lf 4362543129) (lf 109963646206010) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 9298276022413756923988) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 7305649320498383061004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581552459918) (lf 1116999921246863400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1135012671898730652) (lf 1116978477548273692) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345490653) (lf 1071941381091909658) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002361) (lf 7231916388498450808846) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 8781713106670514438158) (lf 548883)) (node (lf 125905424130211) (lf 138551552344108) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325167) (lf 1026930676673052700) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 14764703795) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 84122371432583) (lf 3350935) (lf 792718202181648410) (lf 84122371432583)) (node (lf 7315365933) (lf 123158725681248) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 1117002670025932840) (lf 876611) (lf 876611)) (node (lf 8523735087) (lf 6051171642093026263048) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 3449251) (lf 7231916400593078714404) (lf 1220629)) (node (lf 33538930286613) (lf 963856091828633628) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 9298023803242437673012) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 9445732839631948070920) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 878294296783290396) (lf 1062958370958999622) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 1008923973939626070) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 74772159815688) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104127525053) (lf 9445615748240659480588) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597587) (lf 3326221) (lf 6493992585651732906004) (lf 1597587)) (node (lf 11745435815) (lf 109964250480692) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 9298185919634883772444) (lf 141300197728433) (lf 141300197728433)) (node (lf 108203214782563297027211302) (lf 1112485875990003748) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7379454317793767399558) (lf 3162443) (lf 129753378816036) (lf 7379454317793767399558)) (node (lf 4228243471) (lf 1117009265149542484) (lf 4228243471) (lf 4228243471)) (node (lf 7449747535) (lf 9150620980841263448104) (lf 7449747535) (lf 7449747535)) (node (lf 7449976913) (lf 6493947543058389352456) (lf 7449976913) (lf 7449976913))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 8781541981979301953572) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 954855489643642920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 1008916280579457088) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 81373255860236) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230805) (lf 1026906486276390940) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 1008916277895102488) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 78070694699022) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204578824415) (lf 8781650055176219508748) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074084997) (lf 3244315) (lf 9445615752638705991700) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 954870335869190202) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459212463387459588) (lf 900822190659158046) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 827433) (lf 1112497972765573188) (lf 827433) (lf 827433))) (node (node (lf 1215997190170861574) (lf 3424599) (lf 122058407919676) (lf 1215997190170861574)) (node (lf 1450033) (lf 1117015862219309152) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1144019866924613676) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 140746616209416) (lf 958563) (lf 958563))) (node (node (lf 10671546503) (lf 102264246198330) (lf 990888681219424304) (lf 10671546503)) (node (lf 1564823) (lf 136349106503724) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 1144037464077221984) (lf 16711753881) (lf 16711753881)) (node (lf 17114816747) (lf 103363488743436) (lf 17114816747) (lf 17114816747))) (node (node (lf 52231030431771) (lf 810740301231980584) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557187765) (lf 8486258964412544385052) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 1071938082557026324) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658083905) (lf 108861181181966) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 90170288537626) (lf 10134560903)) (node (lf 7181033517) (lf 1008911878976176192) (lf 7181033517) (lf 7181033517)) (node (lf 127007083520135) (lf 1134999473395957800) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792478765) (lf 1112519964743286878) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316511015049) (lf 3178861) (lf 140750776959046) (lf 97316511015049)) (node (lf 105564995961000) (lf 1135043454868357240) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832804051) (lf 1026943867054456876) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 882780299124572168) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 139651064135806) (lf 8781541999571487998020) (lf 1269787)) (node (lf 8120639513) (lf 1135009370343440442) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 9298185957018279116896) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 9445471633052583362572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 303139) (lf 95666840125484) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 8486285986010308657180) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 11811577904) (lf 1859683) (lf 1859683)) (node (lf 141304358969537) (lf 8117414147233648443406) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 9445426601454356086804) (lf 1138821)) (node (lf 125905424130181) (lf 954858787842981934) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 1144024266984898588) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079493) (lf 14899634270) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 84122371432581) (lf 3522881) (lf 9445615755937240875034) (lf 84122371432581)) (node (lf 59926672416805) (lf 136352864755832) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 8486457129393218813992) (lf 1794255) (lf 1794255)) (node (lf 140203773485231) (lf 8781289765007005958152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 3187075) (lf 8707655926492527198244) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 756691608480841758) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038163) (lf 1035937877538422836) (lf 14967038163) (lf 14967038163)) (node (lf 16980549845) (lf 5682236762817187397644) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 878297595318222876) (lf 8781641079862801956934) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1135030261064368224) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 639588120886624268) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 8707754992490189996044) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3260687) (lf 8707601874500905631764) (lf 872488965)) (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 1153027620231151800) (lf 9372062967922403770396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846534) (lf 98417297195044) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1269899) (lf 3293515) (lf 107763951239216) (lf 1269899)) (node (lf 131403519221927) (lf 1144030862913814612) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 837768490630152236) (lf 5302181903) (lf 5302181903)) (node (lf 909361) (lf 693629114774667272) (lf 909361) (lf 909361))) (node (node (lf 7822230220957683957892) (lf 107212853870620) (lf 1071946878650286116) (lf 7822230220957683957892)) (node (lf 516147) (lf 1116985076229275688) (lf 516147) (lf 516147)) (node (lf 16711868617) (lf 9371954901322555981888) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 8117234002149041668108) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386137229) (lf 1135014318951071772) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 8264852999531353325596) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 9932529684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106302) (lf 9445804899425009385484) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 8781541973183208931348) (lf 13221601413)) (node (lf 101716705222821) (lf 1116994971498381370) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276696404162) (lf 9150620975343705309214) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 1062957276212330564) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105864873598982) (lf 3195229) (lf 108864805060676) (lf 9961593105864873598982)) (node (lf 35737416622121) (lf 1144037459983581280) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 126457259802668) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 738665111048454152) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 13422952587) (lf 8191345257408394657840) (lf 1253401)) (node (lf 2023575) (lf 1008901983707070510) (lf 2023575) (lf 2023575)) (node (lf 1117015867253129368) (lf 1144039663100477540) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 120955675049996) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031887) (lf 109962438205480) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 783712100156801052) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 16577151002) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 129751902421006) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 108861986488346) (lf 11208351879)) (node (lf 1342130966160048162) (lf 1035935129564659776) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486430125394151096454) (lf 900818892795314216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792429613) (lf 5460866824533992112136) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 792713258540826760) (lf 3211631) (lf 15972810832) (lf 792713258540826760)) (node (lf 105564995911824) (lf 1144052853146370172) (lf 105564995911824) (lf 105564995911824)) (node (lf 117112149942421) (lf 1135032458745249836) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 8781532959386884407304) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501156891) (lf 109961364463640) (lf 1062957271447371844) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 116561655496788) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 9150621013826612281444) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 8191147079233580695564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1351717) (lf 107214866432044) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 6862999529118679597084) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 12616958003) (lf 15369789603) (lf 15369789603)) (node (lf 141304224555201) (lf 8781532962685419290638) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 107762072190996) (lf 1138823)) (node (lf 1026913085091496068) (lf 1116999921649516590) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11806492703664705601584) (lf 8265105201110486532124) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1099008066820260036) (lf 15838666860) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 92919001391241) (lf 3227973) (lf 9445795899922336022554) (lf 92919001391241)) (node (lf 59927477723173) (lf 139651399639166) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925315) (lf 8486466136592473571368) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983758) (lf 6493920521460625080328) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371656237060) (lf 3416479) (lf 8707709969688055742500) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 1116979578671136798) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 1008916280176803898) (lf 14430036119) (lf 14430036119)) (node (lf 16443416757) (lf 7231763265011608305676) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569883) (lf 864776899690758172) (lf 1153042459476590672) (lf 51131384569883)) (node (lf 1548349) (lf 1117019161089736806) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 1112510063635562508) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023726687) (lf 1062926485121794060) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 8781442893991406600212) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 8486258965512056012830) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 846773490995847216) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 147337511141389) (lf 3244369) (lf 122057602613296) (lf 147337511141389)) (node (lf 131403384938639) (lf 1035945575126450262) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 1144013269854748716) (lf 14966972615) (lf 14966972615)) (node (lf 893009) (lf 103363220307976) (lf 893009) (lf 893009))) (node (node (lf 5838675991) (lf 107213659177000) (lf 9445723847825856102436) (lf 5838675991)) (node (lf 1564857) (lf 98965710602284) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 1035944475950366804) (lf 16711950549) (lf 16711950549)) (node (lf 8523849851) (lf 6936669403027247153164) (lf 8523849851) (lf 8523849851))) (node (node (lf 846763051944411276) (lf 1026907585788018718) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311901) (lf 6420223628153316507676) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025097375) (lf 891794094777851924) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023841401) (lf 8191020979543525720078) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1071938082557263892) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1144016569262653498) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276495052932) (lf 837761893560320040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007723) (lf 1112510067527876678) (lf 1007723) (lf 1007723))) (node (node (lf 113811198828687) (lf 3162463) (lf 129755526299716) (lf 113811198828687)) (node (lf 3288703017) (lf 1117018061242564708) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 963886874261880876) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 7231916385199915925512) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 123154967126112) (lf 8117450201319434911804) (lf 84122774184073)) (node (lf 3825639465) (lf 109963243552820) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 1144052857240010876) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492573) (lf 140746884644876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1026913083346157608) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 109961632120860) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 84667764465690) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034785) (lf 7231862345302922264590) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 129752707727386) (lf 7305658333200028598407)) (node (lf 3288703013) (lf 1135014321366990912) (lf 3288703013) (lf 3288703013)) (node (lf 110514274869385) (lf 9150422822457658785832) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906717924) (lf 7305541231908302716936) (lf 15906717924) (lf 15906717924))) (node (node (lf 1204243) (lf 3391859) (lf 130856648556636) (lf 1204243)) (node (lf 417827) (lf 756690508969213980) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 1144052852273938476) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 8191246156226359771144) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 1026904287253135384) (lf 8707854102468317904964) (lf 102815008792731)) (node (lf 12416524441) (lf 126457260146790) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 135805658841139) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 7305757406889440149516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 55528894341157) (lf 123154631229484) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 9297969746852769595420) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 16577495108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171569856) (lf 8191246159524894654478) (lf 9482770506747171569856) (lf 9482770506747171569856)))))))
set_option maxRecDepth 524288 in
private def p39381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2e394871306ee1cea0a1c72913ca0e2c39d870f028615243278a90828700a418580170e520e2c39d870f04421c4438686f513ca25dc3ae81430fb22aca0a1c9e512ee1ca41c5873b0dea1c3c386871100520c2c00b82210eba18f4251859f0db20d7c2878027130e2b8c3e18ae7080a1ee40a1813512fe27c44bd49878946167c2878729130e153c54d87c3153e1014511498783fa0d7c1858027002e04d44bd87d9130d25ee17d8727027e045c18b903510ee176c40d8ac48ebb128c2cf802b002e117c1af830b05f61c9c0138aa515922b4c26681fd151a153c09a897b022e0c5c81a903110ee1d7430188fc8c7b0d7c17d863d14662a945648ad303fa0ee418988791026210c546854f246204fc523c11702b128ce31e835f0fba28cc57181fd148e48c42a78a9a948f0bec09f811724aa0c5a4c5c91f108518f6251859f002e0c2c0138a6714de29cc53e81fd0afe298c2a781352462045c81a438b93ca0c2c4bb87270a1e1ca4251849b016e02d40138017067a0cfc1a1837d0e6e0e0c54285490a8604d431e898b14ce29bc4b98709022e04fc5288a4723ba2a045268a670e1229bc25180b70b3e29f42bf9015071629aa8eec72707f229aa528c0b7073a1d343a98a7d0f862a024c5c50f0056009c25184dd06860cfc19e8727131604fc3f28aa50e12045c92086e723ba29443a6923715a61f1456b51dd8e121c9c8ee5241816e0e7452891dd87de29aa47ec81b11fa1b52562c8cb2381262e251849b016e02d44c5463d92ee143c01584a3150a150c2a4838306fa0d0c19f89e506be1ca424d80b7016a007c562847b23ba18f44c5d23112f61f444c58a4d8e8e49043dc463d86820cfc19e835f05f61c9c05b813f24b22a9431e8a330fa2057455b88410e8e206c1ce8881149a0fbc19d5259827e0bec39380b7099a1c2408b815b1082210c40d8813119621e446291c1062a13a41cf83a10bb6488c52851dd8e4e299c5378973099a1c2408b813f02b62104421881b1026232c46291c10bb613a2562ca850a8615241c1873706fa0d044f2835f06160bec4bb8729158a4774533897314e61c2408b813f03fa056c18b92519512210a8eec7e50c9e2b22562c029002e2ae42f9847d24a12ae62f9863a950b007c00b8383015a2a12555c8931513247c43c4a178ea61ee231ec22b04522aac50b863d0d361f3c55b4a85a48e255a535c35f05f6092412191dd062d25de4bb8533151125de39489770e760df4542853714d52a164bb8a8d0e521cec1be87e514c523ae49488ea94672acc3ee8a6692ef1c4c4bb8a330a6e28b24bbc0290e26005c38782210e221c344f284a3004e2ae429b85330a76167c09a8a8d150a25dc0fe8a9092ef25dc08b90350afe2a6a55cc70d158a2a243ec8ab8951315245444a6b94d61f9455c5257862a495643c881310860562928c21b0c49279692889e4a3b7056419d91db1081494e422890f1129494600f801724a227742a68549127a02b492352518e521f943ec89d313d20df4927c70d0e75297e20287471447050c3dc4a11944628441368a5ea49b0f7c0e2524b8dd60d62924c7470de5491e05a80b301e9050e251849b016e02d40158029003e005c2e6814303c1491607a8968a4871c74196524183c2173291fca790fca2b3a91ecf2f247706748124847902e211a91ccaef244a295a91bc3050e561d4c37949f193e207ec0fc8a3893e3280c0fe89f0a46b0c0c194432d86060cb2919c029002e087a918c97b130e1f744b9522f82ce02b27bcc28905163de288bd11705223d82916c0b5016603e2915c92911950b263a387b6858f0b1c1a682c8a45307c411f483f91f220fa913c56d03151e6e18283970dc20d62193c303064d1e5e3cd86d90f2d4896182874d0735488e18283948c531c5c3cc46238e5a08dc2fd8638887b188c36d8628887310f419f8438a4430cfc1a68264a43f1c6c30f521d8fe210143dc521b86fe099a90cc0b300a6030a90bc43108520d62476c51b08e9204640888eca42b02cc02a80c491e323c444fc907113d484e02981b90185484602b845a90e70acc19d8873121e220a23bc44508ed483e0598057018909a6119863c84c7098c1a08268828705140a185cd094600ca906c0b501c9482e11d85f30c71482605a80e301ca02ac0548151081a0dfc8df5207922e2192902c1930b49480e21f8607007a1142406c0bd1052203444f8450a4030dc421b51ff905647f647c88daa3f710fc3078450a3f310fc307804908a147de38a86f2a3eb00ec124808890db204443651f38cc2129a8f8c049087e114410491ef9146217e472885ea3db15bc37948679232219a8f5c0d32393472443351e98ae6129a8e3c041238e02f28f3c0670111479632e82a904ed478e02482470c1608128f0c37b087523fe28986d5119a247c47f48a7922e229a8efc85b1232207a8eec33b10ee476e4948880a3b3096405551d790ca245c41251d580d2034a8e9c0d3091609da8e8c825239f245c41851cd922e212a8e5c84d2393246441951c7840a4716414885d920e21728e1c57f0e021da2473c8e911cd47062668512a37f1cb41198358a37b102c3a98398a377132407451b9841e085c01951b787e610828dac72b0d3608ec31f4caf8c82193c65751b3846618e28d8c07b08f546be1ae83a108352eb61ae83671759) (ReplayFast.packedGroup 6 0xa4111837923ba098417688cb24631ca492748cb919625a28eec4a509360d341aa822f04661a8c1648911249e2b3e57987cd159d410e28d85cca06b13bc3794971828625c4562c729156f0e049274a8d8f721ed4537c40f0d45204e409923e92e3050c5378acf0f9a25c45794a6f828624443f087df14de0de4202843693d30d3419f826692e348fc1bc8405086a0bb44b4473b8e520e0439d48fb8e521cea465c7df12bd21fe09585a08cef2b14465414382861f7c4f4887f12e2050c33b88fb110214e45464677828621fc33b4a45948a046455b4a5f834a3d12514c029002e087c1964a239452288a43fc97110fe050a4ebc40b14bd21fe2a5865313ad206640c887e862b0bec18a47b58e561d1c3da5013923e2312533c5a51453043c05b80b31451271656b89c4948321e40ad49ed827a05724e9c59b13a5279618183dd06e21c641954971a06a25c24e9c0b7016649324b8c97102861f1c4f649bd8e5a2ae24bbc0b70166009c00b8131026a0f840e24973804e005c09880b7016a078c4cf8a6712e6273c4de497192ee050c01380170e5627a43a389710bca166c2cb8aa5243a04c480987e1133e299c4b989cf822a2b5a4b8c14313d202dc05987e1206a25c44e984051482279421b81c506e2273a520c971004e005c1ef83dd148140d63298142946702dc05981c11466267a809c7e113792b5e05b80b51f72409c0e6901095a703d40e08934958b24a448449e982861f4c32989e8954b02dc05a85c103c5297e05b83050ea60e72520c12f139f273c4c681131445283644a890d921e24324bbc1430fbe25da4ffc69b0599279601380170e8e1e5438b87190269277638a879492ef194c4ee49118fbe23ee3e38ad690f3211c489432f86060cba431c0b7060a25da422c86311f6244240bc30306e20caa40ad01103364072409c7df0cef1f8453745999512242a1b2c9ff0faa28320a1c0b7016600a400b89e502860d9451e82fb06be21142bd8a5f10261664567881709fa167427c81bf15de0e7c38187dd14f20f44504821b14ae07e43a1831310f62054490876d0cd619dc21e8ade902f260c51e8029004e005c5578135022e282410d81f9203116664c18a3d05f602dc05a80b3004e005c2f2859b0b32078c5778aaf026a270c3818117037e04f41cf8315158a21e2409c8451026050c25188171482167a40bc54b152d204e4f2814306ca28f44228a5f06be0bec2ce8aaf0e12205c1cf83df07b229e452b8a0907de07e416e831310f2204c449841894fb10440f0481782860d9451e80b7244a295c40b83a91411205e0a180b714be27941b28a3d108a02cc0df810f0b3a2abc384857b06be0bec18a887d102e232427484cd158214e454b4a5f908a0d9452f8027002e29ae27e813683cf100c0f041e383c60d3c0f34a5f828626cc4228365147a128c05b80b314be3cbc808819b203a29f453585a494fb28f44d98a5f016e40440598f2f033640742518a970a7a168c3c786bd2051297e08c8113155e260c520c545152d21160a180b70166211451ac1c1136628ce5118a299452068c516c1991e79288e05b80b3146521160a18845152d22063958a5e908b043c42289e502860d9451e835f05f602dc0598027002e15142958983025e2b040e2813f073e22041ef8aef0e06495a440c53d247d21164f2814306ca28f41af80b70166009c00b8aaf108a22045778a23026a04dc2a581c507be48fa511c0b7016607044d98119146a28b2440ca3d155e1c2417d80b70166009c00b8881038207140878135073e152c29c8315159e2b0443e857f099a205c46484e891032abc51e8027002e26cc09b81190b0a28b2422c143152d206e4d98a3d016e206c1e283ab2471206e4d98a3d016e02cc0138017130604bc0898f310ebb404c0ce904286cb29f40a18a4113662a5c3ae89e5016e02cc0df8a23073e0f541ed854b0a62282452b8a7913062b0416e82fd06ca0fbc393813f0832224444a881b102a2204422833b0486057253ec143148226cc54b875d155e279405a80b3021e049c4c1836b14fa15ec0dd8aa50a62166c5608aef099a04fc38084e9118a2b16409884302b602049224aa5894602dc2cf922514ae48fc56784a3093602dc1b88437080a100c57985d1138616c4867838920f929f64f28143148226cc0938983152e1d7453e8aae95371c643ca4a858e321d1c3ca4a7d86d602dc05981c5073e0f841ea83db14122bbc52b8a7905ba0fbc3ee8acf0a6217b456085a90e4e04fc8e08a4d91a6106444bc819112d29060a18a970eba2abc4f284a3016e02cc01380170326290409881670a962b3c2d0858120f63d5c0cd8ec7219a092418f90aa9483064c0a18a970eba2abc25180b3148216842d2854b130604545268f2f03364074535c78f141229461489028949b02dc8084a4182862a5c3ae8aaf146a28a2516c0b7016628b251ac0b701661604567854b13060454519d23d202128b691e9014945302dc0598f57204a065483d4a23894602dc05981c1037e0f842cf49f18be6187a4c3d25302b925ee487884492ef0ffc1ca475d8eba050c29e8a968ebb050c567871f06061f643e6923f15de2bcc1b883dd0e8e0cac27e87948287050c3ae838b146a1ca44bb873b06fa1f9451449778e1a1f64520475d87161524516463d8e521c3c55c83410e75)) (q (ReplayFast.packedGroup 6 0x4bb622092e985224ab2037c06f25d14bae14880bca5d301c41ac52e785220302411c88f104502c641380ba815f02bc00a80b0a5cb1c543c952e3888613e402e8458a5c3019c93742258bd2200a10ec22500360872072c0b500ee0afc07252df83a60d6296ec5690de54b6e017810b25394b660e28b00a5af3d540cd9078910b0cec44c8884909b246442652d5a1e2067c83c52d3805a04d2968cf4f259f43340ce9072a59b207c413c919104d4b2e22384a6a593110c02e845aa58f00dc95a5279816e49e28dec30523794b165388a830f9229ea243c0470912121c272858d089e236e46d88f911414b0e03f8032a5471d443dc4865a5462192960c06d009a029a95fc7ad05821a921ccc30508120e6295ed2bd034e067c79e52bd9eae066c83d52bb860a0e6295cc30b02694ade26886f2948b179452252b58496479a959c179001a09ea958c0530356041409b52af828a10340f052ad8086181c40652ab91ae22f2046c4df0b49022e046800101154aa6221859f0a0a13d494e52a7823a20f6483883ca54b04040bc484b90964a8e48b889a919f243c4674397860a0e5a950c06d01d64832940c7ab25014a7e2f585a2a53b129c94dc6690cce1bca94cc0150046087a94bc44300a2120c22d498b863a0d62462c98b11894a5601784a6a527055c09847998db61b9c3cc52918f561a92947c74d072d4a36253928b88921bca944c5db0b154a1e18e8134905f223c4175285833602fa941c4f90b41235e48c88d6a50317a42e8527f80da03f293ec0b300da03ac071527b816e04149135279820a15cc0c55277806e02f293ac72f0e561752939c72f0e56172a938c3490dde18e254bc195152d298e0ca8a62a4df00dc044526d82620f6c09a485191f22142935c51b0b951dd63ba87810de549a6039847f08ed499e16186a8a4cb1404098526386120c1c01952619186237426584890b1128f60218a3ca4bf009c00c80c8a4bb016c283845891e7239447945d380ba11722e7c5d3092e173a92dc4990942173250bc72b0816285a3dcc72b0f714966028848308b9495e1c08266a4ab1cfc39187c10d1e1e82929c303024e0dd4195524f816e0e561828394a49b07bc8e35245810e20c64188917103949067a6819d217948fe417865b111e22e645c8492a473227445e521d8086477605e8af389962a96417888f11850e56204839494f3101421a494f817a20a44a3c0891043241c4104939894a126c05a894f245a24e44a382c7080228ce161823b0d3d251e05a8fc9094a126c3528af29273275c2028aa5128e24e24a7c0b5016603e405a8fc9016e41c451981cd217e079c4eb8405128f02dc83880b31e9a00a400b80b5129e0e240b890b5126a0f6c4a0826d0512251c8509239043528ce05a8fc9016e24e40f18a791466079c3d58af3928e0ac486147918f7a1e4256bc0b7016a100c0a881e083cf128c05b849b016a17442e5851d03cd2b3e29a85d4871b0bf40b8838c95830bf41c64ab986860cfc0f04a79816e02d453c49279252249a555caab08352ade2b281cd02e92a5e0808174951b28d405e4a819066227648c889c946702dc05a8a3294f3100c21d834303c1298e08080bb14af05d4526d1cd104928f651e80ba948b13f42d04a3d889e28d6417888f114928ce20682c306a6078250ec8ab120e20d2508c8df122e22ea4e9c291096e01a405f89cfa3a203424e2c08102b9270e0b380a890f7243c43d4995822e0c52443c929110d260e10a83e292e702dc4b8c3d72449232e4ca899b04da2642440c19d1d550b4e1698946903708cc31d47919102050c252849b016a00ac013801f002e232c4e989730a7e1c5c2a085970a7a14a423a879112e21e5c4c1812f103626e6200923893070ca433f481b816e48944e9859713ca206c3e38a1092e3274c4b88027002e0f740978a228f231cac3a384050f2248e4164867f0d4608cc55c49738286232c1bc888113a6009c00b89730e561d1c202921d0bca10dc21d83dd05da04dc4bbca23126925ce0a188cb1102274c05b8027002e2b144b983dd13ca4894098854b08720b9c50887c7152d25ce4e98971016e02d40138017026e25cc2f281e312ee1f1c52289c492ef02dc05a81e3155e28f44e1811915ad25ce013801713a604dc511897193661f1c4dc43298e2a0de418183dd042a0ca2465c8cb1102050c5628a790f8e2a044b887150c9a29ca4b8ca630a7a152c4b885e512ee28ca4b8c53d0056009c251853109ba152c3a3872b094a1ee44b883470de617cc567859b12e5232e4408143094600ac01387e111961cac3a389d7156e295c1f78a8d0a7a152c2988aaf13062b0426e8367027e1c9c2668a350f7225c41a68411081e270c50e89cf05b61b6c38c863b147a11841d08a4d0a2928d605b80b30bca25dc51a49cf8e562adc4c18aaf0e8e129401380170f7225c41a386f30be62b3c2cd89b30262273a567c7470cfe1e42546c72b156e2a5a4b8c7470e56129424d8a8c9223044c92a831491971f3c3f08143158a2bca440c14311022b14409488182860de4465871511f625c41ef91dd1102244456748818e2a0f741ef84a5093602d40158027003e005c3958747080a1ee416492390d4608cc2f98ab911da146c23e88810c3e04bc3c78a22a47308bc17382c2a3bb26ac3ef89b2919725c40a1801707ba) (q (ReplayFast.packedGroup 6 0x4fde38e832ea7eb04040ca8ab6a7e71e0c34053f188ce0a9431586a2a7df0a24998c65d03de4cc29f6d2dd0de6199425348e1915e23829f5c443094d4fa632e88aea7874f0c9635375896a4dd29f3c9bd0d454f9628c84dca4cb016c93253bb89764eea9f1c10709b94f86016821ea593186c96452efa5de0caa50ec4b70c5a0ac409cc467143a4752099c139003204ca9efd27727bb4b3493753db9066209c9ecc28301794f5e00491c6a7ab00dc124937b260649ba9e4c6190c264f229e9c6110c2e115496e85a527a319ec25353cf8aea1bca9e1c81f104e4f0a9e6c67d25971e243bb92dd25961bca9e5c059043e00b409853c9a5ba168c2d0877720694f1e2038898a78b4f0496353c3850649da9ded3bd01754f069669276a77f068c2728a3ca6f34de493b53bd9052208404353bb839a034297bc05d0c364bda9dcc4c924f916de47085b6a76f116c22c84a70c22185c26985710de54dae028936aa76b1e0c33e4919905a209443691cf12314ece23f861b24b14ec6272844ea75f245c9d6c833104e02fa9d5c807274d4ea690393a7904a03029d2c05d0c36117a9d1d38908ad4e8640288030e8e1eea9cfc40b0ea61eea9ced38f08a14e6e2f98638a7331f9c3ca528f897a4a3a98ac4b526294e5e24c867ea72b140422f53938cc219fa9c8c85109254e3e300867ea71b092c0449303089d4e2e3328663271313c427f86f2a70f158c0bc53858a4a05529c1c82f01754e06405884f02e54dfe232937d089d4dd63059374a6fb229c44d537b8c1611429bcc04325c24dde0fd8450a6eb1144316889b114e119a9b9c0510a024d22058c0b111514dc638b8794a6af4d5c9b1536f80aa030a9b6c4d502194d460239350a6d711fc03980a8a6d321b413b536788fa23e29b2c7ab0b954d8e080819902e90e663ab8398a6c3052c0a78032a6bf473c068535d90a220dc068535b8eb619e29acc05725ed19be38d850c8cdb1394023866f0cda163446d931ea6af212c98f535583de09da9a9c89b0ac620229a8c607263d47a626291e8a69f180422d534d854a034a9a5c71b0c414d262418458a68f01cc01953458a5e11d29a0c28526814d0e28d8472a6830a9c9a0883301a54d06433865b054e22bc0088276a67f196c457533da606114299cd33904ed4cee46a8588a67321bc45c533780ae030a99ac4a10d3d4cce3278088a6630ac413b532f904a02fa996c55d11714cae0f88032a653158c0bb532789ee1bca992c88b12614c8e0d1803f01814c8630a861d0de54c7e2728452a63b1c3c2f98620a6371eac4005305a60a0d6298cc4df0b114c5e2b192a4a62b18b42335313809e09640535311820a062a987c03701754c3602d850708bd4c2e32d8808920b1594482530980c2034295fc2bd01cd4ab62608474a51f018415880d2a4e30184069523b898601e40745209820a04c28e0c75308160e5a8d7c2ab23a9295e0e68ab7000e0342514c02d025d24a612a825d06b1247e261807901c524760308825239e034a48cc0d3001209da48bc2a723a9243e15380d2920f01b4904480d80862032482c03f14ad240e21f92ac92030dc451448ed89924afa474c27f1ef123960ca923a8e4b12fc476462f8e4a18ba227c43f089d114e21f8452889b10fc2264451887e1142288c7270a21144e393851291bf1c9c8e047338e421cca28ac7270a291e8e39187a28f4b1c8c3d247a18e461e82231c44108c511a6220846888cf1104233431385f60c4a18bc2fb062d11962208464918f0fbc8d74899860a4a3a445c8991115212644c88488677243c19d488f921e231a437c88f10dd2186447886090ab223c42a483b911e20ea385c9190e1522be48c88ae80272464009485b9232216a468c8e911a1232647488c890af23a442b48b7923e2472444c91f111121c64948870911b2394446480b920e202a455c9071155202648b8808900f245c40348b5922e237a385c9050e151b5648186d49167240436a4493916a124a458c8b3092522be4588492910722dc2494809915e124a19dc8830675004e4048012901f203c009480b9016004a403c8070025497605b80b503c5475625b91d4a4b3014422d5255888649621fec3fd24a9206e396881a85931cac16445d38886174a913c0b7244d482e396920a84d31cb4134418d816e06320c4c0b70311063e05b818e832302dc0c8447b888a11ea239c44508e5038605a80e0a37702d48dd40e9816a03a28d8c44523612eb61b48bac873b0c141ce439b860a0e6a3ddc72b0f751ede39587b6831702dc0c544dd888e1372063c0b3018d032605980c888b3110c22c410d86120432195c303065518ee396863a8c7f1cb431f46378e5a18da8d9c72d236518e6396863888f3111423c4475888a11d22ffc4490bfd115e221845688bf110c22f445d8886117222dc44308b507d618381f481cf02d407340e3816a038a062c0b30189030e05980c28a4f1cbc29340e589920392372c6e524e1484e221925c82871ef40a152118166484a47cc4432421238e47c88e294af06540808a5701814c1e31a823ea60b0c740975303913a207a980c4c1094d4b762b592dca5d310fc97452ff888a11f492e5043897e410a97ec4970b414bee15a9228a5f30ad41ac52f7888613e422f52f589924bce15e86a2a5e3014422184f909061162977c059043d) (ReplayFast.packedGroup 6 0x354a645cc8f0c9a322aac7c52708da15624e7c061139d56360e585ccab1706742b18174ab13068cab991ff0b11561e45e9585913a4ec2ac1c55d095a22baac0c06908cd523e025948eaaff06f4063446580d21192abec7650b194d8e2b19362aaf7236c2c65579889e55de46d8588a8c3075c0e994608637059418d812eaaeb196c13d5573807e068c05d557180ce1192ab7c19d2adb010c05d556b802a55a60d980c8aacf02a4055814512515596264920ca54313249505563890202b429d8474aac30e2c10d555f847618e2aaec22f04c1556e2b9818caab300cc931823506b11d263a4874b094d51fe02d947eaaaf00540118222aaab0aa413c55538e8a2b02aa8c7010b0a1da2aa7c3db086d553603c84c32419552e39f87a0aa931c041b383b91329551e03984750a6a02a2aa2c6fb02b221e439955438f8a0fd420e554187e61072a9fc3e124a5544e37d87cb2a261ccaa9ec71924a554ee09e8a468c8754ec6478c8d0c86322aa9dd53b0ca2192c6a8553b9ab219146a94a0d8fae0da43998a0d083954e63308680aa6f1d1c3dc52898aba4a22a9ac1cd0aca534c06855338ace54c626284a6aa5f4b743bb859eaa5b010415080bca9631104a58552b892e1aa2a94c4110f7553ce2f594f2aa4f195c3ad8680aa4b0ac441991d4aa4713749ff55218932547e92d85cb08221edaa8ec8212525524ea499310aa37128433f55198ada1682a8bc4a10b41545603a9216aa27283420d551180a606e4064550f89de13ec9ff53278a164c9aa86c5732a1706ac9885509a9fa132aa83c3872a0b15b40c75365898a4d929afd35f10394eae14481ef2755540e4058828aa030a9407345058cca198c28284f50de553fe9af88ba918720ec46148f583961742430c86111e952c698a8659296153f641188c2a9f71eac2e754dda9ba119aa7cc289214553a625594e8a9ef0924a7ac289238d53ce3c1859ea9e322640c854ef8c36117c9c5867ea9cf20b4412885f114e119c32486410409500625580372802539aa76c8ab117d4f9e33082bd099203949f3867ea9cf019c40f88a929cd53ae26385cca9d3019c05d88251052229c41094e788ce539632492e0a9c7158c45754e18d7e432aa6fc03f0179537632291e690eb473c43a529d888a4a72a6dc04910ca47eaa6cc57303d1535e078936ea9ab198435254d3907622e293cc1d924f1534624b80dd2621533e02b80c8a99b07bc10254c584925312a65c10306b1532622888a3114a217c411820500120222a63c0ed26dd51561529454a5771d3495d54c580761824a1191dfa3be0812a61c1ef23c553060b392c0a3c701248f151efa3de0812a5fc24105e14fa625a93e8a97b208c04454bba5f2077407154b98be61bcaa5bc5710ade5222a5ac0490c1e114aa59c069096e0342a58c8ab116152be28f8474a52700f4227808709be4a4a522c56703722912a3fc50128fd52b693e840d25414a76260929ca9570a9c13bc65b04ed52a60c794290315529e2408907898601cc23b890708e95296039844509021c92a51c1b30185519e22784df28cd528615891d4a3c74dec8f791e2a93f159c28d949b094e52762fc847aa937146c31c847aa8b7516c9135499916a2352a4bc5a30b421c5c3a486f2a92b159c28d85e508f61a4c2e5440b8ea6102c3db48b391ce22caa49c409031d4ec602393b0a92322dc3b3548f81e20312a46c5770aea5222a45c6672711522630886170de54afe07692bea90f47f42495485903a229c98a5483a66247248ea45b7909a16daa40c4f928ff11f422c547d846e17ec0fa547b88fe484aa30c06d01de4be44949460a8f30134283930d026204dc38e8165246951de2f2859ea8eb18048e3547383964c42a30c165258105ae028844324b21164308938b28c24e220b1c16b02c60d62946c5670bca16842d184fb09de1ddc9ff928ca677473499d46218e2a1882a38c4b910114be607192f9241951be1ba832aa8db5014060546b857e0b041ac546982ce4c4e03680ef2625519e2f285a0a8cb07740ef8358a5f3103497c5463809e01b407791d8a8c315dc253545f8ab6129aa2ec1af020a063aa2dc1d728b3129c0c78755072d515e40f8827261d51560e580e8a8a720a444f9202a8a30844019544f8492022aa26c33f03c94a1e2f5859e82d305a4943544b8cba09daa24c4c901c5511e03a807706b1511602e85770aea4c8422f52df83ae4b7aa15c10528564c42a21d3ff094d50ae0c781d72855404e266851309d2404c4665441a3821752a1fc05b0a021162a1ed29b23d150ee0b4816106b150662229418a413059c904522f809a48baa1cc1af241150de02780a9015a096407c543580fa0d62a19c1052863013427e8167026150be28b84dca3a303448e880ba8a131e2428485a4a85b19848f4c0b723d150ae44c85a4a853102444c5427a7c61bcaa12c61b2725508e12491e6a8430184043541f8086181ca0ed4050175474e15381ef23a5506e02a80c8a83319849805417946a4c7a41fc83f1055505614a80bca807500c8ea54138976073406a5411841a00caa07c12f0e3e04c2926c295048e4932a06c4b50c5a118aa05c04328130a54a03c60b017a501651a8450a80720cca00c82701794ffe33286630de54ff602182a727b647529fdc12f02621c7c91a53f98d02129c3ad855b0b19)))) (q (q (ReplayFast.packedGroup 6 0x1efc3e18adf1592152454847d787aa050c3eb8379080a10ec1ea81430fae0bb44b147d793ae26e41ea879115c629cc3eb8adf07160f924dcc3d50f222b8c4dc87db14e54596b588a1893730f544dc8142a2871f14529509f816602d4836c0f912c5261e09e8367130e55021eac3d514053dbe0f796a087ab129433f80b7016600a400b91431ede088c10f96b51f6a427c141828d218a459418f906d032a258c4d782e907aa28641368a52ad6b02cc1488f5ea2870a241458fb49edf02cc8a182911edd5ab650196ad2d695afe3818314ad7b02dc05981c5135e0e9496856bb8dfa0c4ab5cc3712d6f1c6491a56b5816600a400b82231e9600a400b8a0304465aa24dcc0b513722864b59c86314a65ac61368a02ad5f049c0df4a67894602dc059810f037e0cac4d787190e3e299ab56c28901665aae1458f5aa55f02dc05a92aead530a4485756a78dfa5862b3dc259043d1f1605b967a8f471f1439f87a2ad4b101c352534fa69e53324e7c9cf261d481e49387a084f3481c8e6827904ea12440068178ad4722dc48556a1817a5a7e8e28208ad3b1ddcb1c4a0d8dee28321b2c3dd06c958ee2b1963b149a02fa56bc0b7016a078c251849b15ae1fdc3f585caad37175c2e556998f0e168ab4bc35305995a5625180b7016606fc0e2812d0b3d5a4e3a287a28da31b442895691816e02cc1f0859b0389515e01b806128ae0222b47c3730e3a0854196568d8c025072b45c7450b621e8ab44c64f28395a1e2018436ad0b0ddc19553f186ee1c4c91a4a09896e4fc21b2c36514115a0e2528680ad031ee434f567f8e3e04b440b567d8f0a1a02b3dc407244559e63c78680a75f0a0c9d7495f92c2257c0194a7986fa1fbc53c49c3809a270ab3bc70f0e7559d60de941aa3cb07bc8f2541580825052b35c77f2cd51e363c686f2ace701e401956718a3e18d41ac566f83564862aeec4bb2bb95926379929b089254caa80c563071259240069500acdb075c0829458aaab1974aaa566b8ee61bcab34c35304bd599e07e954caccb0dd41935343897e4d0ab05c51b2c15598e15e80ed2a9959862b19648a5574aac2c5565f8b4a14f42d15605a4e208a403080d1006e021c09e83fb2c09597624f8032acb70af4aa6535fa6be021aab2c2bd2ac959661c19230acaf008c3118476a84700eca11565580e611dab29c5f30c6d5946416886d27dd593e14493ef23ae4c8ab26c041290b0a2405e448f80ce52148f3448d904e55ca007c48d001e123cb24838910a6592e436827aac930e240cf8178ac8f06ccaf5564586e60c9ab21c31f043559060d69278ac7f094c0f8821aac7b040c0af8134ac7706740ba56398c32184c3795637899201e43188476a9bb00f445e88bb117e2274453882129ba114294ac0b70aee0e4c94a4465896e1192b1ac6190c264b729f8c069239e229c9f880d29107087c10e81f306421bca249c65b051e0e24249888310a221b40bc800d2ae947ee02491fb114621b4479860f03de0a2c32d91f12aea19e418583870eb60fa29a4c04b269154068e6920702ee09d40e59500ac6700f4227558d8086113a232c8a7239e01a423280d10a1e5632b18c06708cd58be14d80bcac5b208c0454587889e236c2c3562b8db614329c1c58b27062372b14c44508fa1c92b13c0792c4b1114392562388560bbab10c7850d09587e0c9941aac3b159ca794a4786c2291ab0dc14111bd13b62bf870109d958661b18732abff00dcaff543580f650d2a8cc1b32a31585e1bf9615ac22584e1a98266ac23027c1bf816cac1f295c412560d83424342b05c567097e172ab04c28d0179581e03084b1104a20a48e7882101a6034404495c5027a0fec114960586d6476ab01c19b14ad580602b845eabff01842589509aa12021aafec60b283957ee016801b02694b4e02c92d3044557e626684e8abef100caf755f59182132aaf9c40303ca0d0c21b4af395e602ea980c445260157c603c84c308e9404e0a09012abdf0dec21b55ed8142322a94ad295031d57ae02580c2abd311f422b55e78b320c5aaf2d20704e9578e024937aabc312dc23255df8962132aaeec1cd2611576e0d080baabb30a7406055d78f1e1e3430f55d5837604caae9c6fb0e6557460de80c8ab9f4c84ad1c05d08bd32de1dd83c1075e342a5ecccb707562f641d08bdc875732dc1d283ab1971323ead18c8f0c8e3232ae6c06126be022266cccd50c9a3362627c1cd0712313a7a3c28d051e3d1a535c303061229aa65bcbdb196e0edc6604cc9ab9a333465e83a119915736ae68cc1075a32e2ae6c3a7077232daae5c5af2025572601e933d2b8956de09595b6ab8f114491c84caab8b00f404355c3808602f2ae0c4b101a549162588061248a034aadfc89b089d295e8e691cf0976295aadec0a304c55076021941cab77053401955b98c6211eaadbc71f065956d60a58032819f018406755b38e7e552c3b488b7125556c640c86d4ab5f16b446f55ad80d212dc06b4d499a92193c64455ab894219f2ad4c703078a0c543b795a790322492ad2c8871235568e32986491ab156860218a8d089d567e25084972b3b1cb4395869eab370184044559980f611daacbc059025d4e3601e938c901b10fc4064e318c0e18247185595a826564e8e58ab6a997016409981310606532aac8c06f0159322e645864f0ca6) (q (ReplayFast.packedGroup 6 0x47340b98179019a54f2aa1c19b1bed54f6248827caa272144415956caa071e3c92754f790da55d29ecc82d10be4f629c3c6b51b8148be35a8e0691df23bc33c4a11942216e2904c2b104f91c9670387251bc71ad47114ddd901620d26dac71d0c3d363e14491f09a3f137c09b831f1bed1c960218d8f254e293470393872412347c6ee8db5088a01cc39281671bc62b9c45e8827113a55b422784510326069c26f860b0266376c18f8dd89a3f4a9c6db8e0724124e1c6c794f71a3e55b441388bd15ce3804b128e149a3f041402682f905fa064c0d38df71c020c6c0b3922f088a130423a8725026211dc28f8e150a5246fc2ec838f1a3d53de0398e00a41312c4021843f06020bfc0348807297e226c45d9209089d4e1e70384b1008610fc18082ff2a7a201ca5f889b11763614b1992098b02132a6dfc167286d29360ce956f149a4e1a6c7d4f71b1e06740d18193008610fc18082ff1c0e544cac684df0b02577c45e801300d236fca81804d2411544e18082ff1136201c03495129b1f06740d18193008610fc18082ff2a7a201c412881d113622ec05e958d08a21604aef8dc11bbe363c0829293011201640fd8e34a9ef10fca7b94bf2a7b01846c254f7a9ee544e2408e009b7f12046df5503890237729c3c30105fa4e1aa7bc43f00d252fe18082ff0086540cab64a6f94de1a7aa5ec04f2cf551de2f991b2a8b7120491752a780860c0417d957309ca4a9aa29c0592c85505e02194172ae54f6617f82fb00820822953c1a3254e20a29cac43f147949ee0d7927aa65711fc92c52d18ad65222957c0672b894a2e2559630a4bb159ca3b524f8ada06d42d251ef8aba562246ec8dd105e55ca8ecc04f23b1474e51a9322a387058c056516580864f628a1c4bf094d427e42e8868a0db04840194bab8b22129a573c4ad0bb2132a4c5c97313152b8e0f7860b29ed23f647e891b0ed1240e14d890295bf111c9454adb807a0a44a2980bc9593006400e945a957b04645d54aa9835604149494a9181da5592539c0792c51299e15294be94a711042ae84b3101128e62e087b89467016c9ca4a198b1212b48fe95f4941b014423f84588733061c1cc4a03a3de11424ebc24504fe018401d89d7011127fe25d80d093bf014c06449d7903a473c40f886723a526fea5e88a4935f01b407795648d4f12fc26286368d431a9c24c86a092ff04140c44973888a01f499546978d2e1a742534963a0e60734867492d8e861da2383c7070629240605b80b311274af496847a38b5e586a2e6c1190b0257e21eac71f025651ba19ac71f025624020f5c3c303fe0c4a0f3c0b707aa1ef419a8ae303ce0e7c9128a5314060e8c1d483af14e628e44d787f503d659fca9e8adf125a2aa44bf890d06de574a0f5c0b7066a2b8c0f3839f244a173452941e7866a2b8c1ea80b503ce2b9c4eb87e714a62b7c329864713be2b6c1198a0304da286420789fe83cf0f5419a8ae311261e140f38a5312e65ab20f3c1e714e60fd41ea833515c6224c3c287bd016e02d43d187451122221c49395532d261e842d486872d6228644b189bf081a5a5c0f54963866a2b8c2d88171159226bcb4896ac9127427c0f38a73059e224c4488927112a243405b833515c6489452983ef07aa1ef4b5e877f0bd62b244b18ae70fce2b7c1b487330dfa1bec3298a391552277c1b984fd0655258e1ea87bd2d2616a42d8925d137d079e19a8ae307aa1fdc3f58ac915ce258c56b81e7137e16c4867496387aa02cc05a842f20d91e8e3d182e11405224e05b833515c6489452987a387aa1ef41f7841b06d20d9c56f87a312fd173619a8ae307aa1ef43fb87eb15ae2b2457389bf06b70fe4b45433587aa1ef419a85cd14e61fbc3f88adf15921bdc4b188931242243444787332c320d6c1b7836d0c8e28e44bf89df15b62a4411980a50a8a14e490d8aa9157a10bc533857f2bf1258e3ad833507aa173453987f113ae294c1cf83ad076628e4b4a89ae91270cd41ea85cd14e61fbc56f86f713ae294c3a187bd0ece19d450145cd866a275c529916512c62b2419a83d5141a275c52983ef074e1d0c3de85cd12fe0d9c20e8893116e470c554854315211736564875b0946126c2a3853b255e2aa42cf8abd137e17342bf85af21f5283619a89d714a60fbc1d38a0d15bd258e19a89d714a60fbc1d383d50f7a1fb4519896315be225437b87d7921a1cca3d1c54f15210cd63eb8a73066a28643d1839f074e450a3d1c7d70eb60f54400833514322b9c3eb8a7307ea1cfc1ea87bd016a17a4519925d137e258c44889270f421e8c34385b5058e2af416785290a662aa4a898ade92c70f5451987bd016602d4aa1433595ce1f5c53983f507aa1ef405980b512c60cd4519924f2a87106c167906ca49f224449383fc94670da41b38adf0a9a25fa4b1c3bd14050cd61ea87d70eb61ffc5648a7315ce1cfc3de8963066a0d9c4bf85470a762aa455e91c32b5e26e6915891a92c7258c3eb8a732a862b9a4b1c3d50fae1d6c3ff8ac915ce29cc1fa889112c6249c55487a30a5a16b455e496395ce1f5c53983f50e7e0f543de88911126249c45b87a3238616c41cf83a7137e493c52947d792c61f5c50c4963880226e417589629373129424d80b514660b1a3ebc7d712720b5450147d787aa10bcb5943d587aa1e4457187d715ce) (ReplayFast.packedGroup 6 0x6ac4bf48718ada21c2a2ec56d28b9597e0d09022ac8702d4036804f24c558fe24b965eac7b0ae4073840305e52396472963d034641eab1ec8e52021514610c9450a7c300649f0563b86060c1c111561984ae0c7410e52cf8c1642a25cec0b9257a4b3a5cdcb9b0c8e2e72b04c1a721e157d60e48337038947fe021819d2bea47fc06055f58ac606742c555db83b246ec01081909dff3c042ee8efeab6b11142428958aaef128434052f980ee4be2812c72d0e5e01e423d501da04a069c0d1901ca04b43340d09024aa87434c0d390fea9eb1394abb93b09d37066c0d08e9aa9bb030451a844ea977010c0cd83892a860302180c301015d51ce9d8884b26c551c62ec85df1e1d51a625584ad1dfd51863c78684a3a7474c9d8544b9d9e177c76353879d9a1ae476752a7a0424ec48735239895e12ac876522f8b8217242aa51d7a21a17748824e738bb2177c8834e6d8c1639a60f78a02920f1cb423d430181de553415c891f098626bc036825d0602027423b84750dca05448df430184ba03bcaa682b9056a247c2618445135e01b405a9263120e36b423d872d0c460c02732ce251c4e058a726d0ab21fe391e0f7944a9c7f19f4250859e9c7b12d4ab84e2980ce5372711c4c7057a385633092909c1f15944044df7863e4b4c10e81570482022a6f7c55d0cba51c26f4c06726290ce612b83389bc7158c2ae909a9bbf131c03680ef297537662c58489099536de1848305031d369e0a581452b2d363e8558d85833a41ba68fc5dd099529360d6947293eb04140d68059063e04da17fc577279d033602182fe811b0334300808d008637bc17fd40522c90336066808d05fa0bfc021867f0cae377c141828d1c7d21c605a927b035e59b2066c6851c0e1e140468def0d9638a2046c0cd011a369a210c5190de50f2626380e886730c6410e4337820a0642198c4990d050ace38e923484fb1b643738624811b0b3c066833106720cdc17e82ff05f6010c703808d1bee0a3405e882d105221b4446889f13ea09d422882b30c0221c434286c511221d6c21083c8811b381c0468d851b1e09f43c795391bc509f61cf8e0f04fa293402c8dd1020a06b468f92792c66373c70a4db3917e2b9a6d7cc070ca62f026d6c72f02a20d626c7c08d1b0a2b8c6f44d7f87ca05fc1f54b718f0a54da5aec2f105e60de4132430180da02d4494809d2b690be638a862484fb383c9538db6811b03346d389af05f2023424c86810f0609f435a86b31cd109f673286c51ce5023617c8301135e03bc03682fd05f6038c906840d054a35fc0468783059222645b88b5d07162db435a87c71cd1023617e82ff0d021a1432b84a10c02023413e4d7f85fa0bfc0218e4d051a02f48eb827486030be43c780cd0d0254e434284a10c020234180805f1afe388c35a8dae9aff1e3c340865709320bf417f80ef241a0a9413e42f99b1e35fc0668dad1b1e4a9c5268d7f089626bc17c8495093219fc34086010e2a36cc6ec938700da02d40268105006617dca3486249b6739340d3941c9b1f35fc0668db29aff383c6bf8d8e9c6b11446e7d23915cd363e0668da69aff0bfc07789af1b9e126433f86810c0235fc12082591b1e1ad4a7a8e349b1f0bfc17d8d8f1c7936b66d78dad0086069c05d8827117a20b4446886d05fa0bec1468e472b420f34245857f099539263008e338eb61a1217cd2a7149a0bf417f804300da03bc17c920d0cba0a9413e886d105a02f41468df69b67010c7248db3135e38cc7364de7863e08726e7d2a7149a48bc17c4d7f85fa0bec17b83d307ba2d7217cc0ef00da038c4d782f91afe373ca308de69407012450153ab80824eaaa9ac4bb2a694d5e02393568b9b1c242e64cb7833a58ea1d5ccb70755558e0399562a9d300dca74554586de5512a9dc3612a75551e2409546a6eb01249ba549b897e526aa4ac4bf292919b6248866c83d71bfc0f5400f8022003aae2c0472bb54a1615192848637013418d554f86e2553aaaec3812ab94e1603d9384a77f10fc9df531f808e4c7aadcc04d2c7956de1b196baab5f013cb1f5581896e5602ac4c3f92d2555d626095b8aaa70fe4aa9542f8ade50ba95fc4c9257d4c5e0cc9316aa7f131c0ef840f01d154f61ed967ea97f0f74b5c53d980ae1162977c3752b6d482638c953e8e4b126434040cd819a0bf417f87250f1e4bbc32b84a10cc2388c342860124120236021886910da227c41684532ada064c04652efacf20332403c65d04f50c06021843f06020bfc40394bf1136064c04684529c03201c40e80889bb74bbc10e49f58cba391a066c7251bb60be417e953d019a38049ec8e230cc21304a9c93932b3a1e243bb861325ba506405b839b051a27d29ecc0431c670bf417f828d0cba377e05e91d704f5376635a8dde819b1c94a9e8ddb019a010c17e82ff27b238cc6ec80b70ada0a34a0c80bd1c46550e416865d2c9554f66ed8043087e0c0417f80692a791c963928e0ea7b3182c9ec553d900e2094b0453d980860a749ec80bc9c8f0bf417f828d04f5376e3928e49019a376c2b680b7008654f472394192a8555be0d79432aa87388c35a90caaa7b10fc18082ff00d2202c43495430c0254f2aa1c2fd05fe19fc9c986572412388aa9ec43f06020bfc034880711361142066d543087e0c0417e82ff297e55b4416882510da))) (q (ReplayFast.packedGroup 6 0x564612c804f25d2387471093bf21fa010cbb2860108a21ad444f9109117e577c36285d7221659ec21787872e8a201440087390a861eb4ac857c5a5d240a2bb2c259009e15b4bb294bd06724f840f8818f072610244418dad2f8713bc26e4111a5d25eec08897c19d96010c05d882910425074bdfc0612665044697490f525d2424cbdd8ecb008602e425880f52052299c08857678d8a4352088c43f089e018408854338ace410a135c25704a20d62088c111022a4914a10826b103d424ebc692e92f7e0964849941d0c02379cbb55093851a112c0c997672f7a5cb4a199092af7f5eecbc68df72ed55ef686881a721f95dae974828d21a137de9748043087e5daca0e80bb147a180441484df104237dc765576b863e0164974804303263b2cbb5881f113a5af6228844f0c02137cb5e576784b25d9abddd2e91fad5ee622897b78c021a12a7cc28d29f15ed61888bfaaf6712ac26557b1aab208e41ac411b8f0617ac71f40838402001c041811aaf170a34bc557af851a4352bd6c6852aee5e842d15471851a432a135c26b00250fee1b5806124e2034411483fa9e1b51c478585dd1e19509e86a85dd219d142628485a50eee509a244c48909164aca166c35505995eae0f794baaf53069c7e5484990920562bccd45d24f61024bcc57a783aa0d62bccd4612f315e9625085a4a01b12bc806574187fe0bd2b03c65d2e81476e93b80432c0d0fee09e83fb23b55e8e3009392af43064cb46511f8512447abcfc2891b1d5e761448decaf3743f40ce907eaf33226434243d787ae04dabcbc28922755e560b3968aaf270c7ca29802d02ce04babc8c28921655e3e14490aaaf1b4ba4719c289215d37667198dd894cf226c45291cf1046299abc5c2891da55dae021976b0482566abc4c78f0d055e1e14490a894cf566c533927099530184acd84b114ce034a440c8811d8d321665487cf19095e1612c945b80e6516abc1d77905e20bdc20092172bdd5be631596f8aeeb1014352565facbe432a15bc2b72ee95c76184971cae67010c22597671bce064cb995781835a4c42ba0c0432e815dfe21782f6aefb0e741f2577b81de5302bbcc303060e086abbbc4c703b2038abbac2bb06b15dc6228844f0c02137cbb85773a3aa1a34ac0577180b20c7c0dd96bcaedf006400e9458a6ab4d54858576da3a642aaa14d27b28ba50a4b4b571586065c52bb5c0431bce0c7ca298601005a1144acb88a502ae208ca1052fb80f2094431a92faaed317a49b2576780b20c7c6f39453005a07cc90f8136aecb06d49f09226aec7063c0f25761885e0bbabafc42f05e55d760a2816caeb7229cab857598af2129ababc8651c8d23c630788f0946b4c8c51a931eaeab12ec40457538e3a51ba9c8c56527224fd2ba8c07308f14d4e9a993b0a6bf01849af574f8e561a82ba6c02d003604daba5c31d28695d2693b92cd28415d1e394872b100559c6260880510021ce43d6943508ea59c423b57458b4e151c402574387722cfa348c79d0d215d0625e973f8562246648c80bcae7b0bfc0c8573b8aee1bcab9cc5d924395cde15d87ad0d41033e15280ce84f30e240cd8279274d1a463158690a06b13ec81a54dd8086167c2d184df03265372b9ac56d036a168ab45c31f2d1550ae0d7856d28555a5e0d79696ae6703043009404ac5b0904b16567b8f0e59eab98c38904f15cbe1179256abb715ccaed5279835e49e2b96c19b21a15cae185821cae53010c3038450aafb13942ae957caddf040cb77572789fa169ab92c3ff07a62262b91c371168505a602c8168ae43092c247571f889207cc019571d860604d2a7dc5e929f55c6e38a8626ae33059cb7d5717914e4a2ab8ac37106b15c4e29c847a9407182c50157119052227caf1570f85062d12b86c19520514d5e2b193569c1f12e4707555587125552281c503064a04d2b85d3b111b6158c27281990b115c2618e8132a6730aa432e81ef26715b86b708ae6ae0f0e245ed57058fd60b22b81c49707aa48242cf57018f0e2012b7fd6b702655bf612494cc91e31144478867891ff040c01944e3882e43e2270c4e309c223fab76c4f32dd95bee27e95d4931701644c556f9854a1a82b24c7730efe5922a80c19f2a015bde44d9202adeb1b2475e56f38b3e14b43fd56f18c6a11eab77c10503c95bb6083942eadbf5b7c40f5495888a5252b75c51726c95ba602a96ceadcf176476456e580f25b8e28d847aadc322f4b6fc89d2bc55b763d78758a92b5254a9956bd826e00b411154dbadb242ec36096dca6ab536c9aa416582ca5af2b6ed6d921e95b6e13f94c2adb31afcb6856d790ce09dab6ac303060e0882b69c04b018908963d58224ada31b2486056cf836e030ab66c303060e1b7c377861f04415b2e026815f020604c2b64c34d03c95b1e35f8f5aad8b096c1298358ad8706b40c756c1828a0d62b5ec31d2b2d5aee0238450a6ab196c14593548fff158c0cf84928b9317243ff5695809e096cb4a56b9805a086aaeac31f2ba95ad6160923a931702d40d7927b020a04dc0e981d713154096261902490c3196ca6688610cf15ace006811c83bf0b040ef91baad6317942b381bd0b415ab60848190ad4306ccb4bc56d0b495a5618e821aad2723cc33c5691820a06ac098568b820a06b4acb567f8ada063219bc573066d59ee0da85a6acdb) (q (ReplayFast.packedGroup 6 0x1b407789af08c24814316969f241a131c7a8805109064bc405580a908b23d5c1348541202a352ab4fd687013a01b407782b50572519c7a8563f87ca0f8c3c781c0a40b027403680ef1f0a3e7c028963f241a038424b84990906116c22c95670c224e242048411240a1de43ac563f813a58fc7c256878d6a42a4144967b8d6a3d5403680ef2b7258fc07081cb241a131c028902321e6120cab381d7120a41e2b1fc0ef00da0ad415c946780a2120ca3355b98d6a53e604e90d8a9bb193c10053f389324fcaa33c163015150c64f981fd1409201e0f78806a2330a341449118a8570c441045031a0623ccc0228f64a063010401f9030a7f70684188969f01814e7614594cc9adb1b8c3124c9f993e194c6b642f98892127c34082f90cfd4b3e73292cf1f414c4e0279778a59f1acc7d14f7f850e3dfa902c2872195399635a8e64a3ff59e43c18436a3a7227c229409da91e02744d78f5d21231ad47aa50158bb23d62750c6b51eb939a61208a02860303bc24083009ccb1b147db4e4dacca02ba6efc6810d0a198c31248ff832a4242432c72f0aa91d762ca868286531d740cd81a7202902768e9809c84ab06eca18409d813a095415292e9135e38cc85788650651205670e8e2106b10ca68578e4722110976021889d2f71027612e80ef013a095412c804f2ef24c4c15c82b5135e2054bbf97bb02c60ca4732481584b2013cbbc931305720ad4750816284bb027412a82b92f82112c4d794f911fe097417382891bd637b46ef942b102923fe04e978729f203bc4d7977f01bd2056bc380df8d6a1b14886409d84aa0ae415a82a52f82010c225806d01de26bc05a88150482096412e809d014a0b9c734946727f6037c902939d11fe038c9678dad02de50ac2f694dd0eb62b142aa84df089e228c4368e4d1ce647faa6ec68504fa59dc1ce855507ce04b41f2542b8f0a588413e87bb100215243fe53fb9bbe39b46f640dfa752519c05c844b00da02d406f942b11fe038c967816f038a5bfc08193fa91ff12549cb87250e2a189437185f711fe0d62a33ce6d1bd550ae03680df09fa50acadc96fea7530accb5b868481bf39a406f976501c5205640a91d3a626095415c82b5135e5eec35a8e64902b0954152804300da03bc4d78815098e038c0ec946729ba5dec8e988e5275153762b3878f0bca5372a33c81500da03bc26380e303b209541528043017226bcbbd967b037e58fc2b39466902b095415297c1135e5decbab8815240a4e76bb6886523a548164d7878f2aee010cb8194dd018214f4902486590ca578a40ac9af04aa0a94bab977b05725f04021806d01de02d4b3d80df01c62054250856d2c7e4e7240ad67b00865c0c06081932d0e168440a82f6ad0f010c26f8545089e029cbb7963e902b14f42a585eb0b4a029cb43889900320d0cbb140df854a5d5c021849701be5c0c06081932f9e22640c68814adff02d40f280e3092a498c1ac8ded1c4e375cbd58dfaa3a75db472691d32f8959ee021901d2eda0304416882910da227c72693b12f8958fe45188a510da20bc06097cb2f8a406212ad67b04b209544d797a886531ae4716425581de095412c82f084ab4ba44d797d10482095419451418d6a4502194d7c91cd1095607797c12fa2029412a825d04825dac026806d01c2483426389af1cd24b3c0b7963f05e64e5c392840307be0ca40f2814b025d58fe021974509fa5c0c06081932dfe58faba2c16f00862e74ba257d1aef65dae077806d01c226bcb3d824104ba0954bb5576daeda4062be7c1932c7e4072be6c403028a079240ac8152f9706540d09072af931ad488457c78c4a1c7438d95faa28b1ad43629144af8326bca3197a92f815f16723902aaeaf43dc85497572bc55f060778b44af7738347048162af535e1cbc6c2892d795dae7349765a59e5d947369018aecb010c0ca9745ae060302967ce6d1bda37ac96f906e9cd342a49678e68ae6b1e3cb9a57039052227c228860b2d7b1ad4858567b81de0bc23c6c77b0f19492e370924aa23f0a4488f55919822191c60952a7851a3afa758d7a91fa53a861468dfa84430c7c1104e9b9d363ac40ca8ea09bef20cc41a889d104209ee999845084430164b5e417382e605dc006849104f50446ac897bb1bee04449748043017202f44128829114e227c228976504421904ac097bd03922f7c24092a684430444bdd92e9008602f4414889f08a22094453974525d204446fb97bb2b225d94b3d82592c1a02e4039848117be50dc87a8481009e010c05e8829113e11443008827117a577c32786410bae322c646956309825c0c3118220aecb010c05e8829113e114441288a725d259ec12c945b2e8b43acb99c6412b015cb6b96907eab230444bdd804325d202f4414889f08a202f441488212f7e3b2a6fbc1112eca5eec6fb82592e664ba481492e92e8a064c0ca90f52b2241fa6fbd7bb2eca044497480431bee5684be297c11d960454ba454d9a9b2063abb2c11125d259ee02180bd1052227caf190aea23f0a3488f509380d24dd2088d09302225eecb3d976b2e8b4ba4be293bf21fa4ba487a941d25d2010c05d8825114e209c45e974504b2013caef86b50d8a19042eb95812212442c875842f0f0e20142609562ae8b182c857567ba5d259ecb06d60d205159ee974970d03265f1483f978d21ea) (ReplayFast.packedGroup 6 0x36a43778df10d7e3874a478d8700c212c401e8a671b72014ca8880c9035606dc6e98df70dd61b7c06980d1054a0ac40e68e251c2e1984a9c84c525221e52533c6ef1be2046c35f8e1d291e361c01e8da900c212c41a3833d14ce38446cc80d3054a0ac47128661272654e430091ff08a20bbc45282411046566a6ccc03d00c237da533c06109624ec444d889f239e22fc06984cb15ce0a9415885df1c2e38947158a3d898a38524a7c0f1241d1bbe08d8da91be236643778dfd129e5dec9788e1109060144964943f08b249646f58db909be1804020828903de36dcab993fb105a20ac6fc886d23fa4fbc71295390eb61e142c785df1c55253e6cc8d87006e046c6d480611be21bbc6fe8a3d1bd60924144894e947b1ad435f976f1c491bbe51e8d9908961bbc36f81110d6a18949c98e24947b36640218da90962044435a8e25147a361c07a8a671c075e8c2284a3d84b24c4a08dcdf12526046c6cc80ed2aca1ad4712411b813a361c9de8dfd007a10fc377834925d23874bc392af1c064f2ca4d8e251c2e12bc32e811b1bd60a24ad0921d017a137c2ec85dd104a384471588090ab653ca08dd3bd1bfa4f2c71284af25d2387421f80591b724efc6db8af31c22507451e85dd0c02137c08d8e2aa7974ba470e809d1b0e2b8c6f580591b7236dc9bcd7a328394abe04e8d87277a37f49748e1d007a0dac712866125ea18ac94588a9115a209c44e8823261e58cc22892e1255e4de40c98db709be180412081571bd64f2c6dc5787816a1bbc1a49263088a127c701836b1c4a18ec97a52939be202746c393bd1bfa0c2400a805f00f2380c1b58e25057a1324bc38d9925d2387433086a30c564a2c45488ad104e2274411930f032636dc9498db8af0f37c400a85aaa77b4ef4bbfc0ed241d5dee35f8e1ca77b02746c383030612366401b977b002a017c03c8e032efe36e428093bd2e395dfe6db94e8aef73664221809d1b0e02d418383090066016c02e8db91bd636dc987882910425deca118e02aef7366404e8443016a0c1c1848033098611f4b1484771c2e12b4315847d1b0e016c6dc8db7261e20b4408805d1bd60d2c19e816d15e6175c2ec8e1109f2115c2ac86010e62092432a4db78326068c0ca8e111b6e374abb7d4251c394ef609b815703264ef2bb6c7ab0bd22002bb5c2bd099219843514af3807e2bca9a3c307061211149a35765836636dab89c06d2c7d5b0e381892c9b6f15b46db54bb80860a3406094bb104a00348e69660aacf14044fa53d3ae2611da9adc60126b6167a9a7c079098640941288257269d0e4e08283932d854d3ea32934ea647137c4fa45f98bf218e2848c71d0de538f628c967a952f4b7c1ac82b901d11a2690b93a086d70dac99180530b5703b40624513a87657ea1b5c09d06d61ad476244cfa43a56842c0941c86d70dac84886b508964c8c05a8e091c1a133c86586ab21ea4f4cab3848f2151133e6f488a910b600dc99186ab21ea28cc300861b2152092414e94cc86d71ad454b4087806e019c25a8441129e02f44128829104e229c41088bd251638f404384cb0d1204fc1b5880902b2133c2d588412456144a54bd32308821184343809d1eaa436401b8a9700b21214bab862d1bd2335c454828d113a4fa486582212ee206b4878856320f12a5e54b90a8aec7227411055c78c02571ababc2692ca6188c10f5745820a0712b81c74d0f294f4e22181bb0f1e484c283930d27a65c0624b85a4adff186c5194a29806e0c7c02c806725c2021c12081571452514ab67c0532d9d4c8e35a9322ad3f19941ce5323ad3e4c8c07690a9241e2a5ab4fd3232d0f03b490a537da6fa37a2991c6b526463d52b3dc10b2f854c8e35a809d26463b12aecd38908b14c8e35a932325d243d46f488a9104e2274aec956d04ba1e3cb2f55d9a0464ec487853238d6a4c8caec90d925ee1aac87a55d98d6a408c35a95d9006e43c46f481a31152209c97355d98d6a4c8cab3c441016a43647048e0d21e243d422193a51bd222a49f4938b0ab6157425384c721e5547e24c85e50a2e547a8e9d1d3105153ae2b981d929d5543e085942e9c7f1e0c71f54f98bd61e0c71f950f0cf952c62179700a6474c8c35a90a8a5a313e42f5878329e638fc2b492d0a8c71e0c342534f81d20ba40715323891e1ad49a74807850e201a54bd323152e4d3e04e8ec4a64702742478eee866f076419b5205820a5b0a403c389100d2b262b18067096a52c2247c03b0492123a54bc06726e926be05a94a30ada06cc5644301854228d2077c0bd10522084a11409d813a518c24195d90d6a0274a31848329f102764d783011c4e0c048128e05013a03bc180872d0c5a120c5bf409d860202746ff430180da03bcb3d9567264659ec18089af240a3d722dbc5650b6e2a5a991c301135e42c418089af20560a244d783012cf60104028806d01de120c97880ab21fe0904991882d10be4d3ab3dc3012bb326bc04e90e086030c0405a806d2bb258fe221805124c5576604e8dfcab73066ca334301860201b407795b92acf120c4e1546780825762902c0ef241d0c06a4796871e965a1cb3d86ab013a01b40779205060255340708f831f2e014424180ab2ace116c7bf81d70812100cb47963e860303bc04e9687240a01b415a82b902c6519c1808f82a40b5a1cb3d86ab013a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4bb3422d845a00caa36c23d28a14ede25f962908fa4edc03e85f9268547ce21f8deea243010c0d3946ca23b02d426491f294fb01ec53e4ee3a142506c7a6420ba922242a101c20b000a080a76ccee32226092c76c4ee3848e09247715085ab5a472413a4ac9a1a2182488e908522423b4c564911ab0431bb43738578adfb00ecb7e5759a1a20e2483f4c5b8896607a478c04911e13136626868f18b517f601881f50dda1b9c2fe9758a443488417a4cad8c9232b2655c6530c8e1934655581fb03a42bc30590de92c7258c7e5581d8c0e18248525741a446101cba0581b836e277ac0cd223072e04142bb9458b02f0d3419f825eb02b0e8413a5813839a5732a21c443296e510ac08c0432ff65a62b6fd4b311865eca058c03701625602a8ec661098a4faaa84c89d2a394fd6a499458a3974fd48e595dca22f15cc8214f7983462bca700c1a30bb212b45794d0d83de3802685c0672a112fee2508a08974f0a2c9984abd974e045455e4ba7974e045c5fd4cf3808e3336bfd80ba89f713ec92e40af815e02ac038816285830b048dd4cbdadbe566a65cccbd19720f1c1e08d0e997332f466683c5197132f61dd83bf076e32f2676c7430ece5694560476b8ed61b343b74ce98d36482a1b9c30306e60d625ffc40303d1108e3f387b4883f108c199841e97ef2fdc1d483c3078230225fbcbff17ee0f1c6864bff87620ebc5ff4c4b87860ec46854c45892e12643ac49ef9ef2445a4e5c9ef05be0b544e549ef938e0b644f74c43988633a462285b519e5310e6768c430b5a312a676c5af0b6233b2c07c3a3077a0ed4686580da1a2447c1458f62a6d701cc23f805126d602ac29794772ea14fb6221861127d9380622080671c01602e07595eaad87014423f8073015955061d696c286cf0d9caa054a7ace6529a17cc44305f1140e02c8502afe306aca6753e988824fa28f2c27f23c95b5630997f0a9270414a4943178e120c5ab3dc5692cf538f62ba8e3c9c1301fc7045459816e5162a4fc4bf293d220eb6a8882a92f1284a4b427b9042227c13d58098e9e129aacac10103325652c03c10103320a9caca58058a2e5922c01c57303b24a02c00c06105625702bffc1cb03155ff624089c2a9ff12c403094ff099504e603487ab098a1a9434f82a50c5604e299ac7ab26ca131499a575b8b5e5d6abfdc8251052229c44f95810c821142bfcc0eb24295fdebe190d4afeb00ec122808891b7114446d858aafe7192494557f183e605f6318817cafdf03b4a6d57ed88fa4b229f3d56500f24f9a9bbc03d1042227c9bb959aa3bf00ec8ef959aaa2b55940729514aa1312aca8457eb8d3e29bc95145298a5257c26fcd25900a2180422c867909be37e2bf4c6492b015cfe148973eafcf2d0c1718b24afcb119441257e38032008405557e18fc21f6c6be51d38086474c06057dfafba3d9686f86091ec95f76303860b1ed90b9615382e5121d50860e69363239652ca1fdc06101120feca1054798ada06bc2d046958d2a08ec2fc43938aee0e4a531c03f14c50f5e0288105035e141ca3c83d7249d5f6e0d994cea53f1e0c94f57d98a3215e2abec1a52af95f5ea4488f8afab17cc9c453b78886005400f93b6afa7131435156f3abea556a8a1c573016e11148a1416b816e05aa2f3c5e70ace4d943d585172c925bca9a5d629002a520299cc56f0ae2128426287ab2a7219fc34f877d297135d63c295389a734cac9a58a0c9a6f06749874c01806e03025fec1b128350f2603683c88bf708dc2fd863a87af06ec08283d728b9215e13f933883530c540d4885710f92fe60e5850f0b9e16bc867431786c2045c18b4bd98e4a1a921d5cbd907562ff45fb83a317f12ff61da83a9180117fe2ff8bfc9a6b34dc69c8d350f9e35d269cc7cd0fca34e269bc7e10fbe1f1c69b57d180b20c7c1114147828a051c071536d9f023cc40cc8f3e8bff0ea41e08c0482fb198c2ff4125829605f4092936cadaf5b5c41957cf84da2d9abe5c2912c0d5f16906840d01c55f0e3c19538ad33067405d5281898a4a020a6c4d9029a0432959c5eb2d3127fe03089fe96572cac16d8b2690df215443792b2af8301fc72857bb80f2130c23b4175909a05d2723d1c91c8d5eae15297a9896249c2bc3c8a72b014a462629290aef737dc069576f860e0c0c02a821aae270a0cb035673816a0c1c18484452ce558ce3309532a9370984053542b813a536a9e5c28927bd2cd6323865316694ef613f8c629c2b0d2419e83071c294c4e02f91f4a3ff47fc41452af80c24a4e069927f906a47fe41091f48107002404151ef80c247d2715c5d923dd389605a97129c3b1eec3fd4875899246ec93f80e685cb21d4172434b80ba0d2a70bc2cf29b538461a4833d060e0c0c02a8e109c2b0c0c708c267043537f602b834a80ff1b2403f4df9892216326c3c0b31b0d37c6059844300ae498a6f5c50127b136de0f78d99808a50aa6c3c04b268d32ee0b6855494cf0ac432e828d12311bbe146960686970c1c181861b0445046e1888287197501fe08d8df106920d2c6d484b10dde02cc35f8e1d291e361c0308a671bfa110c02b926300fe36dc6cc80d29b6f361c1a4833d060a0a941588e25284a19842608deb04ca1a8c124846f18f209b46314d99a91e361c41a88210d6a3894330867f0c3647d46f54a678236) (q (ReplayFast.packedGroup 6 0x494c0b387930be660dc52a87998886187a3c9c2eb04d648a403b94be8a13305460183b117bd09a635a90fe84270dd4134884504260cac0b6871d2bd9084e284884505d609a4132818307aa0c0c0908127064a1e4c5fc80a117365e0c3cc821309091e66a6794451125084e0948793108a09a409383d504ca0bac284832517f22e6cbc18901024232ac30f971f00be1e643718211014214e42a582130306055c1818973249659a44d89217080659b42e78c3f0c8e310469392d51ce63c34ae490da988353848684b9b864a048409483030e5a2e6c4f8821f03e217ec31189b109352e6e05081210252110c23e85fb248e087c5cd803297f304a41ea8c8b191e17cc22c861e8f2709941928127024204a4284884504d2060c1ea830328ba54445fc87931916484c4f8479386060f540c1826504d2211428481290242049c192945d2a222fe4396854b0b4e1684251849d0e96295490b879297f3323cbc1854b0b4e14e45fc92832cd12fe63a585670f2610a43f581e517f230fe61f864918fe31b46508c412586329261fcc9f18ae33e469492c31ae12fe63298647193e31f46518c3f18d605c47a38bf88a132114134826507aa0dd418193a5307204a4090812701921424b348c8e8a1309941348375307204a4c06983d0c26049c19283d506061cb496e85a10a6a1422c1eccab043e4e4c31158398656279438e8684b01b2114134826507aa0c0c0948121024e60346459839306e323ac1cc901131960de1328613024e04a4064812105d6060cc1c89bd306e295424e818eb07360e44d9c9730c7126364d98653131960e631a8661098226c4352583785d65d5c4de8661069a08f4af7929103ca46ec0b380f4b01b03249d29668af075e0c3298647179d5e0e5e886491861548e34095772a455d262019218acd302841759247090a03d44b990252476485cafb4d738b9e2ed48674d279ae60ecc6935445977651140c7464b978a192c60855a389ba1d6437954d988ea26f24d8c72b080a5c52422c9b104d20bc2127c36d049e21143994b9f888a18ea4d8c9b104d24af459a49b184d226c495e8b9f19554af6200872d04765c525cfc9b104d20dd418192bd166e19245cf52bd8e5a0adc90549b183062db44d88b4ea4332b240f04b9b8be62954237863a936309b45ac4373824e05b2134c2ed04ca09641ea82152b460834109826906ea05b40f3896516fa4af4118426984ca0bb410a8b9b042726c40c182e704ca0834128821304b20bb430083d506ea05b409081272b4609a4aa692190a9614e4b34837315921cac0f094d8acd3100c20294d98c9a2c4c5a78b9517222c7c5b692c3875e2fe290cc64d1701126e26086a509424f9494d426986ea05b409082e7060612146ac91bf04d2206c20284490cce1a9424d84c925853566320864d1ab1354e09381c8936309944d88d53243218041ba82eb01424a646558cad02da1cb4093823114aa17ecb8a846b080603a4a5fd41b01e94af62378484995b18043268caca433099490c801b00b259a290cc2650c02087c0f892192bde0d44bc152198c020c0c90b8d778e5a32aa6a9c6011915297e6a98a5f1e5a067c79b4a5f832e297a6a9c1a1065132be5e286511825307e19586dd021926c6300923304cb0f541ba966505664fc4a5f812704ca128c0f385a513620f54a5f82652cca049c25185a505da240449a49b1920226cc328898c84cb0dd491a86db2cca4fc415989b1195e0dd491a86db2cca4fc415982ed04ca307c0528d771aa3354c3238d509aef19045bf4c1f86ea0994049863b088a307a657ccab0c761114645846f183f51f411849b186ea48d436b9665024e048409494bf27e20acc0c183d5060626c41168a5519552b26a6c818894ab08dc60f49b1869a125424e849f0b4a063c65782ed05ce46fc494867d0d4648645648a55140a26c41d7980c9593111456492bd126d32be24f867d019232b43268a55140a2b941d8980c995b279c3278ae083070dd41ff8183306e48d2655ccab195e32b46bb524b86ea0c0c2229435046137ee2c28583154d307e11e823090c700dcba4418387fe0dd41818433183e0e5c370924b04d637ec0c1806f00ee218a5dbc5850b062e1a431d41b0f3703d417841839bf6218c1ba83ff072e492c2198c1f176e488c0c186d9065604a44b983030dc209ac3aa86e723821e6c118823f092a1a9431b58198bd21fea6fdc37507fe0e5c92586d906560c0c21986e104d61d5437388990f36218c11c8ddb0462110c611c6810c3d307ec1b92529777366c70981a71bf52edec1c83ff176e4c449114bb7892e1274c0c4bb5976a2edc60f85b518552ede2d885af18452ed65db8bb50b5a2eeac1dc077046160e61ba83ff065660de36c839697d32e2c588857f16192e2e58a8b8b0b022e5a5f0cbe317d215fc5f0566986ea0cac0b6871d29791e6e0f8879aa0db51441594231825241b2116c231045952463a183f92a9624ac142949086ff0dfcb08809f2cd158164148821104a473cb025835834653a2c19c56514c54cee2b18ab70bb24ceac18c669094d60be3af9288b05b170c34f582b80760924c094a1d80d22872c14c4b72bc204e428784a126c9501601e940524ed609e33081b30ada497ca548680b04b012c07580c4b04712c444d889f239e229c45f94b32bc216bc26555ad8956) (ReplayFast.packedGroup 6 0x1b6c10f4ca188062ffc04e843a96d315b42b4810c91072fa429a801b07ba2fa42a083db183e220c61785a5093a1ca437186d706aa1cb41ba81670a960cb4ba88b8d1a4d220e5f48883080a307c1ba87f108763294181892913622da404b8a5f19412da61ba81670a962da2441c01b183e2fa41ba88830e260c846514d2980965742652c01b06420dd45f48c1f0e26328e2a585eb0606328c21289291915328e21d834d04c2322a441c01b07ba0f6c5f48541183e5e941e78375060630b44418ca182ce0cb263ec28313dd220e37384490dda013c4418b8d185f128c2d24c2da5ba568a60fc01b17d20dd42a5816d0a9a0c0c18f85eb183e322a612d7150e5a190a60fcc1f084a46fc3584c1fb02e10ea5f4c01b07b60f741ba85a7025605b400d83db07ba169c977804f17d230661298a5e97d3006c1ed83dd0b4e4bbc027812b0a5e13bc2a385451832125c251849d0ada04345c68be89833006c1ed83dd0b452fa694c971f08ea349a5c6c04f012650425c5c31f03ea08c25b7c0f9011e03a25b4cb1f06592cee25d93909643053408684d50aa12c7e027929901551426394872f16363794738849b8a12126a567cacf0bd92c761aa92f8876701dc1d949a59cf609247b0483f97162fa23ebc12b02d91946328819d03323cea328cfab032a419a284c5090ca205c458887d5162919465b787d516d5142658e87d51641126e5898b6d02e22c7a1fbc9211236243444383f72aa62e9459d8b8f17190fde5b68b29171e2da21eacf7504fe3daa1d9c34d06aa02d4aac920c823f068cab9883f023d0e3600d83dd0d09084e6178c190afe309200dc3750426006c1a6843286e7129424f822c85670fdc1c641838fae2482052c3b31259006e109818306ea328c00d83730ca25abc052871307160cac3fa854f02ce099c1ea40a580360dcc60f86512d5e084c05282b287ab2f142848bed17be0b4485a40a586ea098490d80990126029410689a3134a00ca159c3730ca25abc60f801b194a0d4465183d506ea30b438e849b056530b66458c2d1362084c2a587fb087130b64f28213185a059c90d4c2d87aa328c652835100360dcc60f86512d5e1c641ba96b713ca126c09489b106065e0c919870525325c7a24dc9b106060854bc189bd0be6126a614cb0d0df62c4a070c06d01c130861688afe980b301c61a83b117cd2f3637d870118692f2649395888ca326c410986511792482492984390e2635621adccc718920d6c67e4bc98ca254446a94bb9979a19345e84bb38c9e30b25c7c36d2ba51946328920906ea506cb5b47058c76126e24d86388df3301463e8c288ca335841b98ca51a52006c20189b10426060c6b8921b0ca2153c2a6853b0a1235ca328c10f07aa32843008caf0a9614e45c78bb50ca2306c5dc8c3518421c147a346518df219445e38bb317a63d1c5e44ca1a8363282325c64b18253d1e2bf901299430f541ba82b3183230bc5e68caf1db2152c6504d7182ce35861ba83731a525994195816d00aa1c4c38e8d610186358eb088c8a9ac3015405080c29aa7506cb324d29824e070a1b9cca50806084c0c183d506e612840c681912412494c093801908721c74b3292871aa634a49f04d598bd61fea36dc81b0d610dce4d882130db6482492984390e260dcc3fd4d518bb242ea1b9c2130db60dcc093966524a61c7402787130872152c2f58d53191634a6b0880c49a4f18ec3214caf995e303a132c26521f532862bf8b8f984e30943288bca8db7328c0c18ca50806063424b818900420dd44bf832b0e3a1c4c36d89e51362084c35284390ff6152c29a8ca0803732942018ca31362084c0c1837503262e3c21c87f9003625fc0c4818d065614d4010849709421b6c38e854b0d4a328623a863f0d6335646a8401b971e084c21c87f70326328c4d883d5183e1ac40598d27093e032400a801b1941349e1098b8f08721fdc5c9c68129b51ac60c988932f4a5c0435286810d612e3e0c98ca50806328c4d8821303060f5421c8b8f12fe2e4c44985a72a2e4bf43c186a50d6323fc6938d2921021ac48384d2983363d343588f5c9a4f42d435890d2976f2edc2c085831ac52ede6b085851add2e4e5c78129032603225c7c213087226c44f2837506561c4c3fd4b8b83262edc5c54b23992a16146534b1b971e2e4c59185ad16352e4e2d785b1172532961ba82130865328e1098375080210ca162c2c328920b12650c375046200ccb32804f02d9327e146827898ff100c0f24239880208e4b8a4c1f86ea048460f4c7d87622f8a636c07d09825bc23c9c7d30f250dce1ba837294bf07c410f48ffae5a3d6a194ca5f18da0ca40d188fe98db297c9b64c579f363eac3618fa698830dac7614c3f897a1964b9f4b9b92fe063c5cd97489857457c7be81a32081305660a8b6f075e2d4260ac3c707662d025ccd2d7219516d62da961a971f2e645c785b51639302eba884750982188a5fcc72912031cac3fd48458f261f643e08c2a8f2730d43ef8c2884cb302c60a857f1819084e0c183d506ea0c0c13282130e521c4c1c5854f0a9a0cac9298429242e1fd42d3812104d61e4c9b788451202224c0c78ac91737125c97c4901978a26943248a551821211648089a28f27084c1ba87130656059c923826506ea084c389832b02521ca4181838b242e07c4214826b043e))) (q (ReplayFast.packedGroup 6 0x548c3134265812e006c1ed837524860864064826492ff10143f7843a866b1804021897f145a068c19a93db217928b68158fb9143a40824bfd56d104a20a48e7889f066a4c7c80d8fb9204246bc81543359fa642f487f91af21cd099600d809706ea490cb47854f0a8e153429d816d066a023c60f83db07ba169c39483cf01f23294af886130e4a55dc1c584270fde5c542e5897f01b606341c68bb504c925fe914863712ef19845ec46db998a3d421c6c8e5145a3d5a19ac2192d1e1ca41818b9b015d0a6e3a891ec813345f482581a31f11025e04c8547013204ac977801b06ea025c212816d065a09642a28c24812f0264095837502da0a6c00d83db01324bbc04b812b0e3e1b6c1ee85410a8a2c7c4bb833509aa49642864335812608340278b8d12be24dc2c1896c865b013c60c429b8db60e3414d832d05062eda196c097013215145a2429b80360f6c04c92ef012e4dbc36d838d07ba3e9c7ba829b16a219c45a6429b8db60e341428fa6823f1f545a54097813204ac97786db071a0dd4b08852f02da150404b8a5f065a047c14d89b11eea3e9c6cf82852e2a100c2e78c431f490a6e4d890fd1c2642f414d97150806173c633411f865a006c04c812b2c224bbc1ba816d012e297c94c833527c25c7c05085410a5e137c36d83db079e055c08f97492be2349a08fc9b107b60f3c18581890b9e25fc08f88e5176a409a4bfc9b10b9e0f6c5168bb51eb10cb600d809902560dd40b6809704270f6c064409980360cb41ed81290192026204dc403080a109c5674099964625fc04d832d00360c7c1ed83dd196a0264109854d19150266196812900360c7c04d845d01320e347b2838d0132006c196831f2fb92c8e196812900360f6c061897f0136117418f8099071a0f74bef8c0f1a7a16146aa497f865a04a400d80990db60f6c59180c31ead0ece4bf92052e924b7c24b849d07652c8e36d838d21fa0cb40b380990db60e3459197ef1ead2c8e5e4801b065a0c7c04d86db071a03ec2178b23051633525e4c09b065a04a422e801b063e1b6c1c68bc919c245fa5e4d0fd0c1e42aa196c01b07b62f241ba816d2bd61b6c04c8f571792006c1ed83dd065a026c5e4801b19c60f7433a8b8299cf10948624a2d945a3cba4f7c28513dd338e5e48099071a006c1ed837502da57ac7ad4ce18c1244925e4c37502da025cb08809b003633842138ce30e521c4c5e4971499c7584404d8c8a99c30e2c6454cafad4624b24dcc0a52aa21cfc6654099813626e404c8caf1ac5331686d81a3203d32be04c801b063e32bc65ac09f05da098a657c09b1372322a652c0fd285603e208fc03f023d328e1488e328133026c36d838d00360f6c1e783dd06ea32d4651832d013205b429a812902420c7c22e8b0b194a25fcba495f11c660a8485292ed214d026600d83dd07b6328c19689b901360e3404c81671616068c80d829b205132966c782a12f350cb65a88b010b0a2d1a04cc1670036027421286db07b60f3c1ba832d0032026456488e5195d0386201840101c10cb61818425194a0cb436b8929015d328e04d8ca3168932d604d8b4500360f6c1ee883f1945329612c8b1e99470a4436d838d21f92c663a182b32b4a02924dcc375137205b400d83dd07b6026c4dc854d194620fc5a2801b063e1b6c1c6979705422c62651c01b183e26e405c80fc98cf310c87d4c1f885e0e2a5e4ca5f065926e638987290136006c1ba8167065a013c4dc809f14be5c545cdc427071526e61ba871302ce0cb4394801b06062c7c1c584272d89026e2a7809a86cb0fe434595b28137006c1ed83dd0a960d9441f801b194a026c1ed8365018614e42a586db071a26e492a809d17363e9c35f8f9a9737044486d49b99632006c1ba816d063e04841ed80c3084a1b6c1c683cf07ba0e7c18189b913625c5449c8e6b0542367a4dcc0c306aa2e6c5a489b919462d4e1458fa696935d240f284c716392c6600d837502da0c7c36d90aa86cb006c652809b084a10bc29c854b0db60e341e783dd073e0dd405082ed02da043c18f8b191aee5c545a48cb516a60d9489f4b53873e0f741e7854b0a72043c65a86090a9646a41b2c365195632b452a4b4980360dd40b686db063e10bc1c68b230516006c18f86db071a0f6c5f080c91f4d2c8e89d913f0d8644c258cc01b05da0f6c064801b07ba0f6c10989cb164607ec1ba816d063e0e34b5486731ed924e65a48b5116822d2c60f893916a6246c2d68bc893732d245a88b41169e2c045a38b4b16321d0c3ea955113721e8a486c4bf0909223e486888f171e57e41318c66996b33dc6718cc519ea33bc67587430df657e43ea87691192248a653ccb5257a33e2652c38d29b5026e1ba8129013605b25f0cbe119470a84bcb4be1852244ea5dbc29122b1084e5db821293972f8465189cb19e1328e2c2858319c12c8e6518b230b0615fc5e34ca39936329c2c08bd2983f1f543e18cfc979748141c993ce96472c8c5e549cb8b02339a49ccb5116822d3c37b892c8647006c191812102520f3c1ee83030e5a4af4b8a823717d212943ac8adf14aa272c49c44a5894a59725f4c4a3093a00ca5b4cc0704da2fc2441d6ab1e951b6e00d8c1f17d215041ee83db2e020f3c1ba88830032008401681210a9a14d42a585eb0bca11d45b48ca1031a043436e86ed065a) (q (ReplayFast.packedGroup 6 0x1a042c28b2286db110c34086268463025c5e785f3046a08c4116801b0806101421283f900360f6c1fe812906d90ff629a8541012e1c7400d83db079e0f741ba8303248605b410882190192023c1fe8745071a0634085973a8e8b5c045b743fd83121294616838c87f310141a6854b012e2f3c2f982350462150438e837506060fe40b697e30e090fe62f9871d06060484382436d82ce032407e436584ca323a11cd7a52cf108d6132872d178d08c6049826500360f741ba81831746024c1b68e2d06ea024c0c1826512d225ac1ba8093080210ec0c180972e2a08e411a823106c90db61ba8093030609943e0836d0e562e921b6c3750126100421d81830a82025c00d83dd2e2a08e411a8365063e048438e83030a6a050c516823086cb0dd4921816d0a964762116c26500360f6c109801b07b608b42a58bec84570f741ed8bf3044e08ac4d88bef17ea1cb43df8ce72e2908b60b8826500360f6c1e7822c86472f3437b8c1c845b08b41368c06845b194c1368bc082e3099400d83db02e22eda0c1c40105d610ea0b8c54104ca0d941ba801b073e0f3c13285410126060c0b88701045a0b5419187d30ca6317c58c8c3a86471c04132801b079e0e7c663874318920acc4458925014a1af43b642d5880a170465087b918fe0e4c0b6422d8e02099400d83cf073e08b46638cfd0f820fe4ad9868f0d16329a116c7d31372246c44389270ca631c462f873f17b20acc61d418384ca006c1ee8c6f0ca633ea0b8c58506c9024e19181710306024c2c287f1003610bc3de854104ca0f3c1cf83650cea0b541b6822d183231ea116c6e30dee35a411695531aca222495e892b07fa340a371cced07f235a43298c9c86db06740cc8f4d3036406a16ac2df05aa326464e8c7b18e61bdc95e94910d16325a1b2cbe118c90c8e00d842f012e0854131825f812e059cb47422d87f21a2caa993252a95024e00d8427085e150404b83dd06ea0c8c5598ab506ca326c10a968f02520484116971504be1b8c0498b8a86cb006c1cf83dd0a821ef40c18323079e34943f88d6b1792242413283651acd0c8e00d8265079e0f741918d2b06da194c640436d80360f741e7832314ba296c217809706ea0854b478129024208b43a243238fe2006c213826507ba0c8c6be836d2e2a1cb43238d7a8e8b059c12f436d84ca006c1ee8d7d012e0db4b47865319650db61aa801b07ba2bdc57c8cff06ea04a40908acf04da3422191c18302e21fc400d8427085e1ef404b83db073e0fe43a2836d12122e843d0892b1112554c0ce819906462f44b8a8bcf2d1e08bc09486a101923d725e8cdbb3036366a5e7c265178f152c6474323830605c40cc857b0fe2006c213842f012e0f6c1ba83030e5a46fcb8a823d0646490ca0d923c9743099400d83dd0d1e1a2c5d08b8f1a0e4af46bc4ba1812e006c1ee8375178e34146588215045e097c04f8ba0978f0c0c95e91bf18e90db64438927183d0d961b6854b0e661bec37b8d4283070c0c1ba801b07b60994213818317ce194c5e38bbc83070d94181837500360e7c1ee83cf07b609942a087bd084e1fc40c18bcf18722f544848bd1178e2f4a5eac74507f2249c13687a117e61a2c95e8c32979f1d0c33a8767179a1bdc60d436580360f3c1ed826503060d941208bcf0ca609b41098bf097a3006c3de854104ca0f6c1ee8c35171e30725e7c65317cd0d9648d892706060dd400d83dd079e0f6c3de84270fe2060c5e7836517d62ef41fc954b237e1a2c5f24bcf97a630e48df83f90e8a1e843458c3286cb246c493801b079e0f6c3de87f103062f445ea836507f2552c95e868b179d2f46181837500360f6c1328427178f46fc2a595908307152c601417184ca006c1ed83cf181e05c40c18dae84274af4bc1418382e2303c109801b085e0f6c0c192bd0bd630941b2c26d177d060e0b88c0f0fe21ef42a0826500360f6c1ee839f03062f445e78bc717aa2f4c37d8364830705c43f887bd0a82099400d83db07ba0e7c6188bcd1836060c60e4c318ca630c461a8365186d05c60b88213003610bc2f58c2585be42f260fc01b07ba0e7c1fc87450566554cac487a102de16a463f8c4d257a1a2c62c4bc98e8a221c49382b32aa656245e48c549833194c691418380361ef41cf836d0dee060c4964171981e1fc43de854104ca006c1e783dd073e05c464c8c9d18f6326c1fc86f72b661a2c3478c97257a31ca607c213003610bc04b83db042a5a3c09485eb01920f520b8c01b079e0f741cf817097b3554cac48bc982de16a463f41718fe21ef42a585e918f22d4c0b7817118fe30f25a9cc932aa61d1444589252aa23242109c7f100361ef42a08265012e0f6c1e783dd073e2d4cb47854b0bd6084c5db838d02de2f246328c6f18be2f646384bc997922f863298ce497b326e4ad2955297930e340b78cdb13722f243298cc693731c044dc4bc99236221c329955319f92ede5f38b9b8ca62ef2109c37516a6006c04b92430432084a5a9c01b303617ac5a94b8d88b218925a9c01b063e0484094842f06ea2d4c65a816704be25044a2822c96a7006c18f842f02ce03f476c8b2487ab0f5414182892225099600d809704ca04ac090831f0a7604a42a783dd0e3a1ca41819523169b116421e4b2397c22d4c7b54b1f880a1ee2567c40104725562516c4430892) (ReplayFast.packedGroup 6 0x85418f87bd0e3a0e7c017849d25660b540c7838d0472269c4da89b7133a263c5e68b8f0afe32ba047c01b00e2021c13283dd1202006c1cf83dd079e0f6c04b8265010e01c421380e104620c7c0378211043200cc10a87bd0e3a0c0c0c68545014214e4109883f044e02bc0b7822b0e42194c59c8b2f16622ca437b84cd05fa1d0c496808f11f908ae0b787bd044e20fc5d18b6d17122e4417e87430e021c9c26688fd2aa2023e2f7808f07ed089e41f82268427006c1ed83dd010e08c404b8211043201bc019818d0902028403884272e2a0994217821501ca594c2a285a7014220fc10990bc844f2c3457f8b1518522c4c583892d2d462e3a109c213166a2cda109c65305be2d3a0c6c01b00e2109c1ba83dd079e0f6c04b8265010e10bc0708231063e01bc10c8211042a1c7418180ab1642042c0c686e7044e03e406d946b2ab638720c6cb21021602ac21780f90de615dc0c680dd0ff61d3c94a41719826194c5e24095a17e354485e408f82161bcc2bb87a903d20632037c375003608c418f8097043208540708071084e021c13283db079e0f741818021012a023c036806f15921cb4057864a81c3006c1ed804b019101c604b801b07b608c410c80c900e23d5404dc6c51ebd01c60708213013a006c21283cf04620dd40c180a100e20c7c04b821104be021c13283db07ba0c0c0b8872b013617cc11585a709f24f2490f422d80862a34229422b84221cac04d838d1592042c115822703d21ebca52965282e30384109809d003610941e7823106ea060c04780a100e20c7c04b821104be021c132871d07b60f74181817103c25d240f4818502161d14113824f0eb214bcbd293ff0b0a272c87e86bf21e105c6108817104560e3408684ef0b4d08ae085818d0aee1d14113c71d060652e404d421381c2023c1ba818300e2006c118831f010e025c38e83db079e0f74181843b080605c411584d5042604320b8c219042206245f485a3071903860388375003608c418f825f010e099404b83db079e0f741cf830326de03840b88351069a100c2028401084a089c0108189071a15ec2d393c90a5e08b41fe8938845b0e342bd85cf163624e47d682851eed089e9b78219060602ac2a28483090226f42d383f90db60e34114810b031a125c25085770d5258e441f833518ad05c61ba80e100360f6c118936f00e20c7c04b821904be021c1e783dd060602bc56497e30a8a169c41f91010d8a43c2057c38d0b4e1514057822d1b3501c61ba801b0462025c10c825f010e0f6c1e783dd060605c42978545044e038405597e32e9201c40c489b10b9e2ed419184250a1202ba191c43b080242fc5818c211601089e1ba801b04620c7c0b885450a5e025c10c821104be021c132871d07b60f74047822717d20b54a2883db13190b5622384430b46143211cc9ad13565142113c3cf03060864108831f0e3a0f6c1ee830309aa0434109843b013a089c0c681e9294a08e404d85f30de6093c3d7975685a30b443c98c2685a31f7c3ec8c34849f31142e542398e5a192a113c4d50ada15cc2bb81850a1a4a8c9908bb5108a39c2109c351080659fc0c6850d0aee4c820b8c01b0462025c10c83db01920dd400d823103ee097c0438265012e0f6c1e78213030602842a8872f02e2100c21288cb044d08a610c82110e3a0c0c114422b810e09940508551012e48b41134229a8a212945f48092844f023c07c8b6f24760f2424a852709b251420b8c18301020f6c21d9715059e089c60683db079e05c41ed83dd079e0c8c11587df049e08a45de42138036097c13283db0426006c11881f704be0204043826507b60f7416840e1813a038421d422b87b60f745f98bbf045608e2114c26d181208a45e042d196062bfc58a8c2916262c4458082d1045308a411cc7d5049d08c604b837502ce490a0b8cb6917cd026e181971500de08fa049c75915bd021e043809702e25a3c094854b042a15045a6408780360f741ed8541012e024c0b88215047255dc392968f024204a4c0d810f0a961a04a9c809b0bda0dcca3b816726865c546cd979d1b12381470680871c4d08b66eb81951b7505c611886530a82006c1ed83dd02e208e41ba809706da490c0b8801b07ba55dc2a583db012608640b680c9045a09941e7838d031a323c16a8ca1257a52944bb965282e30db411681710f420d942c2c585052243f22c2c1a314a10d961ba801b07b6024c1b68097248608640b680c9045a1e841c6816f0a9608c40b8854104ca1c741e783dd073e0c0c44482d5194215cc0c7810b06ca1cb42f986f30eb24a6c44586e318f6161464046e38dc6326c65987c716a51b8e37b85850cea1f4c371488b9f523eac3568fa69113152c04b871d00360f6c1e78303031a15d42bb83650e5a52e23d0c37506da025c0b6871d25e21e8430f43fd85220ff23d0c0970a9609942f98c8e86db152c1b647458e5a323a1b6c1290a82116400d831f012e1c741ee8ddf087908d6bcf88828463025c5e785f3046a08b40b880930a821c7400d83db079e0f741ba8303046210ecb8a836d248605b410c80c9013a1d141c685ed1592042ca5285732ab61bcc16a87592536594a3a2d7a525e259e44f843fdae1a41fa1fccc2f14450db611e8237012e17cc132871d00360f6c1ee812902420c7c252981b06da29546178aef155e)))) (q (q (ReplayFast.packedGroup 6 0x2f2156c2ad06b641d483c94250a150d6e1378f3d049a3aac04e811104de3cf483c824d1d5609641ad90730d6a1b1484090832f8641ec2f781c5051a44843278bbc86b70d6c808824d1d5641e41378f3d04b2379c300941d0bde1e3c33b435b894a41d41268eab09060d6a252c24d1d5609bc79e93bf20f6129483b94a520fa0934755809d1f8241e41378f3d0962044433b87830f1e420c83985dd03422bca33bc26f1e7a0934755809d022241e4a9c850a894b0934755809d1f8209bc79e811119e60684839878f2a720974a929080855f01cc24091d884df0934a478eaa849b41e4126907504de0abc84094250ced0d6e83c92c90ced09be13782af8d6a41e2137d06f20f242041578fc100c20d6c83d826f20fe19848fa881d10421b148e788bf2106570457382a50dc50d6e840907904de1bec83f42af894a3cf4126977f20e9093612682ada0fe09be35f9078849b41e401e84a51e7a37446ea826f0ed241bc90a80ed1f820184258874f054a0abc15882ad210219849c995390c021144ae48df7114a227c0688823117e072c09e959b2bbe090412686530d8a1b4c1778885210648943f587f512620d6a3a7d079094a3cf43b4906f242a03b47e084b100c200f4bbd426f894a3cf483c803d0e9e09bc83d81bd20e60a1c837921501da3f040308df72b820ac484086fbaf861b14841426f894a3cf483c803d087e1da4837921501da3f0403084b11bee570415282b104de42043308e03113620242ae86c50df51da62528f3d20f200f412495e3114a208cacd8fc101da4f9c285474f894a3cf401e80c7283603b48378fc10d9b092465e44a5a0f2129433bc6bf20fd12963a7907720f200dc25280bd0d6a42042608829104220948e7882d10be111405c8dd71ba6198433b86310ed241d4a12906f23ea09240048061040a3f0430080b5057a447433e93cd24761a943ad907b0d9a171c113907c8ed341e401b84a5017a1ad48408829113e380a252d079094a142e35a9080894b1d3c83b90790172375c6e9874520f6142c9878827117a1b14573908320fa17a428d9365267212923a7d07901721ad4a7494012102142c3a2c291051a41fc83987218cc259e2077c04101dd1c7603480671f82027475546fba1061b8e948907c8a173cf428582912f35142e79e85ef20f6374c28546d38d8a1a043c290828d9b17bc79e8dd320f61b3428584a48d9b17bc83a8f3d20f602744408037017a209c45e86cd20ee29cc573907c8d9b3cf404e9401110117be1c68f3d1126064c02185ef017a20a444f84510442182c83745efa0f63cf436490710bde227c45f8ae720fa4ba4bcd88930d6a42043629083085e1e14bb64677a5e61a8cbd58fc08c975fcc97045ef9e7a010c1c6889303260884bcf45b5849242ba285c57b017241d4bcf88e51bae224c9d2861b0a1613dcbe893ff03e61a0c284c7790de51296148907e8937483403a82f12c7a09aa212caff05c62c221fcc11302b221e4b5343f78df616d433b873287c30df447d43d9880a4a8a1eac40d2d810f2638183b906250ece18b9251148d0dce36686d309d10db61f08a9a82bb04fc0ae43658e265a1219ac17f0729054e0a995ba8647049c1ed871328dd056e09f815a85fb0f6495d42d58e020c5443e88191192249427486d30ed10a16a0d861b274a14142ce868284cb04c409a831f0389097e32e84b51171093e14781ef0c1e196c8fc88f123e2228c1d694f684730a24b03423585620104144891884630a24736422b9b3a361c72d42278aba17649c142138bd249aa0c6c289278247d20a1c349067a099cb66412ba7de47249474129923a49da090c0692629038601b80e10179047e5ab8b590f922d6a070d2cd25c102968e495c0812f0a94ae0408f80c212c405e960527bd021e30b944280e30184ae4406f8bbe436200dc375003601bc047816d00e2606c07e4071803610bc08f8e2d023e029404782ed00361094217806f06ea05b418f807104ca025c30083db010e44fc1448bb7024202dc0704087803601bc1ba816d063e047c052842f0256021c1ed83dd2f22272a08fc0a5011e0bb400d842500de0dd40b6831f025601c40438265012e18041ed83dd0286047c07082d102425e7c4e541218616220401b90ab05123dba08fce132f3a272a052c01b00de0dd40b6810f17a2006c037837502da04a41ed80c9014902be2ed90f2814b006c212806f011e0bb418183dd07b6025c38e8265010e0dd40b6812902560c7c05280af0286038417582d113965c5403882350e4a03d403b80e918fe5bb49ff868081c35c54037837502da048404b871d00360f6c1e78303240a2f2c564849d0bee60ea057c42f01923d7a052c01b00e201bc1ba816d02520f6c0648f56811f01c4037808704ca006c1ed83cf07ba0dd4181816d025204ac09080c3014a10bc212883f1c260eccb8a808f16923d1424d8faa811f0dd400d83dd07b60994043807100de05b4052842f025620fc047831f2f1d023e0479100814b006c1ed806f06ea05b409480c3063e04ac0878071010e09941e783dd107e0f545a38b0116a22d045a7808f0df60294490888f0a722d12047cb51023e2d3a038c06f010e006c1ed83dd06ea1f5c2d3406f810e099404b801b07b60f3c1ee8071085e0384118831f00de02bc04784a32566288c9168934815f) (q (ReplayFast.packedGroup 6 0x7f604f8bb106c2106a0a0c1fd0fea357c12181411a35090e0fe87f51abe0e7c1be824308660ffc69083b119b9090e59481fd19262e141758d01073e4fc41b283030fea357c09e872915462a7c152864f0c92355c6ad85f319ba0f1c60b953d024651b4382409f8a9a353c04f8d1b0646006c60b81450292314c2e78d470b5e151c0b08d4513ca16042d390fa813f027c0fec13d07c1027e04f87f51abe050438187bd0a9a353c29d85471a8e3514266857f09d2232449181fd0edd027e2a3813d013e07ae3fa83e0813f043c1be8d5f03d60d7c6498b85013e0bb4b0a41eb821e07ac5c281f705aa0dfc12142dd8ece42d216ac2ed0487324c0fc8cdc83d715346a787d91a8a15fc384814103d607f633a8cdc83d71dacad3831282830f0c66e413d8e26346c3888d450e1a357c39a8737027a05046998243073e0eb469083ff086d05063898d1b027a2ec41b087111a8a045c39a82fb0e1e355c3868d5f02820ee4aa4887710fa206491588c905ba14cc6a7857f0fba0b5209ec7350e26346c3888d450e1a357c2a6853b1a9e351c0fe8c530f46234c44b813d1a660d741f983b9166a107209ec7111a8a1c4c68d81fd18a61c346af87350a9a353c2bf853b1a8e1bd409e95cb0232305c3d188cd151216bc2e7870f1aae2cdc68081eb061e0cec86741fd8e6a1cdc3878d570e26346c3888d450e1a357c1b381fd1a66100c21d81eb06be2cba0f5c1eb19b907f63888d4506ce05143868d5f0e26346c3878d5706ba0ee41e4870703fa043c649961117090d9e0a2853b1a8e13343868d5f0a9a353c2bf87370e1e355c3898d1b0dea1b7c394887d1032232449285cd09ce305c1b983671a022c0c1ea8d5b0c8a324a1b9c7350e26346c3868d5f080610246998d21166a55021b3c7350e1e355c3898d1b0e1a357c1b38d3307722cd4303876a86cf57dc19dc3d116623372121c7131a360bec3878d571abe1c045d8811706c20c5443b887d103248ac42388c9124a090c16e85331a9e15fc27683730c0e1db216ecbb10e02137c5508d470aa61c9c266813f11be1454afc85d70be212cc2ae88e10b71090e389953b1a3505061c58d1b06c20bec09e83f302823514388853f0a5a1cec6a78d4719261c9c2d782dd1abe0ee43ee8367130e2254121833a85bb0d844ca8cdd03f20b7420c889510f6233c3688312932b0e7c1db83a1182e34842ce970282830e2c68d83610e12291c4218a89132a0ed466e413d827a05045d8853b1a8d2cde200837d07c21c3c59b8c9305ce10ea59bc64f1aad2cd61c1854d2462353c3ee8d5e876704fc1d942fd82fe102417e476786fa10cc20082d91a01106e21787bd073e1fe43fa8d4f1abe1c0c66e8675166a106c6808c1707a234843a18767124221ec18981f703f255746494b358cea106c60b83d1166309b4690441b8b0656a408981191762151c6a243f187e2106a597cc9316530bb45c24b2389f2169a590d43508f524461b089109637511c0744b198db20f82488c6fd12212c0e396823b06b12bde34f823b0d492bbe30d867e959f32243248d4a95671eac9b2853710052abe020829d01792a6e2fd863b089200ca277c78329f21a04abb861927fe13bca794a8da06e422cb85913a93df01243a048e993de31f44748f6c94bb18941984a5b9052227cb9448e38bb2157425682bd099222142dc81cb01d2017c23394ed15cd2216471888494ab1984264959d15be4b7488e43d5845e0f52528c4df063e5d34be84a2d8c025882511c4810c625952239c72f0e5a11ca0cac1950499286612e88bc93970d0c19f81e8938752dca8e49b9836e506a4d5c5752c7126364c689aa936b1b147ed49ab9fae1afc7e8498f893e19fa495c92b0d01263624f86811b5636a44988fdb0d8a3f4249cc54d015924c63b8877d15bd24b624f868092571de43c58ade924f00f4a64491d8e320caa480c0530356032247ec1b1299d236e340867f0eb6180446d47418c16533236accd31a260ed469745f18dfe1d042f886d491e32294411889b239e32a246bc8d7115e549c2c548e58ae6062a465c03d111f019cbf98088911717642ae8a18911347f4442c8c115cd220e158828b29052206262889b17f61da213bc65909620a441588919000a0004052827690f309ac17a427ba51e20d401b806104f5212e0d7856d24f6524c0f44845856257042858e4685671d0c159483f81b603ca3ebcca311051f56ac995dc8f930a0486847a1849a05d6aee81cd0aca04040ba88328f271b2487a47699136227c23288bf0bae5eca3a7d31710964c7a3a2cdab0e3b409470246fb94ae2352371c4d72c711b4e8718677a2024efc81645ef85c22c22285c06126ee20d4ae0424d849a41e2252d7c503c90d6e01e933d2b350ab603e863508ed09be88e856b0ad252249ac424d849a1b24838424da0f209bc79e86bf20fe0d6c80886b521021b143309083049a537c416885f055a41bc0f7866120f21b14841824d06b640449c986d30c023664839424d849a3aaca478f3d055a41bc14e967d20e50d6e1268eab06b64dcc83a435b86b641dc1268eab013a3f0483c82ad20de578c44d88a72b0218ac8e7871d26ea420435f982323aa41fc83e82a50cc25f4a1adc2ad20de0934755907900e612044e180f11e7a0104a1f90750c16578c35a941d114a42042f7882f0e8a) (ReplayFast.packedGroup 6 0x1f3c86588db0f0a45ea189c33b0c92335c68b8d5b1a620b7c1af83128677318c63b8c830676324c1ae83138fca0ed41fa8aab06250b8e69f8649190d05261388219042e0b8c2728e09190e34ec6a281490c921f3469f84190c7a1e143fa83d92195106639480550c02106cb1c8771282e3e8a171c11f00b2085c02a861b0e2a3e140d1841905c5106e00a80190a32137424b8474883310640f581c902e110663c283df07c205c2171c61b009e3bbc02a8f851ca6394400e80170cf60b8c86587850ef258e420c85532cb21542171c61b009e3bbc7298e51023e086402c8055003a005c00c867b0daa0b8cb1c877100de45ea171c39f1f0a106426e8575038e0b8a20cc50f09ae14642539167095255c424688a887b3334468883b51a590e0e396801d002e184c33d86a7094e1d24187c56f2c7109e62b896388293321c3298d40823f047c187821704f2323c396877700b2013c00e80170c2619ec38a8e0925ba129c81a85590aa20524238863b068205b21bfd035285d09e61878279023e1ddc3c1804f042e0154309872924620cf41a083832c7240d42a985190c760d9e07a8b7f0c922cb2187c7770f0600642c88597061e1ca49188533067a1374b1c430f842e047c13c804f00aa03d45968653170109e608f801d002e19ec13c84a7175638242c986130e2a0ccc96e82f18e52154213cc11f0eee085c30984c90986594c7048279206a0b363948c8e84f3132426196530c36047c26384970eee1e0c10b80550032323c39492312c720d0426e85330b420c3c0c98279059a3e8c35a8fb6859b0b343628f9c859b1acc2ee8fa084f3013cb4682cb04f23be48b894e922f50b2e8ba8ef329d245aa13cc6b30bba45e208fc059009e007400b80190c26186c33d87151c120d9c08f83c9094e2eac13c411f80aa013c07a811e84f30ccc96e859306ae0d1465d411f8cf6186c00b804f1c121ddc3c1878f042e006413c8497023e0fcc16685970a621374b1c834506a20d5421b82f705950b3633d861b002e013c13c849707e6184c08f84a90032180402a8e090eee1e0c01a82cd2c7240d49e484dd0326143c28c92cf05e250748b886b322dd0bc615282f1115222b444e883b08a20dfc9388ef90d663bda1bfcff90d663fda178d40d2ae2578474b42cd86a20b3213cc7150cf6186c00b801d009e382400a8613094e0ccc96e89070909047e3c78279042e0bc485a87830432006424b811f0b3652a421c82e3a44a0eaa08fc67b0c36005c027849707e609e43c1821705e2431402a878f216a0064704836704e2047c1468b4b0f9a1f7c67e411f9e363dec158811e84f3006433d861b002e007402a804f1c120d9c3c1878f04e2085c16782790ada129c1e480f706fe52a42cd84391a6a0b8c86a43c9898612121bfc37f0cf6186c00b804f04f215b41f982cf0032015470483670eee1e0c3c78271042e0b2c1aa83412c7210d4b3d85311a6a43547af82992fcd0dfe30d804f04f238243bb83512c7238f424242e385c6108c7454279859e006470483670f061e3c912827886cf1ddc30987150e52150cb1c92dd0a6e137213cc43904f10b8e14c82d9964a0b6459e42798f1e19ec30d801700aa013c10c878304e2085c01a827921aa1b2c8654279875616542cd83f3050234d413c82e3049631741d08c6085c7317c1718cc084f33c4c7458eb9055209e2138ce0906ce1d1c395821900b2013c10b8055003a00d400b80150c26186c33d87150c0258e41bf83c907e6125c2ad83330aea134c13892a307b24b7450b8411081e0b043ca83e300b2064c10b82ef009e186c20c841b083a121c7488ea31de63acc76f98071de1121e21190391fce42348e5914a8847092c595441d80aa186c7c786c71ee1106e02c804f00aa007401a80170cf61804a0e841b08a2226c45091cf23fa4fe42728e771e2a3ce4aee8f2c883701547d586c71ee91066027805501ed09c63ad87850f061fac0e391bd0756433c8638329087e50747c08f3f1e62121c46d874f26a64d5c27282710b5e337a201c2f7084a42d21f9d30109090f263a3872b00b2015400c83d50f6a54a43dd939f0f0a1e0cb9e82dd038e0ca4bc1437f8e560a6c48684a686cf38241b387470e56085c309867b0e2a0dfcb1c43678e8e184c33d871507921ecc3d58e0906cd0f2633d82170c261c541e48c8f07ab1f9c918833f05910f26395801d002e1b94353829b094d0dfe3a3837f08461ed43dd82dd191d0dfe02c8055003a005c1b9837f0f0a1e0c3f38c8f0d32129c2ba81c7065205c21bfc74706ce0d3419f863b2462323a1b9c017002a130423a84d728310d9ea9b801d002e1cac3db829b2a610cee63182e119050cce397874b0dc50c8e4e1845a861f35244de8ace85bb0d343d6863885ab12ec2ae9340856700e427295788487407c0d08f50827b407409e8f2f034a3d5a0b2c70f0c3d056e14890f482835a540168164827b40747a7413b899a056c46284ea813f04f41f081410fea357c04f8b8519ba19d486890cb048604ec649424385da07f636490b482770b7435a82eb12ee434a04fc7f91a9e1fd46af87bd0282027c5d8842f03fa346c1ed83cf182e337469085830cea1d0c3b589211236248c4bd888711ce0acc1368c531a0217842d48b8501b604ec0f1833302de2b0209dc5e10b522ffc07d813b1389))) (q (ReplayFast.packedGroup 6 0xbdcaaf813d03921fd4bc140f387060dcc0588785023e0164027821700aa186c09e81c901e60b3402a804f01e90b3657f82f70ca61fd458940f381e60f6416690b687b330ac7f690b50496515a1c1c373009e186c7604373844e4efc300941d023e382411380b10f0a016402a80190326069c1948dbd059652a2113c0b10ee21e1408f805900aa006430d8601044e372c6e490492c720c4ca0e4227844e186c08f90da859b092c14c8b24844f1804a0e811f1c1202c43b8878500b2015400c81a11c960c4cb1c40b1823e016402a80350c361d6c11d80b1044e45ec8c183d91f1d089e11d861b00aa047c02c80350eb61b148ba8f8522e6176c11342cb8e9626aa058c23b023e016402a80350eb60b3405886c51f3a3e6c79a855d0bb60b2a1b3c4ad1a3d02c67d88fa31e7602c47d542cd8c0200d408f8451114a20bc11d861b00b20b341b390f12ae641842ed905a86cf114444f88bf06ce505c3628ae720d50d9e369835f8bba43ea166c6011c120164a0e82cd0346408c300803508a2227c45f80590d6a1b14573902b06be41aa166c601006a047c228889f117e382487886b509961b1425691ab06be4692138c6c5218908ee04c804f002a186c7048383090a12fcb714099823e016410b8055003a005c00a86130cf6026411d8271059a0cf41a49231191e1a9c4de84a70b7611d2166c3670ef2085c04c823b059a0064b1c8383191e14fca17436780aa085c02c811f013208ec13882cd003a005c00c86130e2a1e5437587490e9a0e0c2df973d0652071c6088649178908ee10b8099023e016402a823b04e31e143f982708627064c1948575295109c60e4813d02e108ee11d80990bae047c02a80350c361d6c13883671f0a3e6c1898f9c86cf016402a8f3485c70eac2014271847602642eb811f00b200d430d875b04e2089e8b99047044e45d2138c23b0132047c1388219009e085c01a867b0c021144a0e8e091136064c453836707f60b8c315841d06e610642548f032c62462a20ec23b023e467c359919c85c7323c29f854d157a0b8a1fdc11f00b241621b3c601282e00d422888a51046226c8e7867b1c1208ec1388059009e0fec1b98e9d06ce106657b89bd0d3d0fee20c823b0d660fea20cc05920550fee02c90608477026408f85ed0e2a085c04c8055009e0fec03f87f70fe6323c11d82ef01f908ee309955f04760dcc4de43d9a30e0f6482743fb965a1b14364865317021fcc0f582f721890c4e2ae82cb89ca161a113c55d03464e0a058c4e50aba17642c340998162013c30d807f044e0d7c189805900aa00d43ad860101320fec228889f117e2b9c75394171d090266058807f044e0dcc1af8313023e086402c804f042e015401a861b083202647c48f331f0615742ec84ad15ce11046858d13117a044c46b4099813217642568ae7159e3de445d862b2e2e411204cc09905950b3639682cc86e7005c33d93012b3e0dca20cc07f06be016401a860108a2226c452889f114e208c45f8ae711961064a0b90551b9a0dca20cc35f00aa36841b98f9486bf09c433d83830675089e058831300b2015401a80150c361d6c300835f0d6a089c228889b114a227c4538823117e2b9c20c8faf2c4a232c7cc441995ce505c32590692c4a415a113cf8d209a60d40d1916f044e58948c243fb9cfa3a8c77983d98346089a1afc0b10626016402780550c36180435a8e891dee505c75443138162047c02c80550c36180418986c50d6a41948c08fa9235650743c281a122c50c4e058807f023e09c410c8059009e085c02a80350032184c30d81f70cf61c5430083130c561cb41c183730c762bdc24b84c921b6114444d88a5239e229c41783d925163e4c82991931ffa4c3c4ff81932ffe0652189c75b191e1a7c350873103d612a426284c109920a94567831306be3e1c778904922d23fcc92294e924e2044c08a870b10650d7e228889b114a473c453882306be0f6674a8efd30463c2a1afc8cb24e23ff2058c11f04e2013c01a861b0cf61804058835f07b21a7c35084a909920a9480191731e061144540927087b30d7c058811f009e00d430d86010c561cb473091731e060e0c228919b1136229c1b9918b096658c21b9c0170cf60dcc980874b2c710d7e058811f009e007401a8017002a186c33d860106be58948b98f03233a466c21f84510972226c44f91cf251e197480188b10986517a1afc60122e63c0c8ce8149231502c602c861b0162411c058835f00b200d43008451113622948e7882307b247cc82f43d980b2013c7528dc304e2007401a8017002a19ec1b384a715ee1a7c19994d886cf37146e084a909920fec7dd435f84e201640278035002a186c33d8601208e370c752905b08a258941c1889b20a2229c6f4905f0677131434f4149a6fa1142058c11f00b2013c10b8055003a005c00a861b0cf61c540a4850d09a61344253833b06be45d47c28eef097e131c26281a322ce3fc48bc862d01610d7e300835f098a0d9a1afc601263e226c453835f2be2131c78291a31bd246321afc60106be58941b3d4171f390d7eb298366867719ec38a861b029209c410c821700aa00d4300855d09be1d6c19d85db06be1e1486581a507b23e1446e858c87b355ec98f435fa2f63e8c98f81a32af50cee6448d131a9e194c6a6854703d62ebc69786d50226) (q (ReplayFast.packedGroup 6 0x13a62a78a64876728ac2748a7507a625d43848a6914ca14dc536860b07651c262a18a648a671f6450043178fb22b6217dc14905f60c5a049c49f093a0d441ff8092862f1f1c3e08af085f70bec18b854f0a92150c4c4853715aa0e2c55a8ac7148616b409f811706c2237c42488d2862f2a7417dc4e902921f0c17d8acb09d2152454942fb8e7e05243e1872307a61bfc18b854f0a92150c4be853707162a9c55d82fb146d0c5e0a487c3062e2a3c29f8a86862f1cfc0a487c30e462a3c1e986ff0a9a0e2c2998979145e2a2c17dc4cd05f6182c30195b1062d0fce1f9870902921da43ccc549153913a6b3b84e887e70fcc0a4478d882228e23b7c7270f9a2a0a3b6c70d0cf719ec36a47698fb61f9456a470b8e164b123b3c65b00d254d2246c49d005e063c246818a8e9f1cac3a3874b9c122b7a39dc449088636d239bc44908860592393c7e50f9e2b6212ac7e504a91c2e3858ad90f962b42385c7e30fa22bd2384c7db02910b2e018801d0596088a383c4432149189e22484430e1e189a382c4490f311c0e1ee92008e03127c24a840188025dd2338c67114091bae00e80c88dc71f4c505448d8b82285a1e9c3d30292110c35e86c522ed0c86656848c83f711242218031003a10f430f8321043507e6a1881f903f628ea326cae90c9a2b72296c52d15d10f4e0a483d308861b1c36291468dab1cac3a38ade8277045c09d46d384da2962368c57f13591a9e2218445014612122f8c443088a435a2f0c443088a393c3168e588aa7110c222915d0c5a4582274c449088600c400e9561090f1c3c31240a78a9e029a1e9ce09093e19fc24f81490be21a0417c84e907a6111cb1c85e1090d13a622186b31cb1121e17c8487059700c400e82ca890f127c0a485f10d021d3422284490c6e13a424386a70aa6191c57a45538f8e154c52c82e704da287a353cae90f8e2bb22a9c7c70aa51a6650f87d3144119ee19e86df11f5192e54c85ff8ca627622f8c443088a0f4cbe08495093e5674496898f0832178624f844900561254965874713b90f4e0a4849f088612542f083d32b3a39621e9c443088a393c395872906ae1cb424e8495005e18b45748aed0f7e1f2c3cf8aeb14ee39541e983df24ea0dacba445e19c120fea037c06f21b517362df8ad10fa62b522dfc7d90fbe2bc22ddca8f0fb22a72275c5d723b913a650987c71415121e24387cf0fc22bd2243ca830f8e29ea21ac3f314fe1f4c53d43f38fc21f6c57842558fc22b420a4c44321c6095421a83f31d1600f42438fb51b4a368c22284eb093e111c24a867f0d020be430096390e8e10640a48fb687e7121c8858e0909d209544fd804309d6127c33f860108a2226c45383f31bd21ad478444e98886111412a848487e70fcc1fd97ae890f13a4974848684ab111412a90ee88070e240b9425584aa435421a8f5f0806066c0d09083205a069cab79100880710d47af844321c6127c20e85be84ab10d487c807f093e12742248443088e00bc7af8e2d21c616ec88082550f1a40b42e68193080640d42d245cd883a3f6cb3c942a8b7743e421a8f5f0886438c716807f093e4efc81685bb049a0674c0885bfa83a3f6c300867f285516ee00e802f02ce06b41c9940f15bd169e3d784188b2f206c4b34591a39e229cbb945878c8e154e32489e68a5b194c4f1450d8c8229da276c2330c7d13ae22290ee89d33d7c21ac43521f1139e4199509106912364f0865315c1121e22190e2886b110c87186c9218a007421a80c501da523c767898d007a121c228860127261ad48864487888a43bc24e849530461da4883447188e227e41d48a2a88e30e8c1d089f288d7194c4b544358d7e442a211c72d06a20d54395926687e7127c24a83f2883b010c6664403893e12540d08195252a43521fdc49f12550fceace8e7487b3110cada4399898e02d42b8983087070a2c4304373809a03c40d580c28667057c9c24313827e0dbc520873286130684a3342e389f257a2166c0b70ada5062165d6772ac108ee46b88bc844f01cc10cc481286d085e27e96ed2d3a497208fc7b129a903ce184810b2c7102c61a0832b2b5d026607980b10f0a026408f8059009e085c02a8613043215243fb813d039203f407a83832f0508660798099009e015400e80170c3619ec10c84a7079203d2079c11f01e602c43c28059042e015411382f7027a07242128f4c844f02c43c2811f00b201540e486130132005c33d801d01621fdc10c84a70c36013c1f982270fea047c3c28059042e015400c978329520ca2113c46b0c6d0866300867b0c36047c04c80f31c1202c43b88785043201640278055003a00d400b80150032125c2ad8333090a08ec23d872d2c720b2c18981c7244a089c228889b114247348fe82cd1e6e3d1495283891f010b3646d93f909ca3cd42ec8f38844f3e147c48f871efa17642ff8be281e702c43c28099023e086402c804f042e015400e8017002a186c33d80f30792129c11382cd01c65f141cc813d03920b8c2198343068a0cf411d82cb03c90b36113804f00aa03f2113c0170cf6007430d804f013203cc1e484a70ab6089c05887710f0a047c02c821700aa00d400a86130eb60b342428e09027a4094b1c83332706134c23d85d706e60e0e17782bd2abd0dce3fa842905d610c42aa975d16350b363c2920d27ce) (ReplayFast.packedGroup 6 0x7fc3b9877f0f0e112422383030de60d1448e83d909fa107e394886487b31274904887e86ef1d1c386939883ff007406282e7014e112422381ff059e255420f87290e1a1c9c0a487e712de38241fa86f312621dd439e874d12a21cc44a68377246a0bdc12c83d8883f00c4017801d004a257c1738955059e029c4b587e30292107c4a683030e321bfa20fc2e712aa25ac1b487e3014e5a9c48a8897236e231c49d895105fa24dc1db841e890f432c243841e8e630e8446390cb090f434444886af240d0fbe1fa83ef14c1095612a8a710fbe29ea0ffc1ff090e1c9e3e889608e171dbc3938a70890f0b9c0538449088e052424397470b7f38243ba4487890e07fc0538449088e1c2c182874d0b7e1bca385c74f0e160b844a2470ba16a25141d18950890f07fc17380a70e62121c0a48e090dff1b5440144878e621c2a0ffc0a70e1a07fc4b5896102920b9c3f1895483ff121c0ff80a70e3225320ffc0a70f020724386896b021e029c3de87150dea0b9cb5386ff06c6242c544831503fe28141da8a7483ff07fc4a247dd8892111c3ba87010de51d3e17389548e170b9c053874f0e15121e3ee8e09006200bc00e802512be20fc3e88149014e12742248447092a1dd436a927312de121c70c47d185ce255405387d10e9e25ba41fc2e712aa029c3c0870d02921f8c4b547dd814e127401794a90fb92066018802f003a00944af80a7093a112422384950daa1bcc4b79273090e433a3eec893126d1f6e1a2835108651c0624e802f0e9a1dcc0c788928d1b1f343e38ad08b7f1ca44b545b18892111c29683210e5a13b438a92488a4f1f1c3ef8ad889db112422287d30c6d11ae386896a85cf029c23587470e560b9c1208449088e382437987150e1a0c82235c46b0292029c4b787c703d625aa235c2e7014e1fd423544878a4e16c2173c0a7127e0b9c2df84ed12de259c34687f5090d1a3605381490f8e2b144b542e7927e1f4c38082e706f2029c3f5843a85cf127c2248495088a0b9c34647a38d1e1e8a1aac355069224c23d9d14d0c5a4552293c5a90b5a149c4ae41d18dfa1bfa053c1d1014e25aa0e8c1d10f651f6624f868103f50ee61dc89ea8a5b161c29642cb8596161c4f145b18b6224ea3e9c49f003a00ac0128495005e111457b8a9b0d3d029e0e880a68f97206c32645978892111c1819090862725d45158a7b14da0c4c53441d1889211140e8867312d6191c2cb47118e521cac3fe41d183a208bc4b287110c82259a326c64d0f8719043238ae08e2311245cf41d1892a127c0e886a509da259c32089650ce6121e323896a83a325b404f81d10fde25ac243849f08921254222868c890f121c276c449088a13b2346c81b0d45121e323896683a3252c704896d013e1cac224844703a21eac3d486f30bd2255416d809f090e1274018801d004a00bc402895f03f21c444b3859f12b61a342bf915a83a3252c4aa82db013e1254012920d131a121c85f849d00620074012802f217625640e8880512be150c2cf809483a3111485c8443216e2564c1187bd0bae1fb42f5853d0a965b7c4b590bd12b624cc0e893b12a891efe1a196128627045c18946ff86c6579cb534527888e11140a885268c3f112422186f50dee1bfc30f8ae08f770dbc39945c98766111c22281510a4e17a42e442fb813e0bec57c4673893e1124221870f184519c63398671141d19ce33a867315c91ed636c87b6890f0f6422284490f6a206c4b382590c8e19044b5848712c91ed63d9896b014f0f6400e8025014d1ece329893e814f029c05547a38d1a2bb2345c68b14350ee64e883b913a91e7e3248adc890f112422184868597194c165448d8ad2123221ac04508691e36250952087f70d2c1fd4093880a024a3b7c5d70edd0cce08183328ed30a04aaa475385d620fa12fc44104bd0a166fe828485371cac14d473f80e6302a384c3bd18951b8e3e797e08da7010c22846998982288a31ec37d12fd189e2f294328bef014cb4841eb8e1a07aa156c4c1055916fe2029704813f1d6c04f45bbae8e59c209cc4b70271020e00080828a674734a8044e9a92a527a246c6e92a3d10d614e93fa87f70174a77416b890605aa1f9c19b29750ec62fb97c6862f027c1f98a7f062e0bac4b643178292027c56a85bf093e125422286a30c7a2b940fc864f13d507e622484451035027e0a4809f0b9a05243e981f88597112422285870c762ba20fcc149013e0ec434c82fb03f20ecc24f86e30d0219d416583170da50ec604f83b307620bac4b543b1813e0ecc0a482fb03f2101421d8445089246d457483790b0d0c5e2028753073a0f4424642cba38243441d88a5883f31f4c57a409f862e0ecc1be82fb013e10dc20285491545027e18b8549013d060e0fc89e113a207fc4e4409f87660bec04f83170bae0ecc39483d30292101470483fb03061bac0d881bd036e553c16586270d7a2a343058a9283070ecc18b837d12fe10d4274895907660df418b8025092a060c07a80e916321e32274c01d004a24e221ac2ed12b10c5e0a485bb0a9e150c0a4831707161f6451b431786160ecc1be814905f60c5c3948405086e38241fd849d003a00bc2cf81350fb22a9c4be8117086a1d7c29982cb0c4e40dc0ff8aca886b1af483143b387e610d4274870907651c8e0e6824c8e130e2c21ac4350291)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc418b865313d607e411f82fb845e1a8a08bc3db07a210bc3f787bd093a167c1cf80a70c3e0bec1f78a3f07b2418c12a81170fb22614051961687df1ef424e859f073e0fbc4f9867521f90fbe22196a712162a2445b95b70ed607dc21e867085f72ac45188a4f195e5a9a105c2fb0c3e0fbc55889fd1462293c33a96a70e86082a1f7c57f09ca2b4451b96a706c61664b5f42fb83fe029c55a8af11486139432981d113d607dcade41fb83fe07ec1f78ab5136e160456a41fb8126060c0a487ef085e07fc24e859f03f609542218601087a5074a0d8fa70d823dd20fdc2fb030605940ff849d0b3e029c24f8443092a00bc1f8843d28360e340c581fb03f2028c3a986a287e3024c0a487ef04a90bee0498183029210bc3f781ff093a167c17d831707df37ec36889a6862f0c5c8ac86b7234d0c5e36086ab22b50bee22484450c6e2bc43238aea829310140ff81490b9a18f41f083170f69060e0ff892c812707fc05382fb01261fe40b286a709da14b2049c165014e110c222809301421212049c1ff01261fec17d409383fe0bec39a81ff0cf6029c051809303060df4394849f093a0fdc219892d194a0fbc3ac874a87df00741f8418383fe029c24f8031003a03c404e86810e6e088c338818302223db2049c729093e1274181871315be1d641e7809306c90d1e3cf89e084db0074017926c81270df40538031003a00bcb8e81350e2624b49f88705012610cc1768dda84ab1124222864d10360c8211fc0a305da099a0ffc1ff0b6208fc12a870b0291095611f85b103fe0954ba3834707ea09b43b88931076e01fc23890ca84db16c40ff823f04aa0594053867b01461c34018801d04da1c1410f426d8b6207fc11f825507ea0594053867b01460d1c136859d27e2060c0c9847107dd0fd6182874d0c950fbe05384452236432ca158fdd083a1b247b180f121690d1e11f85b12e8e112422385be847f08fc13683df014e0bb41bc94db08720d1c219423f84da0f7c704823f08721f6c49894da847f16c40ff823f029207ac1fa423f814e38240b28443088a19cc2188429092a07fc05382eb0b621274018802507de17442e58dad09da08fa1f7c44502ca110c2ff87f5093e029c1759725092a07fc352826d02ca1274224802f088a03d41f7819117fe0d4c2a743ef8fea0f7c0e287730efe1b5456f426d8b6207fc053849d005e16b429f83ef04aa382424386eb05d610bca54972504da1c0444988ff0efe4ba46cd8ade84db264c4cb826d1339153e31f852c890f16b4a6d43ef9c12192c3a6873d088e1ca429f84490eea1fd438687bd0b5a07fc053801d019232943ee82cf1376264c4d0899d07de0e8c243453f8b6207fc0b2849d003a00bc0a483f50e521c347048adf0a86153c06485a1026214fc4dd87cd135916b62d881ff0b5a1bfc0a481eb0e151bfe394868f9c1224c22d6c5b103fe029c24f849d092a09541fa81490f061e1470489310e5e49ccace87db0dd60bac5dd8997137626b44d4868f0b5a39ba36fc06905a91b5605380a30e5a14b2346c6a7014d16c60b28443088a12140b280a70146152470485b08cf7110c22284848ce703c4242464b8e521c3456f45ff813a1212238c47114921bfc513459d8892110cb8d454d80fe38da0ffc165014e1a9c2a68e0903fe0c82165ca9b0595153638687e70cf514fe24f8495071a4a5409e4527a5aa432a235c1b101910d1e1a8834712610fde1a3809286bb1cec2218031003a0d721ecc3d915e10aae155804328050fd6346852715e9095612a880302910fc61e880c8876f112422383b685b70b6c1f843d98cea282a1aec21b087907fe38a86d482cb0f64532816505c227ea0b2c35d151e0f6453287e50292059440088030e1a2a8c1fa97470892111c70489310eea1bcc39e874d149611ac243416587b20d745478a650fca052424f81ff100a0594339867c82cb0f641ae8a8f14ca1f940a481ff100a1124221816515260fdc32789d887ef07e43208a9483ff38241ec8a6506ba2a3c3f281490fce07fc36a43d986ba0f641fb853f080a1fac8f08e090daa1c5c38685588a7f0f64551835d151e1f340a487f50c961f340a487f50a7d0fde1ec80a705d628544fd972504da292a1ecca9d013e0f643f7864b014e0bb424f8b9287b30fdc1ec89d887ef2a7404f835d0ff607e433983f7152911ae1d189fa86bb0d74235853f95321124222864710362a52235c35d070211ac54e87f3246111ae1ae81f9152a1d6c33983f78c822a4a1aec9d90bfe2a641ae8a9d013e1fb41ecc4ed0c922a521aec5ff15321fcc0a4876d15461f3c0f58a6485cf0e8c85a41ff8892111436f87150f9616c2053c35d029207fc17380a7003a00bc1fb8955129a0f643f0896b0a7e1c342a6895b0daa24cc09a81171b710fde05383030e321b541ecc35d02920b9c4aa87cf12dd0d761ec864706b90f660ff80a70fe625aa1dbc3030e321bca1aec1ff014e1fa4276896685fb0ed485a41ff85ce2554018801d004a00bc4af81ff014e1f443f1846a83ff07fc05383b70b3a256c224844702921dfc3b983d9129a0d7439383a112a20c1417e92370de624ec4b7872f0e5225741fb896a8e4f029c0ff87730efe1e1c39843b783fe029c24e89370b421c5c39381490f0e1dcc1ec894d076e1cc670488188dff0ed44fb43d9814e) (q (ReplayFast.packedGroup 6 0x4382181c6c905e31ad4861423f847a0c5c873830321ae08fc853824904da00ec330967921920c847a9829d155e4f7c416800910be080417891c68643006c18190d7062e439c11f90a7049209b4164803b01665f6cb19824d2efe43a47e784ad30250c0e18b90e7047e429c124826d0c16249c1818f530d7e0a74875872121910c5e13682c91c0a01fc35f90eb0642435c18b83471f9d0c5e11f90a7062e3d4c35f90eb04da198412494570d8a069c877967d21910d1e00d93932a7202d415e84c92ed644744e18749137a52241a98341069a15d40154321847e429c18b8ae31ea50c5e11e830321ae02cc11f90a7049209b4164803b1c0a01fc9c9977f13863f3c874959b062753f4573430384da0b2411f90a700761b34af18fcf114a2a444119312814b0ac4052933085e318041888a33204108fe040823f090a0b2486b82f11ea64ba4875803d06063f3c07a88f1168a1b4c14686c50c024324b1090ee86070b24136823f21ae0bc47a992e921d6198404084851c0a01fc26482bd25ea53542fd8303219247041468cc324ee0e2441386c5049a22f487795db09de43a457390e686074ba487586612cf2439c9df902105f35f440ff945285e308f41648081047e121486b803d1c0a01fc90a80ed1f9e12c40308df701a60a9415890ed272654e4300861306b65724362824102ae43bc17787f50ee21fdc2ac81490aad0b6e36290ee85931b2485c426d8d6a43b212ac01b28364e9430d828501660174330951d073219f499c938906da07cc111423f8d6a43b4a12823d8d7e43aa11bc09d18823b32119c0f51601082e207869b059107fe11989bc83f720f4b5941f98f065eb20e8c1cd097606748e84165816e15dc94e415d89ae1364a0c89b282931c6c95b4143a8521e3cb4b413b878a0f045a840a7803608dc11e80328063006c20797b0805f006c95198090f7100ae0f28b1a804b4904126401d88fe57c200dc13b00360f4c00e80250fce1fd40158a7509da143200ec025082a00ac09d801b07a61ca424f8449088e19fc017877500360f4c09d849f005619fc3f38165014e110c27687d3003a46240a4826d0146074200ec13b00360f4c3f384ed005605940538031003a050c10f80a303a20c5c50386411409050e09d801b07a61f9c3e983f508864fc423886ab22c100be00d8443003a395cb1d8e31068e2812015c13b0e1a0fd4394801b07a61c143b882f9076e11c2012c025060604ec394871315be082c00d844321c2059409d85430a9211242228637005618b412a402b893a167c00d844315d62b3455686ab0afe24b48bf40258276059400d80a7093e110c018801d092a111401286810e6e00ac3388223014607448b68ef522521a8c247918880570524012c13b0e52006c1e98449003a00ac012802f088a13b454d863706921e9c178413b82ca006c1e987bd093e110c2228143064207fc0fd815d0e5a08fc2a5867d0ffa594c29887a7090a2b7c2cb80810a7a1bd41898bad06aa07e44c28a3f02762ac20fcc15d0e5a127c0a181ff0cfa006c1e983210ffa11140b296530f4e165c11f854b0f7a110c29e8485010214c40fd8adf0dea0c4c5d68ce903f21ccc48a88970ca627341dc82da86ab059411f853102ba07e44ed8653158508fe0ff8321003620141e9415d83fe0c8411f816500360f4c3de80a7088611145748aeb14ee1bdc1b484850e66020405089131302211c4f6815d1382172455f41ff8286006c1e984432f8207fc49843218286006c1e9844506de0d541be81f9137a0c821bec0a706fa0bb4296437d80360f4c1b781430f0a1f6c347436f925a050a18bc49f092a1a7c00d844304da0c5a0a1c1430d1a05921aec1370a8a04ba11fc23f0f850d1e00d828b0e0d0c5e147916085f3006c1e987850886390c7228930847f0c5c00d83d3093e11242218447092a161c34082f90e2a1e1410a823f2b3a1f4c49887eb246e11c4721423f80360f4c3c2835502ca029c2f0855312620c1419e823f08e10c5e0b280a70d4e0d72178c73515bd0b2e39782f084db1e8c3458a2484ab006c2f8420b80360f4c3d387d283ff110c00d8dfe83f7006c22197c08037029c00d81fb014605920fdc67b02c90746174972e83071764b6f409f89565ecca7684668037027c0b2801b0a920c8200dc1ff00360ecc388809f0892111440288010e6a052431d863706921e9c56f4149868e190432789e2813f05940ff80a70d4e127c340835c8037006c0ff84490886027c496921e813f059412a85430035024e1b783f88037024c00d81170306029c04f82ed02870d7412a4117880a0df43f78436813f006c0498405003a00ac012802f088a29e4219834106f20b2a00dc1830126101439581ff014e127400e802f073e045c136837b0292027c3de87ef0fe210bc0b2859f0142058400d813707a206dc105814311d2098c76c89c88287127c2218031003a12540a1821b06b207e417d8316829307fc08b810f0306024c00e802f079e290c09b81fb036e052450787bd0fde10bc57888e903ee07421e7c11704da060c0ff849d003a049c1e7873b063e169406489b7240a2b94338979b2fb9045e049811703f71fc404f81ff0f3207fc053816515e21a9c32989ea822f0e7c0c1809303fe029c24f849d092a167c0a487bd0fde10bc216816503f60f441ed820b022e) (ReplayFast.packedGroup 6 0xdbc2659423103a229c1ea8a092ae21cac3a38497098a143ca448e7309e213746ba8107076d125603f8dab2846270c4108db31fa90ff633093932a7200ec255807f1c263f4ca11824913860dbc40e95cd21f65d6c265437daefe015c0648443091e0df401d84ab00fe389ca1182490d8a2074ae68495221a229c0e584cb15ce55c42eb91050a1e173c92d87a90cfe59f43089489271250bcb7683b78216070a1b4c285007607dc11f836906ab437c62d835508a10da60598285007607dc12a823f09560edca9c93930cc21c5431285f32ed612741b4836f09962b9c2ef83fd093f00ec366436986d23f3224ec03b21b61b347e943b7850a08fc1be83b70886126e247803b0d9a4382221c48f1fb10ede1428255047e0d541db43fda1ba04e4871436f8036019c45d88bf14120f544108497098a1a5c3a3808904820dba1f8c8bd117622748e788a708a24384bb98fcc876f1ad407690e1018a4ec4029902a86df0bbc3f58b1e850b1afc142429bb0060932142c29b050a0edc11f836f25ee3d6ca0094e9032612ac14690d107e2132c36285d722160fd63c38b2287e30a3486881931c4212ac03f88bb117e229c41095711452143c1fe856d2cf613e4ae7877b0b490dbe14d8285076e08fc1b794251eb653a4a0097bd2f36559c2c2436f85360edc11f82690d6a3d74884983506dd0a6e35f83b7050a0fd4a1283f1053643f21f8c3b704aa0a141fa94250d8a442cbbf8fd71c4201740648193016601fcab481b9049a0fc4814429b876e095414283f5284a1b14885977f1fae388402e80c9032608fc255807f053640a401c84432c02187424a84cb15ce175c88184c502721eac250929b0a2e172a24ac8bb117e229c410888e8887388403f84df09e213fc445929b08850a6e1db8255050a0fd4a1286c522165dfc7eb805d0192064c11f8067095601fc51989b90356187430a824d2eb2125441988a9117a47549dd928b2ae2132c15291030c56143c2eb86a105364d9224ac5630882213445793290cae0734221c13922050fd62248285076e0fec35a8e26850b08fc1428f4b28025aa435a90b129d2198436290b32f8659f485581a721450a161db823f09561104b5e83f51f8e0fe402b80b31bda01fc9c980c91386064c8568285047642aa142c0570192064cbed87a105090fde3f5953687eb0edcbbf825487ab019c8e788a72b825be494543b7847e12ac04083d5090a0edc8528f5129d250040c986b521c20a4414690df218e1984b3c90db0db60674514824d103a2084b4589f5114e22fc2a3928b09961b14323858321c61e146ae43b787aa095411f8067076e5b1c35f81110d6a5004362840f22160af414690d12ec20904937881f103a227445386d30c824a2a1dbc3d504aa08fc1fa86b5076e110c24a83f7272512562558f5d0d8a38a488684cb090f175c0fc444380ce110c24384950c92190493793030da51256033928b115222b444e882326661b4a243c66109563d5c3628e291ebe132c80a8e2302723c62221c4ab21fe3d74a7486c51c5260d40ce8ae70326550c886902b049a44142178785063e04146bf88e487eb08fc12a86b50d8a42c485997c307e90fbea328b1a87ab095411f83d5088611c4059806707f2015490a956901da093435f803d00fe38847eb86b50d8a37dc207910b27760fba221c3d5088611c635f90de888708fc12a83d507f2110c224c6b5081d110e35f8442888f0af407684c90935110e01e8067095601fc71090fd0d8a38a46fb910b15ce440c26284431fae52cc09c81cb088b12849404443857a03b424d440f8d7e44221fcc6bf215d0f560598255047e02041ea83f9242a0154b3a80ed2ad2121420786b50d8a4384214d7c321c5103e00d824d095601fc35a86c51c52132c20796332a725f0c0f19427244a441c6278fda881f389c277910c87f31ad436290b12f8642ca1eac255047e12ac220808107ea485402a941b01da064c24286b50d8a0f5486d8fcd21c2438c330813921ba08ee2ae8ae70bb208ea1eac23f007a0f541fbc60108a2226c45288a71046232a1eac23f095638a426585d700ce00f46fb93932a361a149cb90ff2eae3f6457386b1296644141ea88f487eb12ac85590a50d6a1b1471490b121662b9c33090ad0272388c7e3425584aa5b621f8c1010faa0fbe2f3910287b70924493425584aa1b241ecc6b50d8a430c1e9d7c321890f4636586bb06763d7488681f9050613aa142c3d1050a54446dd43d1a03206e4a6743cf8356093212ac2552db10f0635f90c084ab006c11f825507660f043648f4d29d2508c24780251042430ca1688bf078b2b9c85f43c1847e09541e083b30d923d3485093a50a0260d480d43c1847e09541d9808101fa12ac3648f4d216e1214a748e290d8a069c26590c5216a160c3c28b82876f00dc01e8f5086771aec8704255847e0c0c330825507661b24a11881d1042229c45f86c525162b9c862862b217e1eac19d4255876e0c0c1e086c90172020403f90a11bea3b8c90a93a5032603ec26f888b04aa42fa1e0c66115de42aa1dbc303047e0edc3648369216d0ee636490b6876f006c255808100fe1b2485090b71bea485471486c501f65ecc862911d267202521d9c6c921790df624790fe86df42c4b7f902a86db1b248614369abc60d569819422864351cc12643178d6a))) (q (ReplayFast.packedGroup 6 0x578a1b4d0a10d9642ca19dcecb1c7e3b3a12ac4c521b9028e0cf849b01460954143833b06d215b408281af28ba524c58094a9072e04ec5a886d9167e0efcb91923486d309341c48b410736489491183ff0db22d4419f8b43246a5d0a19dc19f04aa03e4a6d8395049a0da419d4395803621c406e927a867742dc19d86cb08510da614381ef23c63d340cd9689140509562558f4f216a434486380430d965fdc1e840a3833e113424d80a304aa067c0f7857f050e059c1dc836929863f247a681a708390da673492c085af224c96c425583de15fc14390bd23c6436a051c19f089a126c0f7804d01f201b42bf828706d2536c00d80f900da013405a81ef0afe0a1c051810500660c0c1dc816704aa069c16b4255877251f41d880f904aa0b5e8f18f4c84ab1984264939509be1a7ca8d86a30262470406d95f4814701b41268893038a0e2412a8bdf17b6028c1ca9223080e0ffc5de82c117ae2f7416b90c286d3006c07c80b51eae42f487e90db06d2203487f86cb0c02132433091010d0a546c47688990b0e04140c8803301b651f43514587849a2e740e297068aff3d3c85a90c70506478a24dc6c9214111360cf811b1d7a3b0475d940b1cf10f66a6e8db6847755ec226419f833e483c11d819f0afe126c08d83d9291e3b0a1ecd57f242a5b4c7468ec11d7e3aec03483d906fa3b322c2d5932775160e153800c8aff067cb69811b2de9153e35f90fc847708ec0cf96d28a8b1afc7eb423b833e126c08d8ec3241e3a3476386b51d9a3b0411d96cf1d3a13649d8423b9d1a3afc2a2854f1d95067e0cf80f1023608ec2bf85570b035f0c3628ece87b302cc2c08ecb07b23aec02a9569049a11040348d8900fe196c3618ecf2a6a179c7644581a726544426c86012d763a722bfc19f01e2143608d85528477046c0cf80f11d86126c7468ec70476155c220806909623624059807f30363a742bf8ecd272618042c08ec111fa533c4e1824d03261434764458189b24c7a2bfd4a1106622749f48563049a23f49d88ec08477067c078811b1d7e08ec2abc6bf1d95151675f844109621abc76683d91d761ffc12684d927623a740d5941a87b347e42a283d88477067c078811b1d8e3b0c220849b1d1a12c46c480b300fe155ca6781930d6a3b349c989c304763b222abc19f01e2046c7638ec309363b042a785538d6a3b322a7ce8d2726180426c93b108a23a7401a8901019209340c985630306145c764852d1d9d136644083d9b0463b220e6d2f1216d067e364819f07b20f02090c121216100361c48565039a504c419884d10ce00340bd419f893603ec0cf86c921723f2417884d90781151644091f889b342f46fa804b016601fcc0d80c91aea406c0d890c5049a177ca1090bf2e1642dc2418322833f126c07d819f0d920f0400d90bd216a151435a90c3285a42fc9b9934909b2406a2a2c01b217a126c7e490b900d242dc1788661285a025485f96df2f66027cc1181cb117618ac9d891cf20364754b36950b054a4704a9544ed91862b9a0cfc24d09da067c36490b90882430485e90b509561ffa0cfc24d09361b2485c8fc9217a42d42b1819f0a2e43142968095217e577c29fca57117514b633081388a2f1d8c2ef92ab2bbd14362b185d92776235c4194183839a060a276c24d09361b2491c90b921863f2485e84410cba52842b194d2801b003413a449da6ba4ca224dc11b093603b411b8a91002a031224dc49b241e1272275c4df111509be00d826e89b3137c0d2888a828f006cb2384c9295a01b402593b901ca02cc90a963303ca0d0c0a3949a893b1274025849b0189127624d811b1d7a3b0490a96db1d75126e08d80eb2de912563ab839a876f15742ec858a801f003c3ff43698d7642f2142c4db2c71097e31592f484ab19742b1838910de097a08dc6bf023508fe396974e82370a140fb823f02360edc08d8285047e09541b4803b09563c64a118249091e207441095cd1eba229c45f86612ae228242628f590b5e5eca12ac11b04a91196300845108872204c118f58876f3d6c3eb940084ab0edc1428255047e019cbb5862b251622b441191f4876f0a1411f848f1eba0da6144940086ab40547ab411b850a08fc1b4811b076e0d54a11848f1fae20748848057299e55a40c9824d14ae440c1fec4c50ace179423243b78036015c059828504aa08fcbed80c92efe54441268193076e0ff4b1997c3088604043ea86c5220d110e362902c87fb08fc14295112fb60934247803b205609240808d0c876f110cbe189b486ab0da4142803b04aa08fc03384410d6a0ff4884411b86d20a1401d81f7047e0d5400d80b3050a00ec12a823f0236126ca9c93930cc258ccbe187770c020edc1b7c6c521c5046e12a95110102121414281f706de54e49c9878f0f12189419785f32ed63ee408d8fca86df0a1411f836f08850ff607684c9257e4844abf89af039640a4868824d2eb207bc0cb810127010f560cb8174876f11441ad889b04820f54504869d163e0bba1bec28701490dbe12a9511050a07dc35a80ed205655fc06390d303660a1c188824d167e0e24b22974116810da61428255047e12ac1b4836f21fa508c247881d1042442445388bf0d8a4a2cab884cb15ce442c315850f0bae4cd4881436f80ae02cc01d84ab00fe0324bbf837d2a724e4c33083fd092a) (q (ReplayFast.packedGroup 6 0x1c6c27886110de61384274c7792a7113867978f4b1e9e0cbc0e4813d2f6904862418ea1013a5af4020925905361804bc680bd105a209442f88a702425fa4a66439980d6046c2868399284a155a1ccc11b033e39e475d83991d1a01a4255c041095607bc14494e701790e6608d86bf1d9602942868d8900d601fc1a340a580d6067c08d80a506060e6407c86c91d7a0f040288df500fe4bc42419373217a11644ab901b09be0c8c71590be89b30f442bc43998d7e0c0c05a80a500d6046c03f86c91d7a37d4860805125e2120c1918459287e42f485f84df1c56406a00dc01b0731129e00d93d08937006c9b041538036054a232c01b20d9118e00d911c889b006ca164443803658ca214c01b28a1107600d964287e3006c93143d180361d221dfc01b2a650ece00d9458872b006c274436f803650f212ac01b27f1088600d91e88307006c8dc41318036129a019c01b0065028e0ce824c8137120c964406b8d7e046c04d80a300d6165c86f406b8146026c035811b02623b0404e8fcd0d6a4384330967921b6198403484ab0306132c45e88bb104e473c50495732966125c262901f03965e0486e93bb0499060e86d806f0bb2110a098c09b00d604c43c781828263026c051806b0442027412a8661013e04c411b836f0d8a19dcb1087850c021c943698a0911350dbe7e993bf1f7108de12c8de70c0250740c98236826342ac09893bf20310cee7399100826301340218fc7083a064c6c786c502ce041485981310a5a137c8569823089d095604d80a300d6088404e80430676064c12a836f2d7a182caf186b507e2226c87f8fd915ce473c0ce9105296609342b98a4c86df096411b42558d6a090e87f93bf205508de02697928443010c08d850d0cc259e476393bf1d3a08dc74684d9083a578c0c982211d7508de33096791d8e4efc74e80432ed60af4264862b0d4a1e744718ec91c465904a25824d2f662a94b4c40a3a9b6046c0cf806b01365bd4051878f0772060e12e88bd2f66175cbd640a387720ecc9df86c92036028c0b386c52d16431401287852f6e5072051d0a1013f578c452882f0512570a04dc06b033e3d6c04d878f2a723a8204dc19f1eae046c73c80a5013a3c647a881831e5e011c9d89823089a164435c889b1ebe28b4228406b833e046c0358f511d82437c1dc809d1f9a1ad4870809b2f860dba04dd0c7051a198486d81a7017e209441388bd14122b9c12a406b8146067c08d809b00d6165c11b8243013e5f0c9c986010da62294362882f21aa0a34ae1409f8cc2027402183951d625fecae1828d00d24334ad690cf0bb2608c04f86410da50e5612c809d083a5074b448fcb0c021904146832d297a31ac0f9863a848708dc04e833b04861ad486981a12055090e00d8237013a0cec12181930d6a1b14869910d03361e0c9f9824d2aee04149fa433b883a0a6e35a8fd884871ad4aa14237823614342c0811b1d7e3b1c0d3841d283a3a343008237057a132434286610d4a4a9c242837719b101aeb688243060601ac19d86c9216a406c14d81a1083a3f2219dc06b0d9242d414d84651f910a6e00d86c91bea01fc88e85690ad658e436294f9218901ae04684ab08821b246f990b5217a069cab6941d272a2094413882f114e22f4bd98ae70afa190430188b908ce118c32f806b09c1090e02184ab1d7a3afc07e82830d76568490e9165101a1b2c76684df0bae5fec41286011d9e3a3419d84c91d8e1764299829b1d91026e0cf8f5b0d6a3d7404d80a5033e046c73c82430d6a3d7404e8f191e5e04f47ab84e5111610a47ac4369aa3652a2121c19f014a060c35a8f5d01375f0c04d41838236067c73c8f57013a3c6425584410d6a3d74330842906aa3d64bd996df0aba060c45e88bb039609345048105092e062c0c988d6814b067c1ca40a3833e046c0518369014a3d4476090a521be431c1219031203e0274a338fcd104a209c8e788a723aa0a94255806923a2549457995812bc243842d7862b0cc25f4c86e40a586d2028c0cf811b014a0f441df857f013a161c08843bf9d76428c80c809d03420efa1e8c11b07a1029673c8f5b014a3d2a243c2872661029604e8f19014a3d3a226cf5908523d721b4c3b9014612ac0cf839506d21134243942b2c1a10747eb44878b0e4074afe4369a14242bc80c8283277e48741b484872155101eb228e4c872b1b247a640a3833e046c0518407072a3d4476090a521be431c04e8041053a3f3403480bd104a473ca5981cb24f609349dd90dd0d6a438433084c514110e5620380a302360e5424d85870b2f3b2c04e81108b0f578c452882f155e1ad486986c52fed15fe75f9711155d126e75d90a3013a3f1c232c41d033655bc12640a580d2012414380a51eba11949c944078146067c08d84071ea23b0485290df218e436c04e8041053a069c7e69467104e22f486d84ab23ba5494573806f21c2110e86e852d21c510a6330852d098a3d7c50485df11765eca203c0a302360e541e8c3d1023610a42038eca8853027435a860b2bc650744528eb12a8620bcc118881155e433a203c4ab02363afc763829d034e487420e85d928963a347648e23046d0f4675d90a3215602740d383bf883a3f1a1cac19f01463d3c1ca8f4a8763578c501889b0c925e1a1cac19f023639e404e8f1900d20a1c0528f5d0886) (ReplayFast.packedGroup 6 0x1324950927d295a03acc0582bf2cde4dcc0368581016a059ca60824104c20d0c1c081e50b7a17142aa8125006607b435c86c1a28e280c88846b9a1b21ac6b6d90a88b2315442c08f731ed21604b6d8f8526e63a0451980672fea18042c845518cc2132405a846100b205c4c0d921508c603aca128e15090a567433f95390c32184c20c83d10f2a1bcc1bb87e909a6135c2a844e389c642ea33bc059026a5d142bf40d98d8202240b886770d62118426486612b3a118ca67920f0cfe070ca4683491be226f406c86a28d6319dc33084c9016a11846ba959d0cfe54e420c86c307a21ee470489c28d3b1604762467b890a19ea34bc7131d891a362fe803309b60432057c0af21e119de2c08461304a121433b867b84c6318c389868d1dde5b6c76b46778b021ae433d41ff89ca55ec9d841718b023d52044c0890cee1bd42c08461013a1bfc34586f708c2160437f82bd013a3e7c07692bf298e1214b748b55066a5f3a053c0590bf607fc4de82ef0436029c08b812302e119de04486770b021a5c34e88e9299e06dc8689153052644d234ec6970b021a744dc87c922a51a7634b85811f3d1a5e2c094250d62606c8658281050e444233bc0890cee1604790981b0d3919dea6d85810cee606c34b90cb00ce1c2c386471384960924888470b8cc21c2c33f470d8502451a385c6010db6092c85d46778cee1ac2383c24b13491ac62c08f6904fe3dca33bc5811ee63e1414090cb063e19dc04080670d624e3430084df2fa20874afd81f1243519de2c086771d011c16231801b061d1c06b7696388dff3824bbf8f9f068f5dac396834681131b0404446f7887a1bdc076848522ee44d43058b7c8def3db47438f8b0492019cbee86da8d831b0437ac5811fa11b062c090f50d1716040cf8f5481131a2c04486c100ce160422086eb0dea015c888903d049200ec8f381ef050e207c00990cb020211ac84746f58b023dca375c27f0dab160485446c18d1616043608fe90b0209fc7f046c18d1a1b5413f8f6881131a2c2c080890d811b6e01e89bf08a1022603385812176092c044827f2261022636d80390112207c44e93b104fe448a36dc27f20651b063608ff11fd25b6c7f046c18d1a1b0436ad82504fe3b5a360cf852db63da2345c68b0b0250943c991528d171b0434546d189ca08ea361c34d137a29ba360c5810d7343c42c086b921751aee330941b2a721dc46ba959d0cfe58e42ba81c28d73019c2c090d9271a139481146b1807a4cf495a46a781d6483a34ec68f1fd11a5e346868f8502432a346cee1304a3dca345c5811fa219ee2c08ec50b0219debfc8f548c2b1b148d64393816e0e4a1fac5eb07e90e4e0828e0900ba0c7c1c9971f0c2a555a33ac665206919ce90f974c8cbf13c422c42178cbe159c2628351042d03ce07993e087270e4c99389f48ce30654579465f8cc208840a7437f86fe1bca326d45303760c7cba6414f8cc202dc2b681af24f604140988463292607a40a781451b4e5a2c21494a90661192e330869e8c931ad47d44647a59214f49d24641ab0a22a22b8c6650ae118fe2f685548c7b029c54d4637a912115a316c29d0cc25f0cb3c90d48c3f1764301c28923b917fe9788d8325a23a622f8c0192951179e08085848bc31e74a6a45d18efa19f22e7caa515cd173607892148b9719843ae84628b9301a42d785bf901e1244b25453f8a7e2b9a2d8c1c3018516be0cb810103de0e24405884f254916b62428b2c8b0b01a42c245a7ab0e2b9a2d0c91703de37722cec89b276116660db94ce8b2f0a1cb7e4591903e216cb7e4587a3ea44f22c0c46100d515feb8494ca8afb14b43ca845b898a116a2b8c57102610cdeb2083370ae60764a2045338e560414b9e91c1246e27d4269978089f71044a6a44e18d361ff2255c5732ed1116e2b8866902610d461ab835103c249d2207c66127690fe62b385e52d6249749b292e4828f03ac0a343b38166159c263813087331e2427d432d8f1e574401a97b885b703c40d895ea85930aec0b1423f857a08fa136c1ab047b0414a4983b2846f13141e88120833f03b49f34139800e5982090c4c52b3a47b4098411b8bee4ac41ba96b680d701ac11e806b0236439c09c97c305b5046e035823d00d6029409c812102363b0c0278259033e3d4ca1290d7277e408411b90c9034e0a34a0e96890c0219044e3929927c20cb454d8c6a824309b40cf806b1ea6429c020811b1d860a2405e8829113e4dec090426d80d608f403590a721ce09b486b811b1d86014409c819f1ea6381403f848326e6116c22c90210c22185c26f9389034638ac27490e921920724197832306222662136c19f00d6027c7a9413980d609b2090d2f121ad0296164806b833e01ac052839902420fe425586bf081e120c96492f100a201fc71090fd09c22b9c3629103221604e433386692bb1138624192c925e243f445e88272ae64dcc814440f8d6a120c964840e888b111494844ab89064b2404e854487f33a84a1296c68243067c03580a50732138404e81210a8a01a425583f882430e64035848325e2067c05284e1024202740288661287e116492c84df0e3613c4308853300d212ac85590190d8a38ac8598139215914ce03f8dab1fa63ee43798e2b1faa13142d3450d832e0932270c12100fe5b1c24192f11b360144a1f845924b2)))) (q (q (ReplayFast.packedGroup 6 0x80e34e800d040600342c090d925ee42a2101c581258e4f1440f829904ba1e3c86541ff9b8e370c3794121916a0222053c45b0241028e2ed8fa2811313240e580db0bc216e2006c3cf0146003404480a72dfe160485485810a663b12066d6990499022600680a31c12022423080a72dfe03340778581024642a425b85811d8a60ac12641238b0243ca077ca330cc21314ace84190f5e5bb4a4440cd8b0224047aa40a7801a4dcc051400d814e028c00694250b02408cab988291042080a053c0a3001a38242c090232ae620b442f8051284a3834854848324b211643008611271213a4a388db7219500360518e090112003405380cd272616047aa90231c1a09340599421138643ca066d4250b023d5447e9393219618042c08ec5204642a401c942304920c4440f885b03de081a051c0ef019a02242c090d90b02028c86581a726f1028e3308123239e2824a598497272e072c300978101465072091c0430b02209444d96992bc656341269323215103be23080ef090a033404480cb0b0205c4059981b12024e4ca9c87150afa078c879824d2196489462740ef814e0032066c0cd001a022405380ef0b023d5405993932a721d6c38a857d21b2048cb0f902303fe157487940ef8b0203bc86c81238b02048c9d888a51046080e76294232151048e819849f1d4903be33085811eaa0154a0d846b2a7243640c9875b09c6408a053c581291e3d52044c0a70cd602242c081232196509410183470b023f840778e92868f029c0068e0908c20d1a17cc4c9057a1984ace976b016a270c06c802b8d8626f41a983410055080e053800d284a19ac044812326e61604865809d1fc22abc416885f053a3eec6db8601252d03be14e80ee8247029c704866b011219842c08461001a5094b3e95390cfe0d1c7f0900702463eec9b985331d25048e6d8875b034655cc41591fd251240143c889c2814f048c33580890b02080c86581a7001a029c070809d28e20be489180ef1ddd0be605f8829113e20842c08043283a578c76b8067266503862c08ff12bfa3f82053c58121963824335808908c20be424280a71fe23a4ca0e828d0c9e0382053c0590cc202d426482bd2ed65674a6a85fb014e088c342821f064a1d1c3ca88ed0e4e01d413542f98cd60224330858108c2027412c8ff1283a18049cb8685297a17ec34f8377195500362c0800d2175080e091866b01120034092820305f2160429691231dde14ce14480ee8a5b160436a95e3114a208ca118ec485f3160404e8fd08407160423082032ed63f42101c5fb05f104962c090ba824719ac04480cd8e4a16049df90d8801b0f3c29980b3024a048c06680690b02080cc0d93731466432cbf882810a9a245c41a88210d8e47d47848eb70a5a0a9c0068f048a9b0a042a68e392112270c153800d2265080e091853300ae049406680cb059e080c172c0fb0189080e03484b70b024a5c30086eb2152091c2bf90cb122e20cc42d886704060a9c0f7981505c915fe2c08d7507421b1c02290608a6703340b8812502460a0c9e28069096e160448793af1066068c413941520664dcc76b41258246033406582cf024a485404d80fa824b0334167817102464e9496480cb0b02026c323854301ee15fc2c08d7505064f145a78b4b1e121f8c0924123819a048c0b885810a664ff48b94533819a048c0b8853327fa16048918041052a0e82299c0cd024605c42c085330aff432c0d393ae8a670334091817101960b3c2308533090a03dcb8745338b024ff49d781a3033a411cbca90948247048c2c090d90b021ac2271c58109c607fc2628de28247048c1e7c58121e1048e299941b019a1604091852d1aea432c03484b70b02243c1538833113a436487993b1001a0f3c81145338b02048c6ba868e8247033416786f5019a01a425b85813036243c419889d21b24ec481140cd819a048c299866b011219842c08283059e4f1476b9415105a217c76b80410d2e4e3ca6645338cd602242c0846100a2120c94b84590c0213c438686610992118c712959d08321d44a5b948d0af1048e2c0866b01121bfc066c66115de160487885811fa21c2c38c866b0112160414190d90cc21324ace841d00da013c47680b50cd6022405c858108c2010c9df95a1019a137c30096212196408c0b38727054a0afc64f857f0cee0934192831d02464b7c31e971f0a661a7a393c8ed099202d4351929101d25bbc31e47258b02408a38cc5810e2f1b1c87c4713863e4b4a386d24d1fc11c2e335808901720b3c07e8461090a5c3a37fd0a92816436220bc5812272105c35c46f58b021bd237bc27d0cf51bd686583810d730a04092468b8af217f426d80328cf760842bc86dd0c4917163c895388b23041c08285788aa3608409844f7816e041401944e3941216721d0c24700d212dc4878833106a216c45597332999049603484b7121e0b9441a88ab2fd1022604486f481b302dca468130811302242c090f48113022406c868b024909862c08e811ed20924a11803b103e216c4f794cd1f0a180451941258b22606c23185510cc213242c0846121960494131869704c228cc271841923821eac3a8981b00a60324a9c8c5f03561fa43f587e70af2318427b84d7074231749d483750aa9138e21c8c610703138c86542618b0215442c8812508c219ea092c46300a6) (q (ReplayFast.packedGroup 6 0x4349788f50821b0be4a52810d038e0e821e7c0732ff90e867e38fd32dc23f521cdd4a505f1043617c94a5038e3f3403f817102190d5602684f6865312c4301416ba8fa11ea086c2f90902130423982ad00fe51fc0b5813d021a00a42fe41c785f25294258807f05f2071c194835521560124364937b217a227c36288bf2202132c21787850bae12042dd435586520be4260807306aa3d2c8568043277e2b9c80c88bd009a209c24080cd2caa51f427b435586520d1c122c4b104890ca603f81c702e2429419490da82e305c417c432985f2071c194804105f212c403f81710c3e43720b8c4c1090211cc0b8432980fe13043308f511eb20d546cd8a0d06120ca4280838c838f01fc17c84c10cc2071c6f690ab1e9642b485185d9034e0ca485285cf2ad90ca62ae8a0d0612137c12686fb0b11071e2588329038e3d3c86790cd05125ce20e3c0490736071c7ab439b80920d1c0e3c1c7155d0d1e0248f591b9e4dea194c4b100fe0be426086610652224c5dd830921b6431c0d38f5086530be426084812caa51f408690db068e431a086c07309024ab428c851f098211cc03f805128fe05ac086832900650d1e86e8f510bb20a1c02091dc865311fc03f84c10cc2567418481c513450c2606c932a85f30034138c06b21c909be3008dd882e34a5c0b884e92911082602091d30412137c95c426184c23d9c146911a84c30a247bf425d8d1615e426b8c6c842f085ca0342458512182c2674217853a5d9a0fdc6c904e1071e414889f26f506fe0e38329126906e625684b11ffd05c602884830cbd053e2ed855d29e9050e33084c5267204c2092c6d71ad9048e0f78287062201141ec40ef86220c2421a81fb10510386342951b29e100ae2b68462802701140f78389050e16bc08085be801b19842c080131c1200ac059948f033e4e4ca9c871501de0154309800d2ba208dca889827219603847e840ef802600ac0cf948f016616042208661001a59e4a8883bf304e432c0708fe11d2640147dd8fc50076019c07740e18b020382077c5650b5d03861268ec521e60f54811402b8b023d5433080ef01c216040158e09001a4e4ca9c86130c321ddc52a8fd081c3198407084c52b3a032c0158e09001a17949c9844d042e06fc9e440e18b02432c0159425001a4e4c30080e1029e597ca0e90d881c3160407092d71066209cab690d88057198401580efacf20032070c123296500ae00685811eaa00ac05b86610ada04c425484630b02432ca38812501de3f8402080e1018220a4410942325e23a4a092c56d0326597cbcc945d2926050c1cb850704f903be2c080ef02e220940608c01008204941eb8ed682e301a42c091cf114e52cc0e5927b024a408c060882d10be42a418881ef1b6e0804322846681df16040dc8829113e4364af190a8805709340068581005605c47aa8661077e02d4262858121963824230819b28e203bc2c081b9104a282407041b9ab860304020912282e3198401583bf016a16048658171033651c40df899082e311047b48f351e420114080838903de0a1c2e44125808200fc819402b8b02432c96b8f5508c2004c70485810cc251c40928fd1057a1324bb5809d08c606e4ace94d5237a05c42ca802b0cf904962c0812521e506e615e84c929aa118c05a866105f2103c33e802f0b26104422f8015237505c686584850712300a092c58514ae000c9d340138026049402a800d2ad2093400981250122160470681708123015490a80b32ede384404883f082e3004c092941b001a0154ae897c30b020e0486595110cc202cc1df819302e23f4423196350b9505c62c086b922a2179c81e4125824a05c20a3c7710f4e1fea009c00d0b020974009856d08c63f42009c581217616048548125028e004c2c084610372574402b82630d2e12149de41b98b0209740a381250026198405983bf04c2118c2b5846121960e6c14983a1007609141e781b900a629ac13183471bc209bc95a9095103e216c3a0434788c20e24706826f068d0f3e12684610b02051c092825d0026198405983bf04c2432c1d080670076118c2ad84410b5e408a1d0c4630ad60e6c8658d931b223adc137838904c61a5c1a3c48518f109862208e931f8a401407d806700761594abf9211219616bc7dd40138b0211047b48e811e86019c01d92b5103e07bc13f801304c2040479a414784ba04942c08347028e3f421a3c5811ed25b6c9788f84853303ec063425d8b0242ec06581250b02118412e829904c61a5c0b881b301f64cdc2d642998ada1604978956f02e2012c0d9846b253e432c14084170b020a640248045208d0a660348441053252cc41981ef054e004c84280ff2a0d0a6603484410396489c07f85a084bb032c2c0866104ba098c34b8299077e02cc07b893c8533160412e869704c6032c0f180fb162e048e391812284bb04942c0866125e20a641df80b31ed23e1413f825c853316048798581024a0a641a390cb1a523d521a3c29321510a6609292f1053234a42c08f6904ba3e1214cc58125e2432c86c858104ba160c844425d80920e82101c601081d0496101800d024a160497890d8824b04942c0829904060034092825d0b021b5420e871708c615ac20786130c32295214cd3fd1fa10976a0581248407160485d85811d8a02e407e8203052a07dc12282631649) (ReplayFast.packedGroup 6 0x43602680310492043403684ce821b00c4020810d095a187a086c24900620134020806b09820074330810d2b3620748e781cdaf520a94351863501ea2d72086c04d00d604340e641ed8d8a3fe20e6c4c10cc2567403f8fcd02e23f52086cae3006102960208328812f15742ec84ad110a0222026c04d0bb212b40528030809b00c4035801d009a5bd476482bd24761304a6a80b50082198471185c703b24fac0668829113e578c3628ef8809b01ac81280b50062130403f801d0cc2092402685df012e098c36490c5021a2b8c3d5869f0c620ee44e185d1014d04360e6828908fa318a04bc0b5098201fc33082bd2ed6535491d862b0c62025c0868e230b8e4fac871410da04a02d42608661220e437423e87a727d657c404a97d8809b00c4035801d021a0104b3382a503de0a2493b91dd009a20b20e6c2312295043612480b50082130433082bd29aa48ec208810d27d6156c2e392a32cfa433c0d3829d27064f7c3ad800928ea19f2086c2bd2476072cbb5862b0492010404b90dd1c460764066882510524734410926f0d8a001cac59096812f092402095e30c164f5445188a5283a0024031885f1022208c0d382070caa2444a27403180623d5a04ac0d90aee4e8a044c079057a5594044923a806300c4035801d0242092404a8263012e04340e3c0fd08fa2cb2086c6c91ee1025e08680958982198415e80950d4a1b147ac87ab1ebd013624593688063013404b80310d923c6a018c249007612c4030959b00561b240fd881d00623dda04bc01d009a1b2473d404d80d604840e6804d038e00ec26086612b3a01fc12486cd0c163c9449386db00be1b147959339050e3c7421785e915665892026cf1f009a3e2403091f50d8a20747c791cf012e28f20e6c12100d61304330959d00fe071c0e681711e490736124803b09821984ace807f09620184acd86c5103e207442d91cf01a60a940e681711f6107363308a3d2cfa433ca3f81231e71071e0908ae7117e208401d82492b363c620b8d62908fa005400f83228243007473c40eb89821984ace84e927265224308861709e2106c5c640a58082180a04ac55d0bb212b415e802b00be2b9cab291bb024222ea036c06127950136030802a8063473c9a68a3c80570c4c8fa401d806260940158031013a0074854804d2175007600e92f10056436200ec02b215200ac0188095003a0136a058f54803b00c4015804d204a01b426480b50cc2382486c8051141a11fc18493eb003a05c428083d6812b027485d404d80560034872402b805600c4364809d214100ae018802b01d6012ca53806a80570134a528095014a0104a04802a81c71294071402b812a0294018804d204a00ac03f806d013a132433084812caa4ab4156851f049a42fcaf188a5113e20bc45f95b906ce42d4862878511da0d640f2842d0e72138443a4095809a52943648095006202740e690bc812b0294026802b00621b242bd8041013a093406683b9004a02542b1882b141a47f498c417180a2105a052c0310d9202747a6404d80620274052402b806200ac264866100d60134a52809d077205c4024937b114a227c41788bf22ca0f1485e4171868e3d5a086d6db1e9900c617c8031059a04347e890a9049a05c4a47804b2ba242ec86592f1048e0a4c86c80490c1607bca6682a7071206b6af2885882e3043417c8031059a05c43908b9882e30be4a52810d1eaa05c486c82f900620b341268fd107b243ca0b8d2f1006103be0fa8354809b02dc039963f038e4faa018c10d01de4364018810d291e1ac485d403185f2043485480ef21b201248788fd11eaa00c412680cd033a209452b94a521e500c617c8073021a03bc86c90a90c163d54878941720460d540f68105009a1984b268031105a432c42f81a7053a059c1044031a152436430590f11c1238342608073016e0a2451a9023009a06b40828355063651f423d869f0d46147c01840ef821a42a47048e0d05f213043308a0d26560fc418484df0c023d540b885270082432c077850120450436086839b291e133e3648fc887370be426782cd021a02cc221804b0736523c12695d10d92428485f90b52bc6226c44f81fb14ae22fc3c18193032e577c80d85d72e4d138e24092ac899f0e6c17c8661021a02cc98084cf294a112ca4781e30dee1b2485090bf0c161c8c2408c50899f0e6c086948f089a1b2485e90a12dc242fa1cdc10d291e0e6c97883b889531bdc34183d104b90e6e17c839b02190fc633080b32602012c26081c7082e0fc221acd7503f5106695683d7855a0f5a1cdd4a50735105e260847f08e60c8a1cdc39b291e0ee41f8c66101664c0402584c100e611fc95682ad1bd60f5e28f868c873719840599301291e01fc26083b9038f4cac23f84732919043617c810d059a0e6c0e383d700863f1c126937b114a20bcadc87211f950f5e1cd8f18838f0e6c03f81c702e23f320e3c1c707360be408682cd1f9a3f1c1268fcb141a4caca3d80410336137c30080ef1f710e6e17c94a507ae0e6c17c810d059a09343309679042e42b4851819b07b3583cab6421780865f0c10b43d785f25294086839b1e963d64024937b113e22fc1b397c31ebd0e8600391d087370e6c17c810d059a071c1d0824d25e2437439090c70336583cadc43a1849a42b485287230aca51ec5319018838f))) (q (ReplayFast.packedGroup 6 0xbfc2f986a3054a0234bd485971fdd023601d8451114247f43ad823b076e137c272811b0d9a3efa031c4c1057a01b491d94d5082254da018c03100c642a2032c2ff2831018e0188f550062007476282890492010405e8829104247d400497a3238d00c6035806300623d2a026c03d1bed00c60188063003a019402686c91da10136166801d1d5a362c03f8721009a3b4c747819b02263b54046978b1db6583c05f4113803a01fc0268e8f059a3ab43908ed3033655b4a0e88250c02295c0898eda80cb018c01880652f8607ea090c6c9221d0196260807f0cc21c84ace806502465f0ca9c93930f121ddc88c808d0c22522409092dd09ea009c00b8b8d09ba11b4537968082471304330959d00fe013493b8825104e473c45e8123011a0564bd482a50d4618c409080172901056603f8fe306ce4b447f2412380ca01fc02682cd1fbe421cbd495dd054a048c893406580fe013439082cd09821984225953927261e2430086250da650742f9889b0d46473c15297a91f86066c7ee4063803a018c00680651cfe00c439082610e423ba403f80411b1a0564a3491dd042e3bfc9688eec82b319841108eb5193e0a943628a3d1e010486260866128324f3430b92dc811b1c8433084430ace044c09180270c2e18443e2817c80cb018c0908065008200c4260806300fe0074390808d02f65e2c0ac84ad09821984ace8721059a01fc05e91dd104a17740d681c70bfe295ca3f8e9a838f4b4475c41ad9d223accb018ee682f71304330959d059a110c2b381130246009c15287c502f6185c308817d86fe1ddcb6e417b854e3aca0acc6612b3a01fc77986c525a23c3a032c031059a018c03f801d016a4094231804d088615ac2b4806502b212b403f86c91dbe5224207930d218a3a7c2ee867082b300c400e807f009a018c16681590cc205ec305941d033659e485a417b852a5e8c40641598d923aba032c6c91dc9018e035817d095a00c41668159007600740d681c700c6098c07b8707165a11f40e64063838e06b40be803102b21304330959d0e420b3c25682cd007601fc3438249039a4b441018367117a22fc426885b10ce2084acd91f51b2e365478e8f170012001c03180650aca0e240bd81cf050e080413a830d10e5080e79598131e91073678f98131e81071e018902500fe118c2b58569038e05647a881ad82b200c40e6817d006201fc02695e3113e22fc1b386c907a505f60be81590062080c01d807f0e42081c12481ad0962018401d959b103e207442d91cf01a60a9409190cf03de0a1c10091df062218049868f38835b0b347928f1d1e2e044c09181ef050e0e2430082a5035a0812103c72100fe3c7c7c48f7d0492044c0f782870c02477a101c17d02b200c40e6c03b0e420924af1860b11460d6c42f8f1d050e1d020bec159006201fc05a902508c60134221856b0ad23ddcb6d81c71f110566035803102fa0a241248159040607ea0e3d48905c505f603f804d011a09240be806127be1b14316417d84920a240ac86c50c02103c1718ff882b34f5c9ef41238886009c26086612b3a535435187af0c620e641bf4113888600a401384c10cc2567433e87890eee05f41bf410d80c203440e58626811b1c8410b404d89821984ace80b52ed618c49658680806300740188ebb009a00c4855404d80623d2c035803700620134046810d0d9203ac03f8e2f02e2443a046c04d098200dc018807f003a02340898ae7117a22ec45f8827239e208469b81232f52566c15282410f35048e330959d1fbe3f0c06c9392822700c4026811309821984ace807f02e24292089c0312159023626082bd247653540e5879d011a17642ae8112811b01b4856404d8062013401b808d021b12b42ec91dd05064282046c10d011a130403f866103f61eacace9339042502369df808d222a38ec7f1828323b5043601b80eb003a599c03c84c10a3611ec07e869b2eee03346c2882b104e50748fe88bd0c0209bca8d969a81d71b2488a404d806e00c402690ad095a17642ae8ae7117a22ec45f889d116a208422880892f7e3f1a026c0310982198401b801d009a3f1c0308df70399024e03094050c9e4f7a026ce230d8a42ca018c01d009a00c4763406d89820432018c031049201b4343800d0062024c3648249009a01ac00e80eb04c6071c8a440eb8d0e003401882090126013403581591fe601fca3f847d1f7a03ac0918fee82b316a42608661016a0af491d94d50822436c017967d219a51fc23e829d203a07245ef4113895a2844265409384920104af1860b27aa228c4528927283a0024031806510be2044411829d0d8a081ca2783610226024c0ac86551082210c4758a890c5e1b3c18a420980620134330820900c209248fa93df0d8a207414e91cf2f520a941188a3d220108c68d2967d219d0826018804d00d60074104824904c609141188feb01ee502c596847d1fe508c61248031009a01ac03f90250d9208c40b89148848b1b248ab420995c61304330959d00fe43ec10481711fe508262608661016a0af491d94d50b8e4fac86d410d857a118c91d85c729a90136086803100d6007402682090bb20292104c24509821984ace807f041205c476042a7993e3b9a104c2450cc23bcc0528f0d2cfa51fc8678ea70247048c557404d821a01341044123a38a048a104c01d1d19) (q (ReplayFast.packedGroup 6 0x1984ace8e09057a48ec96f825705de10c40c4828d0d8a3eaa0c4c01b25f61304330959d1c120af491d92df04ae53540e982ef13620874300942521b608b47ab414382863e948be817b851a08b20a1ce7324c220bc9878f5882370af491d84c129aa10440ec953725f60274330959d219e4354a1380eb003a025c775401d895a132c552801c81d704f40e482d0803b0164082812f0cee064c26f888b261e3e0200dc01b001a00748724049805e0e74018c02f067e0ffc92183ea805f0fa41f3837124850076018801d1c1200ba00ec01d00363b14024801b21510126018801b003a012407582e500ae067a075c03101d601e408d8df10406071a08dc01b009238240758d75003a1a5c131811b204a00c405994190982116c2b796e50c621bcc3c59576823717b485d827f18d25b6c037c06f22f503ae00d90a9006203ac00e814300ae046c024818928fe050a08dc0eb0092050ca3f8079006237c400d801d0d2e098c0e6811b0386149c0bd41cd80f200c402b80b3039905ee1c08439178503ae024817b0286382433084c10062108c05980eb2831050e00d80490286432a0f6c0610976566c41880d2833f067c8a389d71fe1067e24f96db1fd1050e00d801d028505ee01880b3283215d42bb801b219600740248079204a050c6f8847d2fad050e34b81ef050e1b04b6d90d88093006c85480311c12067c00d80490286080c100849f21b101260188e0901661304a9c83d127265064024817b00623824024801b033e4e4ca9c871509821984ace80b328320bfca4686310d46080403082a503da12ec949420180363f420f6c03b200a1b348ba401b803601aa0acc2810b05021e295847a803700c400d807f005f02cca0c84c108861984a9c959d2f864b2c31897ea803701ac00d8031005e02cca0c855b303601fc9c995390286021c0ac86010eb60054064819303d905f63c58682805f00bc03541218eae0e5a017c02f006201fc08d86610166116c0919418805f00bc00e801b1d7500be00d90ab005e048401894cf09824e4c00d807f0cc2567406c820903850486018802f299e13049c9807f0cc2409406c947f038503aea469366805f006c018817d005e1b24889402f803a00c400d817d016650642ad802f040203aa017c031003602cca0c855b00fe081c03c803101665064260866100a600bc25440eb824203ac2ec86c9216a0814817420993be24047e390ad032614fc1264207a14a428c85690190bb208160d282b282fb02cca0c855b00fe05f49c995390326180437b875b120207b685590a50da2406200dc01b00d5056633080b3098a04c4a9c878b046e18c4c16957480370074018807f0036056410181ed086a01fc33080b3098a04c42ad8d75033e54e43ad878b046e18c4351869f054a170c23d801500be03240c98ec72896162c46a88d9239e227cae095e31d2107b603f815903da080e01880878cc202cc26281310ade4e4cace808683db00c40ac801b1aea07ec33080b3098a04c42b7845b1aea01fc0cf93932a725674300878b0de618c4351869f054a170caba805f049247d436d881d239e57040f6415982b201aa0e3c47d00f2015c23580b32832606c0e341598062006c03f8143816650642608d750cc213a49c995392b3a5fac3c586310c4a0bfc379805709a6056423793d88093198405984c50262116cace8142803701ac024801b0d92007475e408d80f25eec298847a805f06ac046401b803a00c4024802f0036080c07d81c3018d080e00e80310092006c100c05305c9050e0a18122839f217c41e8082839b506423e81c7898210620c4c0fb0b61006e018801b005e06240e194ce835b11f4af84189a8fe006a0acc4c104b9006e01880b3283200bc03f8661003602cca0c86f72a35006e00d811b024719fc4ee9576823700c405984c10cc21eac3258631014e1df433e870f3031023681280790982023417f96372aea14e429585f6811b15dc2b9859100a6503c5f4947d27a500be0178031009202340c9801d053100be330811b005e1c54340402f806201e400e80490166506426086612b3a01fc08d82630ae60bfc2f996372aea29bc351869f0a5614e428f802f0a6e17dca35832f070a1fac340411b806202cca8d9418811b1304330959d006202cca0c85770ae601242ad807f003a19fcabb86010e2a1d6c4ee826305fe17cc53786a30d3e0a941bb87eb0236048c04683db0a163fbc1498fea823701e4b1b82bf2aea14ac29c851f02360d641978384822701bc871404980620074089807f02fa02cc26086612b3a5064abb83d10cfe1c543ca8143009219ec059941900fe1304330959d2aee0f4433f87150f2a050c2bc84d302b101260c9867f0ab601fc06c8ec100923b1cb7388da822700c403f817d0326044a0bec0b309821984ace94192aee0f4433f87150f2a050c0cf80c9299e497c00a867b0e2a1304ace82ff0be655d45378899159205440c44113806202cca0c807f09821984ace957707a219fc38a87950286067c3ad8113024605ee2bc84d30dee056623e93d882471984ace807f01b20bfc2f986a3054a048c25892ae82473fcc7fa8889076d044e03f80b309821984ace94192aee0f4433f87150f2a050c225867b0cc219fc300803b08a2226c8e788a310be01fc05984c12b3a5064abb83d10e2a1e540a1819f0ab6) (ReplayFast.packedGroup 6 0x11d204bd1bf05f50226081851f02be369c0aa406f9f46467c830941722f5003626086612b3a382400d96d500e202240e281c9016e041402c8973001a04b40938325063a0bfca1a84650d0a038408f8dad27c61bcc3b8838b0c7d003600d808900de00340c98601284a4364a0e8f5480df006c04481c5016e072402c810512e6064c038800d21961304330959d1c125094b6a86852c320874070811f06b209640a1814525be19dc07a850309e614f426f86f302de1dc404b939500dd025e7cd80a31f3902260388089016101c626082bb00e213ec91d4089812e04f400d80eb00e602740ee801b01d609641b2808881d7006c08d86850c3208540a5881701d5046e48e89e504ae042617b80eb85de0af407a40b1812e04f400690cb09821984ace8e090036046c30c80eb0162058c00d809d044d03ae04b813d001a432c704801b0982051cb2d82bd01d648eca6a91c1075604240bd843682130d0c21881e5254604240c7411b9c12006c2608685027e087491282590756051c176965a812f1304330959d1c12025c1a6833f057601c491d92df0235025e00d800d21961304330959d1c125b541019393025e025c18e92d7244650d42149683133626441d1899f0e061fac56b8af7035104be00d80591c121304330959d040604bc1ae82ad2875081e08384f3026908162799638840302644ee83d1039b00a410d41c7857653543d68a8481132ee43298bb2801b0734a5281cd00364e4c30c81c7001a022470496d50cc203d40df80a6839b006c9c98619038e0034260808900e21984ace81cd1c1202c40b1822683bb5d4c10c41cd83c60714449801b01ea052c57e814712c5071e006801b098202240389223038a224c330959d1c124e4c1018201039a0774039825902820ccc0e381a9056e00a498341cd8036382426086612b3a01c4101805915724864a1a83530a4a05146d3814304ca084410a842917d20734b41420183c60802101c059004200b4081826b04360c741ac82b7260d0806bc281dd9c1203d449a81c702160c7417b837b2b2d0736a5280f505ee14f49b28702838f01644b981a880e3006c038801d04b203d20d4c359286a147ca1d8154801b113400641898a36175209fc13f0312042208bc11719921c2468783a91a39067e05b810500b225cc04b943b025d047e08296192f4e0382089c113283a461c8c18e01209d044e7d88f8f1f563a2c01e8e348217095ca1a818282131984ace8019005a0424085821b044658e412b826b056e047a006c0890036044c0e4800d03125d4c0a5822701e90626342813f123a095c9f0414b8c32085440b82f6827f0da4342400d8226072409e800d01121304330959d1c12006cb6a8147009e096409f414781ea08cc0388b0507860ea458a8899160d044e00d97850225007615d801c822f1054c078cc88227006c05b8059020a25cc006808909821984ace8e092daa03d403881170326051c260801b011203d403886612b3a3824a1296d50225051e192831d24a604b4a1a835909ee10a4106868501c20bdc0a8870303d61fdc2aa411380360164a1d81350226137c44590db272a3d5a089c14b0036016409a850309be14f42a184f30de605bc0a381131ce64e547d2416f96c22d2c1e183a9172e22645b5414b968a2d7c1e183a9170622645b34117820a01647048097026e04bc1ae852f08ea008c03d826b0435003605b80890036003475f807304b2045c0e4814b044e5d4c1ba93e10311052e00d804f04b21304330959d1c125b5409fd5af043a086c30c802d05fe062c4e584810285045e00d800d2f0a3afa00ed4d5080a0bba006d0cf02960224006808101ea007409e81c916162c442f685310a7a15242a587bd161e2c345898c2915f613343dd813f121248ac28a401d8982006c044808101ea01c4a1290cf029602dc330959d1c125b540828117032605bc070801d2e9610a2038c2bb29aa1014179401d816e01640828973029612b426086612b3a038430084cb003a22f40ab8827261e3df40388f1c82df064c25681cb099622f445d8827239e4c3c4ff8f1c82971764866414389821984ace8143057613ea0a1cdad286a4ab208bc10500b2043c867816f012e04dc09785410a8e0d745858b7b16be2e042ec86fd06c606a204bc105016e0c9418e82ff292652a4a1a84290d0902260448893038a046c04b80eb8036130415e94d5238248ec20892fb1c124d3c3d78e2303ba170417795ef022e26c4917937101d6050c86a40978112006c0e2811b1126130415e94d5238248ec208965b00f202d40f283430296025c0c483ab02f657ca0c4c429123a1a120bdc3ab05da1fac08b814397ee2e6c6024097a19e025c866411b857a48ec26094d50822006c97d80b50cc25674704811b0f5e0fbc38096188237016420881e50936369c108820d0d0a0fdc17740898036130415e94d5238248ec20892fb013a1984ace8e09284a076496f81d304ae0bbc21895ef022e26c42f69537043a180408d818900b2041409786770286064c26f8f0d02f612b40448e83283a3bc2044c55d011252642c4417b9d0a05ec7794189827a0724075833b0df1050e00d92fb09821984ace8e09057a48ec96f825705de10c4a6a84112bde045c0e989b103b217b408d821d0c02509402c8105025e19dc0c984df0286222c00d92fb0982))))) (q (q (q (ReplayFast.packedGroup 6 0x1304330861907c254e43bc809907ba2c7cace8401012e086c34f86f3023600a40ae846309a647842aa406f86f20512032c063003600346ba96d509821984a1284e9272654e4704959d163e180430c809907be0f740f585ed00ca1bcc352941b05d607741c6806f16261f7c5884063801a35d42f68063001a35d407e807103f643e207ec01b001a5b5433080b717fa506409685750aee02c417f963902f902c6183833d06920554133945280e3198433f8063003600346ba84c10cc2180430d95390eb61de404c8e152b3a1714b1c941909b6135c2ad97eb12e601c403c80b1030610a45b8839d0d4a0f8c083943b01f9041e0c981c1242a036c0858c8502261b2c16f8106822707ec85d4107988604f2038c01b01321984172807124620cfc5b8811a80e303dc08f95370d3627a409181410225018e0068d750bda006ca9c875b001a35d403180710166506ca0c81930ab6041c04490f92202162c8fe88c12bbe3f6a083c01b1c121304330959d27260034274963900e202cca0c855b2a72506c0c9921530365b5430c80651aea018ca128107098234d4a9b834f003a58440a541078eb6180491896772c460a94083810b821204f42ed90f0821339cc1af41078d8a053c09e90f1020e00f446d4107a08e4254aca8ff080e3006cb6a84c10cc2567470493930c320194a9c800d09d235d40af80710326041c35282bb073a04241f1831f02a5042633084c100364e4cace8e0902dd041ea9b8a1713060072038c01b09821984ace8e092726180400684e92c7235d4a12817b00de041c26086612b3a382400d80710212042c13584a30a46008a0bdc15f0036382426086612b3a4e4c006816f89d258e4409941909b6042e26086612b3a382400d8071021604220afd393001a35d4b3b8108829f3bbc7828f03029e3a92051c0a309b9054e3288f49032a405a0a2c9e90f7e099c8df822f0d5105060a085db0bbe45420a0d1570bba453a091cb2b05be0b62089cb950ca62cca050d435295e0d62011c4f309b90036006801b0046361ca0d80b32832130433080a10d76070c2bb81228143006c90a8d8701664e4ca9c84c100e604bca0c83d1027658e4108811309ae0284956413da0b6466c36891748047006c9c98619001a506c90a96d50046024407d902500ca070c00d90250e0a01e4059941900aa1304330868101620f442c8820512e62fa421485128047006c9c98619001a506c05996d509821984a9c8e092b3a0f4403286f313ba070c0838023063a10a40e394348047006c05980550c321304a9c83d11c125b54330959d0de6041c4b9941909a604d40118183003a50ea011c4c10cc2567402a9215004601ec10d826b05d21eb4a6a4089867643e2016c48108e900360068089005a04f40e48481161504ee2608073025e013c9a38033050a5062006c4c1005a01cc097801b2726003433080f9016a10740588141055a058c09d4141890200b209dc4c100e604bc02780ad255a083c0a996c481130224260802d0036003433084010866096ca2d4089811200b400d9393042a516a089c04f040d022600d802d011201cc9c981c506aa083ca2d4089805a00341e7801b2b5e0504044830500fe0eac8654089803602242608073025e19841ac80b101f103ae2608073025e02dc9a38064805b00b407581c880df044c03740eb801a006c02c8e1501d600b2093c95305c22502075c01b2daa4e4c30c84c10cc2567407540fd8036016426086612b3a1864b6a84a7046e0f442c88205026903ae03281c4805b1304330959d00364e4c30c800d2daa03f4016815502be03ac40b809708020514093809903d6129c11b820100ca0f4410d89730fd61fdcb1c80230d4a134c26b82c52f9a1552093c01b005a4e4c30c80eb102e1984260800d02aa025c07e812702de04ec5b183c7167d05be5828b0107862c52093d0b5027a049a0a2c0192d71049e58082df15fd03ae00680fd005a006c0aa84c10cc256749c986192daa05141958215067e049c032889901d5049e016800d01fa049c09e816e828b003407e802d02be006c0aa84c10cc256749c986192daa067c0a284a700ca12520a2c17b216a04f40a2419f801a06fa0a2c5ef160100b6006801b005a051418e866109821004219414580364e4c016800d00b238540cf80fd028a25c409381a903fa0eec1d78b6483fb2d041d28b4283532c1c0d48b0081d7224c07582d683530e8c5844145a726006c00680591c2a067c07e84c10cc205140938c15160e2c241d38b14805b003400d80591c2a130433081a9012e086c01680232e9a0d749a29596812f27a41bc80968353006c9c9800d00b238540cf80fd03510776083813706ba134c4ab84a682f732e40bd8b09076a2c120dfc3ab024d06a644982d716122c1417082fc833f1304330959d0c325b5417f9493033d019605b8064823f047c3f087cf174905ee5a1974316a105be5848b15077a2c020afc0b7037d05561a5807f2f8236746e193bf1cc1052e26b84d30aa9051e0a680328163130405896b4828b4704b52922281fb003407e414388f614c423b413f83ae0b02097c72f120d04b626090250845049e0fe90ca823f2dcc3e38b74810f01e404397ba82372bdc16186a48207563c2aa40978f7e025c13340eb960e2c2421282e6811301cc04440b18822103435240a38a7a) (q (ReplayFast.packedGroup 6 0x8348f7914084131ad47d9407b828a08242eb85eb00f639948a2829d23b906869878aaf034240da106c6b5201d081635a8f2883fb08142824099828a026410690d0813311f49648099042207f4030820f24ee20a441086b50b0d084635a900a841f192414e86b5227908368d38fa7201200dc53342098c22185c27c82cb2a5e5222103d31d092e11da102c45508e5080e39189fe8403141ca3c40999f023c8c7d480991ed507f635a916283f70034a6d41eb815e23e20f4c47d02a90776332938b0c6d00a601481c083a313b4aee41c185e200341e04029805207020e7c6bf001a3b2a0e6d3210c3a05920e0c6b50aae003476641bf9dba06e632e823482d3247c2618079016a05a2014c6b50051063623e95f10a3e5eec53984c3016a063423e97bb24760ad40bd416982d2038a0c6c1e5069a18e42fc982127d502be30b80ae82f74e6c2fc867e82d30d4c0a8847b0c7217e42a8408d872e1d54046410f88fa197a013c47d004d02be9ff80d8805305ec01480af00d6043cbbf8f5c821f29cca3f91051c0240aa057c17b00521afc006806b00f22a447ad806b001a409403c8a91015e173c5399102815f00dc2bd930f2ae6033481480af07265ef2057c7d724ed00a6014817a804f12fc239802680f7029c86a402b831a44ba014c0af1c1203d435f81af00c200a48848f5d00d611f4a3f92c9205642c48ff9572805300347ad80371c42386c70f806b00c216042bd847d021e40a4014807b03a22b9c015824d117a42bc1c988272f7a4c3a03dc47d00b6140422e8b77055a388488196290a365bb4010807b16f21334651851102d24c8446888150e7a1ebc49783ed0f4a2e12087cf5b006e01ac03084b10af6043c0d18f791c02474458585d72206072c88b81c0815f38240dc86bf039a01ac05781bf00d507360cc810100d606bc3ea81cd2212389c0139104839b003471081c7220501f623e962911f24d0c03e939a838f11f49ec88f901664d0c22d97d48373382435f824d037201ac0df8901205506fe006947f205106e603588fd037244248698e27034a009c23e910509d64f620dcc8fd001a434471081a508fa23e49ec84df0e3613c4445836f220506be7eb800d1fb106a62b9826c833f130c03c851f0a36038a0c1c0c5018e014c0e14175833205d20bfc0ed2cb601aa020c0412ca2521208fc13f023d05f6006847082f711c435a800d21c105c63b2860f296a05c445184912d2505c6abd94b482df15ccb794163a6162094973415f8b023e4a0a2c4ad02890576b8990568007067465b80030741055623a9657028d054e22084b70ffd053e30386d082974d6c22f41498942022494d414589624032090c1af0241003e147800e828301cc271413da66619e209dc5b3261504b6985889a824f1cb423c4123ac0620949424121a622524cb6581e8823f50ecb45411b834a1b42089c5d921f9042e03984d509a21cfc01941098aba196c16a800b2ea9041e3ba85ba81fb1a5423d40f780e614bc0a681832d850196216842700c903ae171920b2f7502c60d581052a1102bea3f902a806354443c7967928c259d40de802f00625a7a056c28d080502ae6678beb2a9e166c0bf8cbf19fe0eb4665401d89fa0072053c6c5001a1acc87b40a3851a434a050c311050e15942d78389032e4a9442981cf109d0266030837c811f07ec0474097825e108423d408f8d661b1c8aa408d8242488c05b8130811317a4b75402581720092038c4bf042501be263833680db1cbc0a4401b8692006a016c4c3011900a601b808e804f05c49db401f887e4d4a00ed0251315006e1a98b1c802f06e48c684bb1ff5003617c800d098219849c9959d00361864b6a84c10cc254e4704877725964b74b1c9035004e4f92006c4c1001a007400b8073005a006c02784c12c765b5428c801e803b005ca52801b002e00346ba84c10cc20074014825904b6100421d40298cc2130400e84010051018e0448109015d00a600d8017009e5de4011c4c100e604bc24082ad2385007600d800d1aea17b400b8073009e007412c8215041e59dc0118029027602d401380b301f2257c4a989690fc60222014c77907220f92011c01b1c12094c12d84c10045007600d800d2daa005c30c804f01d6006c0279779098201cc097848128b60ab495680ab015a14640a681632c7200743bc87b1072248b411483e4804701cc09784810141005e00b9392803f1984ace86850f16142200bc01f00c6006c006806f016201c40068063003e01bc00d80b100da03dc6ba86192daa198400b88fb014e049c04b8952802f01b46ba8661068a0d0419f831900464c0400b80291282254c161821b05a6495c04bd0c50fc225a2038c6192daa130433080970d02029c1ee8099039901be00d805501220b94036d0250e09008e2b78278803f018c006801b2daa13043308e092b3a01b401184e9272658e430c85210ade029c013801f014501b626086612b3a02cca0c845b061e4e4a011c00d00c601bc26086612b3a382400d96d5089a13a49c9953900da58e430c85210ade029c01380230f22054c569406f885e1e1498d4063801a35d42f6806280cb130415684730141018e031801b001a0194a0d83df2a7101960328063003600346ba84c10cc202c403886830ef20f7458f806f043901c600d800d00ca02c40318d752daa) (ReplayFast.packedGroup 6 0x409c815865d2a6900c6a888099006202ac1969735113e175c45f95de806300c4126849f215a0f548514099801a406404c902a81d7021c026807b2a2203ac0b58055283655a40c9824d02021f5435f910282d700a435f816e81d71afc81440ab8ada06ccab48019031652a40e585a30bae53fa03dce09010e01342b380b30bca01ec2629273015601ac04ac5e50ace410ca4a8a7d01d501ee015806a809b021c014807b01620444006814501ea0a6c006803d00c2013498488f10396113c228860128c605ac101927b0d6a475c81580952bfd05ae006810d8d6a4412058c6bf1eb6024e0068ea080f7021c014807b0222003414d84b100c2013498481cb0c4e01aa03dc6bf00f63c9c006820480f71afc04380290b021ad403d806109620134086407b9f32003403d4087812602c40bf8093016200a4704806b04d205ac0438169895e12b4882408781da031c0628053123e553415a807909865f1481280b3087e05a40e981810262195c2fc80872f7611ec29b85310d1239cc2658b87117a1394ac1902682d701ac076891f039601e4bbb826902d65b3c35a824d28e640aa0b5c0ed00f25ddc0c140e380f2247c0cf80e308f6188c24d40cd80f2130c48f80e302a205ac24d40b1819a1a1c058811f8d7e06ba058c11f019a003404980290962018435f80b1009a4c24ae081cb054a05f422290290b4e440a058c00d031a014c030910303a22b9c12688bd016222fa0c6c00d00c212c4035851b009a4c240e594fb02fb1b14885416f893e42ba09cc5632615047e10380cd853609a4049802900c2033435a910503a22b9c12688bd117e227441093b12056014c55440cd8052024c1348e090d7e1ad488480cd00c212c4059806b205612fc24f804d0a3613949d890b126122284a0d81cb0d8a47f40c9910d04aa17a492d40cd9202014c06481933036018425880b300d6389c869824d097e127c026851b2dda158c2b890b1261258e428b81cb221a17a492d867e8147094452f409980c22112049c0291c12024c04c82070146003408886bf00d601e481293bf007a112c81491031c6a173cc0f956d019a4bec08f97bc814701ac704802901260264103800d0222132415e86bf007a112c812923b2dca072c0ec86352f360334a32941d104a4734300824d303e4ca419c975881330634049c0930d7e00a401e8ea104d24efcbe486b5205601ac04c80a30326550c8828ae315ce42c4bb188bc814755b441388bd15ce441204cc4c7277e40acb7286230146590404c40a3a77e40ac01e80cd1052227c228860101465f44af190b0814700f40668829113e11440668829104220948e6824d21a604e49994099aa865a340ec816f24764f1c34240938d7e00a435a8ea1035e0184049804d2f520a94362910d01ea5d7c0514095822a2bca014c02903f600a4178402b834205f2014c02b1d8201ac0158029012a015ca408ec6812b00ac0e78e09005200ac76381bf012a3a3405a84c3204a026204ac47d09f20b8c9a592e31d1a5eecaf894770a3e02549cd85f324760d041a6862103ca15b49279287086e0bba0dfce09005600a476384b10d7e078423e948125c6005409381bf25a24e1a0dfc1bf1e2107866c08e8725a23992015c02b00d502ae05983bf08b6179433390352a3100ae055800d005600a40f0847083fb5b5c06941e180ae1afca40800d21f9073602b84c108fa043c47c8473039902ae035802b005202ac18b41a1836615b471e84bf0a3617948a1956b24e65274a4b417d816612fc28d856706a2189c07581311572104459081e106a617e2055c057290209a2015c02b02fa00ac0fe81a10052382403582bd099202d40068079204a11f491d84772c6e082409f86bf21fa13e417192e30ada188498e93eb25524a1c2d2924f0d26064c88590d1223e1b8c05587c10f8e33ea104c47d2be2147c28782bd2476072c264807908ee29cc00681e5067e1afc87e84f905c64bfc971816d263a15642eb9103049a40a425685b683fb00ac0be81a1005600a40358207001a11f497185450d7e07f2103c00d0a9d07f6030800d0b6a328c9ef41a18056063600696c682f7130c05a85670ae204c433185e50a3640d4b0e878c805700ac18b40eb8bca582a015c02b00d501ee2c08f96805700ac05a80291c12130c812807b0d7e0264075415f86a65b22075d2ff290211f417184f9012a0174bdd931d24764e6c1a0975d0ab217ac1034099a90211f417184f90836185c9f6409588fa03aa03dce090d7e409487e84c3016a11f4bdd95f10a3207749f5818d012a18cc0bd402b805201ec04c802b0b02057a015c0610b021afc0d086b523324bdc01541a18b0201847cc8f9725ee600493f8f6680f700a403d934b0342382435a8027234d06860d0934b0d5e402a0d0d34b034209dc87f41a1a6963d5a03dc07b00d5057e35a90008133057c2c091971ffa026413b91948133057c2c08e5f1ffa465c09583fb225901ee0148e090d7e01ec04c81a109f2520423e82e325c600540fe8206824f1cbc09342078d6a18520fec7870bd64a1c10394b0834359e4a3084990c2e07f4a40847d083611cc9ff409981321ad48d3409981321ad436291aa813311f4b10967d085e1e1430886650e224e24a44841b08b101ee04c84f925fe520423e82e3006a017420d807b21a208240d088291042))) (q (ReplayFast.packedGroup 6 0x4fdc197871f2c010b06007824c857f047c11a888304e10aee304803b04920e0a0cdd747020d038e26180e2819b02d4066408dafb60232056c19b01590596374816480db361c03641a1aeca068200dc3410035059637081648567003c13a429b897a0a6a157c72304290a9eb89820c853f08348498270853b0a8c060429b856247ac5d3429986a618e4acc41218ada048200ec01d0d2d07fe00e81fe852b00743d94293803a149a0adc01d02b508ae00e822a851300745cc4285803a51c213fc01d2cbd09e600e960884ef00747314275803a432a137c01d1f3d09b600e90f684d300747034267803a382a132c01d1d01098600e8f5484bb00747a1425b803a3e8a12ac01d1ccd094e00e8e0c84a300742f14245803a3c1a121c01d226908ee00e918e846f00748d04235803a43d2118c01d20b908be00e9152845b00748a34229803a4552113c01d1c81088e00e8f9a843700748cf4219803a466a10bc01d1f39085600e90f2842700748bb4211803a45ca107c01d22f5083600e90d8841300748234207803a416a102c01d20bd080e00e905883f3007479a41f3803a41820f0c01d2045077e00e903c83a3007487c41cf803a43c20e0c01d213906fe00e909a8373007475b41af803a42620cfc01d2321063600e90508307007477d417f803a44aa0bec01d1f2105ee00e918a82ef00748a64173803a39720b8c01d1e0505be00e8ec482d700747704169803a448a0a8c01d2265052600e9110828b007489c4127803a3b5a08fc01d2151043600e913081bf007481940bf803a3da2058c01d226d027e00e8f8480ff00747e8406ba176007635a801d00d6027406f406b8d6a047c36480b10d6a027c05f800d003a01aca528481021a049c12c807f28b6090a093c0bf001a430a03fc0bf0162010c35a809f096201fc0068029024e475cae3410d8d6a02fc006810c824f02fc00e8259001a52f410e86230716190a052c6012e55027e05280b1013e02fc00696bc814b02c425880bf001a029487081b9214902c600e80b1291e1ad406fc0bf001a0db205fc6c9003a049ca1583c102220f0400e80bf01be5b1a05fc3c1003a049ca1586bf017e5b1c02580f12ba20b6cb6790fd2bd609348148fd700d6064c08084e5294a4cec88140bf87820074b6380f10d7e434409380a5003a01ac8578481079e10f462d8407017e40a2093c6bf014a437a089d21705ba200a086c0a521c1042e0a48781100103de14f84e5034a05c206fc0f1055e01aa05fc3111a2901b626092690c6201cc23f8127255a014405988f927b21874085806d02ca02fa052c0a503f6037a05fcdeb01ed029606f800d003a027435f8fd7003a0274035847f021a02e403980a5286e096406f8127055a1afc704800d017e05140be40bf81be003435f801d00d604340a8857b21a25ef414680bf104e22f4a528ae72205029600e806b01be04340a8857b0d7e003485794a52206044c05241518d7e037c006801d25e243f20a2c01d05925d82081c51f0205043600e80df001a253cb6341039252008a06fc01d25e201ac06f830281fb5f44a3b945281bf007404e80df028a1afc07e810321fa3f4c87f93b30219040e08180fd81be007404e86bf01fa1ad40d79109220a4ecc2ec815081fb007407e8ea082a30294858410d837242aa081c01d1eae03f623f80f111f24dac9ec40dfa94a0072044c56f011102aea2981b7063e07cc339821c803b007470b80aa803b007406f40eb8e36189200ec6c90039037e0068552811b06cca0d856d24be062ca54950508120e5c04686d90dce2972055c01d039e00742a940a191364c7a049c65b261623ba043ce490b1901ee26380790a3603f491d401d803a0702026c0252ad900c62b383b3098e01ea014c78328c617ac340957717f2167c2fa8674803b00a40438031009a0072045c56d0366528c2f885a2809b01ac076957f016a598c03c84c32a9a247cbe289af056a022c063804d03ca05448d8939b0d2a1d74098408b81da5534152957f098626bcb3192112d0e00f421f804d049a022c3579354811742bc86890290142440a026c0ed2a9a0ad403c80b50729007601880870052382400e804d001a024c06f800d02d21e0c0fc85d71432132a03dc5e50732123493993fe809b01ac006902502f5007601880870052382403d806b204a01e426186bf009a00748818f5b20521ad488482bd25f648ec0e59833049a074c71e8a9704ae588c8819029095a4344b0695c5272a5074579882909be18042eb85dd1042193c885808b0e72055c0818caa803b1afc026803d220613f400e824d0aca1ad488482bd2476072c05597712df6193445281572c5902ae1268f5b2eb223fca89817681330e24147848880f700c404380291c1201ec035858101961d1404c844b0156112403c84c7057a4bec0ef923b07de5b940ec8339063210ac4f885f32bae1b64bbe40ab80d61afc7ad90d12c1a55b4146882d104a21b48e685e50a36189ca7581cb049a5d640b9409980d64d3c04c84fd0c99026693c806b269e16040658745049a016401e86bf1eb6434447f8c9f283a0a94300923b2c32297ca32407b8052013635f8f5b15c642ba018c031009a19ac35a81ae809b1514018c07b009a021c01480eb2a2200340188055283655a40c9824d013204043ea810c813309340068061087e) (q (ReplayFast.packedGroup 6 0x23cc8fe982f03a2013c138800b04ea0a8c3b28df88017050428f801109060ab48e792f1039e1574006823509763824129805102b6196c0848163123201ac00582a50206485c068838f0f5a06a2027c215001a08d42ae84bb002f11040b1400f801a0044027806504c251fc00b97f10b3209d41268235001e073a032c04f00220194130806d03c208540e7809302ea0932049c47d27b213fc70481cf001a08d40f088fd039a059413a811f058618a43b283111a3101b600b81e104e208540e7806d28420932036c00d046a073c00888fd04ea1d942ae844103c200e4030800d046a0a3c9858093103a4cca032c06502de0034008869904c201b469c406582de013c1308065001a09c40358215046a1b7c0e74065929e0042027c04f2a220982027c01125e20984bed801102de015cae88275049a01360f083d50429008e41d8070802308340118011009a003412280cb0222092c117404d8046004456d816e802308340088042808b01940cd4043801a08d2008c0110046010c02283cf019602e407c40458cd6010c24082ad0d3201cc008945b294a008c12c843d0c0e03bc06581e3055e0a446234043841a09c40068023008a010c02780948087008c008800d008a013400680230022010c04c409fa87205844254095a1824f0c16e404d846a013413a8279283d01360b3809f2d16296c0264043817255bc02184b700d2027cb8c8289012a55b426285670bca5f92025c51d009500961418024809b010cb17804c813302e4169822e812b02e4157828923a1005e06584b7002d008e106800d29b6008c13080ab046a030c0088a45049a073c90186071146226c43691cd012a09d41498099001d0256030849f0db6025408f40c38022014c70481ab020a54340e581db03aa033c13b80c3093e08ec121851b18da50ec98240cf802254340e580cf01bf09c428d80de819f04140d580530187018427394b28157098401180ab046a05bc0088a45294a03c4b678275049a073c0a9827081570984008837302dd008e006802304c20044a88843f042a08d406181ce812b09040554071887e4cb2011c00d00460984a6d816f002203c4b3796cf04ea085411a824d0422073a011c0112a22032c00884fd0046078c1578265042e0974a6d826f002201c40be945b09020964bee82d080e310fc3b34023aa2204841324011801a083411a809500460044901889b239e229c35e81f30bd21eacc14818d0a3601c4a7d84a10396033c948409580462b6c0088023012a03dc28d80df049a158c0cc9473029e072c3af94fb03a103de0118011012a4ec444d88a7087e09c425b95e10a1e044c06fc4ab05b1025606f81cf0196025413040dfadee073c1fe827081531834302858f0b1a09442b0855f11650046008843f004602a41038203018712ec2ae812d240502a610a8011097610fc0e7855d025a4ec2008c01115b6008a008c1e1042a098405481bd036609d4008824c8153506c08f824f23f609d2011c02302dd012e3d584c50d4a2bdc15b92170e720892011c20d0046012c11a804f920601aa025c023008b032c0884023a9b6008c02780a9008a08d4025818d03fa037a025c43d0c0e012c0618275032e03dc98f817f11361af445381450bd260a2061c60705b604bc138404b8c0e012c13a819701ee1d940a8855d0235012e30380f10096032c16d81e3055e030c6238193039e4c7c9ab866d113606fc52981ae808b011413740a9809e008c2e680a8825f12dc21f81cf263e226c089c139049902a613781f902fa088c02384b70cb602a410b860708a2007c44d825d114e1af4af0825b0a1e12aa054c17d14a61672027c43f0046013c1378231047603c42e696472afe01a412182e50381013e0118247291e011605f81fd02f9008e0b7820d046a008c022804f013f181c035924d023d013e011804503c238240a0851f0a321a642408607098201cc09782d9009e047c18081ce809f0ab42f592172cd616ea022c02302de1184115843d009e084c04f820902d2182402280a903de08b2054c481055a02cc0a0869900e603c40fa81470151013e21e94db046a181c0278481055a1a640fa846104560984054c1e70282147c26084812caa0ab434c94a500e604bc02580f1020600ccaa380a9029a14ec16d811304ea018c3cb82cb1add013e0d0804e828f012cb238146809f1204156869903ea181c0f3814100e6013c0a6803300960982027d64704c1008ea6d82e902de1304039812f04b2013c70480b901961204ab186990282008c1569655286e147c29a811305db0b6411a42eb91364d420d0c0f104c1025605981a101290ba60b782478b9a09820f7c24703dd0b2e3b087650435084625d800e832f0b2c10840118712159414784bb0202065c55b849310a60044a7b4297a47e49da0f7c29703de4e7484f94aa851707bc14594c484974594030824b27b90b9e985932e8007056c00142e5802609d2170c24d006e003411a8215024612ec8e5872304ea0784ae6935f0a0e09240ab95d5023d0b7eb0193a685bb3b0476589031d790b6635e81d085af02dc2b6813085ab136409842d384de084c9fe823a85a310f462842cd8c120a2cb7e42cb849e04320fec28b03de0ec20d4c1cb08250016c0d81a8800312f41588c3f0522001400081fc85931bbc13a42c58aea15dcb1c951a8587) (ReplayFast.packedGroup 6 0x12f4011405fa762227402f407180e609d40db803f2d9e03c42cc8087097a08340b78061007a01c415880d32ec620ca038c03f00e609d4b6780f102de01840438071046a0a6c08f407380e200fc04384bd046a0b040d5823500e605bc030829b2836047a039c0f129ae0f3c15f407180a600fc335981b291e032413a8901032605bc0308087097a09340088389055e1272011c02301a501b6a43957c80bf20cc15884bd24e2017a034c6591146228447991fd0d5a02a433c4011802208d2020c089023d004600880870082529435b8a1d02ed01060208087056212f40658003058e001c07d816b242a252409391e510ae219c2ad805e8083021c15880cb00060b1c0408041000d00460438007291e00440b7405f8cba0ac425e883311ee034ca5080d500be060c0e584bf0a3611ec34880248023197415884bd000e004403080d3106601a4480820d049a10fca714069856212f403080d31066227400881e127620832020c0fb242a00741318b26807f021c013c6b700d500467048027000609c450e826c800f0984000c00703c20044000816e804b12fc0c440018002021c095811f2dfe09ec1064011800609b4020802500220964003945b03c100961388069007e009425e800703c209340b382b12d1609d413c828d275a034a01fc01104b2024ca2d803f0ac609c49f49524807f073c012c093007e5c641648024807f4bc404a820c804b4bc4106401180da009404c80b9019603e41e7844b002201c4034803e80e3067c35b8176807f112c0088071007e502c058407184524dd40a440258172032c0128073090236fc036c099000e01c480d4025804a02642258011000e01b49fe815c80db112c0088007207e287481d402581320094b8993fd00d9009601280990896004486190b50dde0262012c16701325a2c18f96fb004a137c38997a102650096ad08025272901c6b89844b002201c204cc20d000e4dcc0f04093800e0782038c007205501b600190ec807f0a0c1554007810e001c04982a6800f000c1368e0900d6026c036805f000e01a413880410126083421f809902de529410a865d1676093424080b901960964a1b97cb046a027c0e781a3007d01b604d8093041a10fc04c816f097a02e4065806d04e201cc24094a5042a0ac432e8b3b049a08e408f94372f96034c11a883b00e2073c04fd7350a82540a020c041023d01b62308093041a094c065829f022201b408f81cf09de1acc0e8409b84ea024c377820c81330264049820c8133000c13d826c812b08e408f40938126000404a809b02dd0256043809302de047c978964f039d024e0498833104e55cc0e780931066219c000800309f24e9413693ef023d024e001928f04d902262478270810f000c1364001846a000c000826c810b226c46a808708a501b63209314807f55b4414883d007e1394a0b80a502390146136836b04e1012e35b8204802f12e442b40098012251a007c0ed2afd002e32d813c800707ec005824d0022000c00781cf0ac6005c0ce8253001a08d470480cb00a205bc025803700da09c423e93430c621af40e885e9011210bc083406d888212dc0b1405180160934001800f039e158c00b819d001a52941388441096e08d40ad82e6801f0044001800d046a005c26292f10bca159c9a5816f04e200dcbf292ea8017000c006823501be005c0088003001605bc01b80610172032c07a8e0900a2073c2b9800d046a12dc0078275034e0a8c3b2829d13a604a4119882d1052072c15281c92bea2234410805b0a0204141c383cd07960c2c20a813502ae021412082f4801f000c704800d046a094c00782d8801700440018e0904a6002a032c1d1001a1af411a4051816e094c006823509f24974a87964905b1012e05c857b038a0a2413a82a30465003e2f487ab085e042c00740178022000c0068e09046a094c13081c704e2110425b8069002e093402581cf129e0acc0b78563001a08d4008859903c2066401c804f8202196c99f88b1117220cc405885501a609cc952404b8166116c02b800d1c1213e492e845f2ba20fe4c0292e4802f02cc22d8e0904a6003411a97db11fa088400581cf04ea199c0b7876527120aeca8795cf023d003e02584aa8017120c02880b70442116422d948a800700440078017049a000c0ce81cf25e20b840b74003802e0abc00782150016093425d800d0005002e00b82af0196078c10a800b001e02e400881cf25e203d40274017801e003411a80110016140402d80cb020a027c9b9816f002e064c13c9265026e09d40ab831f023e0a8443140178022002c032800f01960044005800d046a016c280809f039e4dcc0b782150976157401b801680cb51fc138404f89762bf4027800d037609d40328245038200dc14682de80cb12ec09189cf0371013e4e781708017003c006801103c208d4005819304fe068c0e783f505b1002e10a800f03c200fc065800b009e073c05c80f5001a08d42ae84bb02b6250c0b1404f842a003c005816f001a08d40f0803f019602ec41288a700c212ec8e891cb049a02e407a8011009e019423e82712ae2110409d406584ea13e40f092e308ae047c9fb831116bd013e05c800d036a056c119400b801e00340f0821500160abc126815b1209002e0f0800f00224bc40e781a3001a08d401f8215090655cc41688251056)))) (q (q (ReplayFast.packedGroup 6 0x2fa009c001004611f400982bd09920084704802b005e10c412b82ee805f000496f8b1a8057000400e805d057a1324704834100ee028c0f88b1b006618740c292da802700041a688ed00265cda011c027000200847048023098611f40d6851903ba02bc33f402380a20002002c0050046009e11a86ab04d9008e000802101da382404e80e5057a01845ae402180021c741b5823f04a9007e1ac92170e724e8200ec0b50001002615080372a5a471c0048828802f0f448fb40078002131c1388079294a146c539816f08f608343118017059e000c130800700332b8c08f4007859e000c13084c700f211ec00393bf03c1001e136806f01fa001c1264017803201aa00ad0250c22482c14c86390dca48ec1a680d903c9004e333863a80231c741b58254800f0fcc13a40038006014c03585ab0001000e0f08005049a0034136800300020044b438007050201aa003c00307120404003800100220834023941b03265a1c03582a90ed25cc4435889b10a205e42ad8565089e0044000800500060e7ca0d81c32d0e024400684df29e600c410a4011800a0034003800303c20834136824d023e143421f880706220a1c0098869107a2174041802702dd00160068007000608340088005002a1d6c13681cf042a157448081e109ca0694036858c800b00340088007000202cc2639825004215cc002816f0a3604c41368657003d00560068001000e083421f8015003a06aca0d8003073e59bca68823d0ab609b4035811f002e085200ec0070022003413681cf2f6e018a00ac001001a000c1cf80b32d0e03b40628e091202031c00a80510986409448f801b066a074c0c08131003a008c05381d080470e7c90b8023022d007633186651c12003405381d1242e1df417b91b3012d0046001839f0119001e02b800101660034003810f0986409423e947f2ce607ac008400780021a9c0b780072dfe0004bbf802b0033003401d4007800e0034136400780021a9c0b780012efe001c35b81de800f0004bbf80390081000e00080b300065dfc02b827530366094235800d02de004400396010cfe13c427f86650cc607fc01c80191c124e2200cc173044e5c8412a4007801a00440b7861b0039000e001800704ea1de433286830c020034000981b0166013c2638570800f000c33282752cea09f4bc44003800202cc001827530365744abf9675037a1e3c00c802f092e12641988007009100be00182750f1e06f4b3a981b005e0b5cb50866301d6518413a402f84ea1e3c34282750f1e0122001c0030cc2195c13a804b005e0004c12816f303609b400fc1cf041a00f40f0827109ca12d4033937f003e143c010824c809f01c4136404b8cc20004c0d826d0096013cc0d860100e3073c031c20d087e078410a8def0141013e03d81cb03b2073c106832103c1012e00086610cc6126401796e52abe55340769621009e0742017c001304a05bc106803d087e1984c0d826d039e078410a8def09ca56fa001c00304e9001e09880dd0315000e000982502de606c00680b3000e012c5fe846b0362005406380ed0cfe04940179653000500be26197bb005e04c2025c0010166012c26195f12c4e5f64098404b801a09b4106803d00020074b43804180d65c84138401d808209b2001cbfd036200741318bc5191a0a540258003190e01c407540038232045463b80031751001e00098253036003405983c9090a04c403c902500e62ff40d885730aea031c076801d04c619fc337802f02861a043c28063014e3254003821a805f17cc37282ff2abe1e2c0748683030e00ba039c001304a1214812807901660f24098981b001a01cc2b796e50a361b9433f866f24164e6c2f980e906821bcc2de975d0e1e1552039c0790af2608436e86f1012e557c31c815f01d101c6376962a80d312ccab84061857a1324ab280e72a2a01d40eb887880bf327ca2a80ac804f000404e8026809f023c00686c70d7a08ba01fc261032a078201dc6b704d90006000807e805700341148149091e05da010c57303b2131c00680b529d617542f4840b03220084a9f85710f6d004603c84c303d1001e10784e503e5000e1ba92428003001c0008011039e000c01f4027804e09b2001d48f02de00ec001826d1c1207dc0658041049200ac15881ed042901361ab834502da107a000c11f0002098400881cf00aa59d4a88956904ea013c704824d000609b400180cb009a28740158270809f59d413a80552ad2000c0b785cd04da01ac126876902b221b410a8839294a245c1384023ac8a0c9c1b882f680230004130800300be01c41068011088201f4138401180d200fc0118071041a253c0b7803900c2021c02f8011049a06642b184bd009d01c6043805f002219640348023049a158c25e843f10120baa034c07103c1017e03881e1010e0ac401182af097a09349b18851106e017c06b806102dd017ea47803e8047017c106802304ea00fc04380690d5608d2034d48f02de018425e82b101a620cc41a88671156121c6f4811f2fda09c202fc02304ea01c40f081a5010e12f402384e500be08542ae8069046a47cc042406da3e62352034c55d087e1964036405f80e20784011827504d2099c00887650b5213940d28087051e01a49d8402380e200fc04382db11fa0784106816f00c2008c10a857300bd008e043865d0562) (q (ReplayFast.packedGroup 5 0x1a8431580110942019c234850f2ed20bb200bc001003a004433382bd004a1a84539863b00ee19a40108e092712003426396ed1466016c3798017264218f4387925d01fe606400d823b000202740b780670882000c00282432f364eaa012c7ab00c9006e0008003052202740b79277105a217c000809d02de0b3435e81448023000415e929100c9000e0018261000203b4002801b0022009c066803500ae083411a981d08a2228c42f8025023d009e00e80012cc603b4002802680230004076921500020144000801b004203b47048005013a0af495f8a9101ca004403a835918fe4882013c05501c5006e00d8026804b000404e82cd02dd006e00080ed098e006c0108e09057a111c04e8b5c80230d0ca264003859e000c13040058022003400282ec8047000429e8528803f002410640198002131cb728025041648ea008c00503a21acc136400f80220002005c00109921e9c33486a4800b00142f5800b000203b4007808a8017000400285eb013a008c10684f904020134130800100460834002801f0efe1dcc704800b08fa38f417194b92f75002e00080510002007404e816f006e00142b68023041a17ac941819309f2007c3bf87870eb6006470484c930064fac1428657253659ec28780c1105a209441488f3114e2084005823b02960aec02e817e80171d6c0338069006e002c11b401f800a15b400f820d00470064004c001013a00240b7401f89f24a1a00cc0051c1200a2009c15b052d00261308adb04690016000800503b217a4c01911700a100160028261001208340098001013a00640b740138002004c11a800d00a200040028009002608d47048021058a083400f923b03a6075c13582ef2ec210c490b827503e209e401186d92d1a376a011c39701e600744b9818f00b2072200fc0011c120b1400682b9056a007c31c920b0dce58841cb802304d6485c17b93e101b60382011c00103a65ab200fc001056a0ae403c84c3005a11ec28f801e802700240028001041a02740b78adb04c100260048005002609840008291013a05bc01b80bd105a217c166811e801300040048023057a0084704802b00f206b4156813f0a3e485c13582ee8057001413080010046004cc01809d02de00dc015821902f612cc97588251052229c41094e52c6100ae000809d02de00dcc01800d04e208540ad84410966157491f80bc8027010c01140098002008cc01800d000a11f4009823500560a44004402b80020274015816e8013000404e816f001249dc41288a704920544086817f14a6019c25984670cae097a004c001013a05bc148927710522084970817f0c120022015c17d0516) (ReplayFast.packedGroup 3 0x9d402e92e3039e0674c1781d10016595c07e8154801700040d6851908fa382415e9637008a002c01193210ba50026000801d08fa5eec00281ad0a3229cc261800f1c1207749f5801505c60b54ad540078002131c00180b9041a005cb72800908c20064003860b023d001e0008003002202740b7803708a2229441780070176000400e84c703264a340e74019800200443118003017200149a780190c02507401f80fd0511006600086852a36087c10e805913ca0bdc17780db208617a400c401780020144008c00d000602e400f800114e609c400080030172001400b803f013a05bc01b800d0176209445382bd004a))) (q (ReplayFast.packedGroup 2 0x260058235001a00241068001013a05bc001843f001a09b4002824d006e02e432e8ae31c1e047c412889b01761b4cac68193007e0a243008a5080170004001809d02de19ac0ad92770002007441591fd104a4734416886d10be000c04e816f15b6083423e97bb00f2130c002824d04a600dc166805f023e) (q (ReplayFast.packedGroup 1 0x600094da800701ac000c001000a0934003805104e200340088441042a15942598001000608d404e801302dd001e00082531c12002410a8a73000d) (ReplayFast.packedGroup 0 0x2003413686b70005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39381 : (runProg 6 (evenMask 217) (s39381,get4 s39381 0) p39381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h80 h85 h86 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3314 u120 120),Z7143,(R u1 Z3 1)⟩,⟨Z904,(R Z4344 u86 86),Z904,Z904⟩,⟨(R u91 Z1584 91),Z5127,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z6313 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨Z141,Z3572,(R (R Z7305 u16 16) u80 80),Z141⟩,⟨(R u21 Z1097 21),Z4550,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1853 108),Z5361,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6723 u104 104),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3840,(R (R Z7478 u16 16) u80 80),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4753 u8 8) u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),(R Z5550 u36 36),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2952 57),Z6855,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z648,Z4104,Z7757,Z648⟩,⟨(R u91 Z1429 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3197,Z6986,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,(R (R Z7193 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z933,Z4416,Z933,Z933⟩,⟨(R Z1631 u16 16),Z5169,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2589 u116 116),(R (R Z6340 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z185,Z3637,(R (R Z7399 u16 16) u80 80),Z185⟩,⟨Z1114,(R Z4587 u36 36),Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z5394,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2854 u120 120),Z6753,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z488,Z3876,Z7520,Z488⟩,⟨Z1351,(R Z4782 u8 8),Z1351,Z1351⟩,⟨Z2207,(R Z5671 u36 36),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6893 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z688,Z4148,(R Z7809 u104 104),Z688⟩,⟨Z1501,(R Z4896 u8 8),Z1501,Z1501⟩,⟨(R Z2377 u102 102),Z6084,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3233,(R Z7014 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7238,(R u1 Z41 1)⟩,⟨Z989,Z4462,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5205,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z6464 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3692,(R (R Z7431 u16 16) u80 80),(R (R Z272 u5 5) u38 38)⟩,⟨Z1194,Z4638,Z1194,Z1194⟩,⟨(R u101 Z1996 101),(R Z5443 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z6783 u16 16) u80 80),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3990 u8 8) u86 86),Z7564,(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R (R Z4801 u8 8) u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),(R Z5758 u36 36),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3110 57),Z6922,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4236,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1517,Z5076,Z1517,Z1517⟩,⟨Z2418,(R Z6201 u104 104),Z2418,Z2418⟩,⟨(R u56 Z3266 56),(R (R Z7053 u16 16) u80 80),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7271 u104 104),(R u1 Z89 1)⟩,⟨(R Z1037 u116 116),Z4512,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1765,(R Z5316 u86 86),Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R Z6606 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z347,Z3752,(R (R Z7451 u16 16) u80 80),Z347⟩,⟨(R u56 Z1216 56),Z4684,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2122,(R Z5474 u86 86),Z2122,Z2122⟩,⟨(R u121 Z2935 121),(R Z6821 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4024 u8 8),Z7695,(R u108 Z595 108)⟩,⟨(R u27 Z1397 27),(R Z4831 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z5796,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3173,Z6947,Z3173,Z3173⟩⟩,⟨⟨(R Z771 u80 80),Z4292,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1545,(R Z5093 u86 86),Z1545,Z1545⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6264 u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u56 Z3282 56),(R Z7087 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,Z7160,(R u1 Z10 1)⟩,⟨Z908,(R Z4358 u86 86),Z908,Z908⟩,⟨(R u91 Z1591 91),Z5136,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3591,(R Z7312 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1101 21),(R Z4558 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1879 37),(R Z5375 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2807 56),Z6729,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R (R Z7486 u16 16) u80 80),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4757 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2162,Z5586,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R Z6862 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z665,Z4116,Z7766,Z665⟩,⟨(R u21 Z1455 21),(R Z4873 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2351 u38 38),(R (R Z5972 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,Z6996,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7199 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4426,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z5176,Z1641,Z1641⟩,⟨(R Z2593 u116 116),(R (R Z6345 u16 16) u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z189,Z3644,(R (R (R Z7403 u16 16) u80 80) u104 104),Z189⟩,⟨(R u21 Z1152 21),Z4598,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,Z5402,Z1958,Z1958⟩,⟨Z2858,Z6762,Z2858,Z2858⟩⟩,⟨⟨Z499,Z3881,Z7528,Z499⟩,⟨Z1355,(R Z4787 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2250 108),Z5699,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6899,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4160,Z7841,(R Z694 u16 16)⟩,⟨Z1505,(R Z4942 u36 36),Z1505,Z1505⟩,⟨Z2382,(R (R Z6110 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3240,Z7025,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,Z7251,(R u1 Z45 1)⟩,⟨(R u52 Z1005 52),Z4472,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5219 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6509,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3713,(R (R Z7435 u16 16) u80 80),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1198 u85 85),Z4650,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R Z5452 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R Z6788 u16 16) u80 80),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3995 u8 8),Z7646,(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),(R (R Z4805 u8 8) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),(R Z5768 u36 36),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3136 121),Z6931,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4256 u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1522,Z5080,Z1522,Z1522⟩,⟨Z2427,Z6210,Z2427,Z2427⟩,⟨Z3270,(R (R Z7070 u16 16) u80 80),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z7285,(R u1 Z101 1)⟩,⟨(R Z1041 u116 116),Z4520,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1789 u36 36),(R Z5320 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2740 101),(R Z6625 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z352,Z3763,(R (R Z7456 u16 16) u80 80),Z352⟩,⟨Z1233,Z4700,Z1233,Z1233⟩,⟨(R Z2140 u44 44),(R Z5481 u86 86),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2940 121),Z6830,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4038 u8 8),Z7735,(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),(R Z4840 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5815,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,(R Z6951 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z775 u80 80),Z4306,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1551 u86 86),(R Z5100 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u108 Z2467 108),(R (R Z6293 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3293,(R Z7110 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,(R (R Z7173 u16 16) u80 80),(R u1 Z17 1)⟩,⟨Z918,(R Z4366 u86 86),Z918,Z918⟩,⟨(R u91 Z1598 91),(R Z5152 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,(R (R Z6326 u16 16) u80 80),Z2573,Z2573⟩⟩,⟨⟨Z173,Z3614,Z7347,Z173⟩,⟨(R u21 Z1105 21),(R Z4566 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1885 37),(R Z5380 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2832,Z6738,Z2832,Z2832⟩⟩,⟨⟨Z466,Z3862,(R Z7504 u104 104),Z466⟩,⟨Z1324,(R Z4761 u8 8),Z1324,Z1324⟩,⟨(R Z2191 u44 44),(R Z5608 u36 36),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2975 121),Z6881,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z670,(R Z4130 u86 86),(R Z7774 u104 104),Z670⟩,⟨Z1477,(R Z4880 u8 8),Z1477,Z1477⟩,⟨Z2358,(R Z5998 u104 104),Z2358,Z2358⟩,⟨Z3205,(R Z7001 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7205,(R u65 Z33 65)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5184,Z1650,Z1650⟩,⟨Z2632,Z6362,Z2632,Z2632⟩⟩,⟨⟨Z193,Z3663,(R (R Z7409 u16 16) u80 80),Z193⟩,⟨(R u21 Z1164 21),Z4612,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),Z5410,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2863 56),Z6768,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z507,Z3886,(R Z7540 u104 104),Z507⟩,⟨(R u27 Z1362 27),(R Z4791 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2254 108),(R Z5712 u36 36),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3052,Z6906,Z3052,Z3052⟩⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨Z1509,(R Z5020 u36 36),Z1509,Z1509⟩,⟨Z2392,(R Z6140 u104 104),Z2392,Z2392⟩,⟨Z3252,Z7030,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R Z7257 u104 104),(R u65 Z65 65)⟩,⟨Z1016,Z4486,Z1016,Z1016⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5271 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u52 Z2662 52),(R Z6538 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3722,(R (R Z7441 u16 16) u80 80),(R (R Z322 u5 5) u8 8)⟩,⟨Z1202,Z4664,Z1202,Z1202⟩,⟨(R u121 Z2093 121),(R (R Z5464 u36 36) u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2917 57),Z6794,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4004 u8 8),(R Z7662 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),(R (R Z4811 u8 8) u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),(R Z5774 u36 36),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3143 121),(R (R Z6936 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,Z4264,Z742,Z742⟩,⟨Z1529,Z5085,Z1529,Z1529⟩,⟨Z2432,(R (R Z6233 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3274,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R (R Z7295 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u21 Z1051 21),Z4528,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1808,(R Z5326 u86 86),Z1808,Z1808⟩,⟨(R u56 Z2764 56),Z6688,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z391,Z3813,(R (R (R Z7462 u16 16) u80 80) u104 104),Z391⟩,⟨(R (R Z1250 u86 86) u120 120),Z4724,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u108 Z2145 108),(R Z5492 u86 86),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2944 121),Z6842,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4058,Z7740,Z621⟩,⟨(R u91 Z1421 91),(R Z4848 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z5844,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,Z6972,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),(R Z4318 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z5112,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),(R (R Z6302 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3300,(R Z7129 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R Z7188 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z929,Z4398,Z929,Z929⟩,⟨(R Z1627 u16 16),Z5159,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2585,(R (R Z6332 u16 16) u80 80),Z2585,Z2585⟩⟩,⟨⟨Z181,Z3620,(R Z7362 u104 104),Z181⟩,⟨Z1109,(R Z4580 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1896 101),Z5387,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2849,Z6747,Z2849,Z2849⟩⟩,⟨⟨Z478,Z3868,Z7512,Z478⟩,⟨Z1344,(R (R Z4769 u8 8) u86 86),Z1344,Z1344⟩,⟨(R u108 Z2198 108),(R Z5615 u36 36),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2979 121),(R (R Z6886 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z678,Z4138,Z7794,Z678⟩,⟨Z1496,(R Z4888 u8 8),Z1496,Z1496⟩,⟨Z2368,(R (R Z6042 u16 16) u80 80),Z2368,Z2368⟩,⟨Z3209,Z7007,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,Z7228,(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z4446,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1656 u80 80),Z5192,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2642 u116 116),(R Z6372 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z247,Z3670,(R (R Z7425 u16 16) u80 80),Z247⟩,⟨Z1182,Z4622,Z1182,Z1182⟩,⟨(R u37 Z1972 37),(R Z5432 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2867 56),Z6778,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z511,(R Z3982 u8 8),(R Z7545 u104 104),Z511⟩,⟨(R u27 Z1368 27),(R Z4797 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2258 108),Z5751,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3097 108),Z6912,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z715,Z4186,Z715,Z715⟩,⟨Z1513,Z5070,Z1513,Z1513⟩,⟨Z2406,(R (R Z6174 u16 16) u80 80),Z2406,Z2406⟩,⟨Z3260,(R (R Z7038 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z7266 u104 104),(R u65 Z69 65)⟩,⟨Z1027,Z4504,Z1027,Z1027⟩,⟨(R Z1760 u102 102),Z5305,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2703 37),Z6564,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z332,Z3745,(R (R (R Z7445 u16 16) u80 80) u104 104),Z332⟩,⟨(R u56 Z1208 56),Z4672,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2106 121),(R (R Z5470 u36 36) u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z6800,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4012 u8 8) u36 36),Z7675,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),(R Z4823 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),(R Z5780 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3155,(R (R Z6941 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z765,(R Z4276 u36 36),Z765,Z765⟩,⟨Z1536,(R Z5089 u86 86),Z1536,Z1536⟩,⟨Z2437,Z6237,Z2437,Z2437⟩,⟨(R u56 Z3278 56),(R (R Z7080 u16 16) u80 80),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z127 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4542,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1815,(R Z5353 u36 36),Z1815,Z1815⟩,⟨(R Z2778 u38 38),(R (R Z6716 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3823,(R (R (R Z7467 u16 16) u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u108 Z2154 108),(R Z5500 u86 86),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),Z6847,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4084 u36 36),(R Z7746 u104 104),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z5866,Z2325,Z2325⟩,⟨Z3193,Z6979,Z3193,Z3193⟩⟩,⟨⟨Z894,(R Z4328 u86 86),Z894,Z894⟩,⟨(R u27 Z1566 27),Z5116,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),(R (R Z6306 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3309,Z7136,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),(R Z7146 u104 104),(R u1 Z5 1)⟩,⟨Z905,(R Z4346 u86 86),Z905,Z905⟩,⟨(R u91 Z1585 91),(R Z5128 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2544 52),(R (R Z6314 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z149,Z3575,(R (R Z7306 u16 16) u80 80),Z149⟩,⟨(R u21 Z1098 21),Z4552,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1859 108),(R Z5363 u36 36),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6725,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R (R Z7480 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4754 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),Z5556,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2953 57),(R Z6857 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z656,Z4110,Z7758,Z656⟩,⟨(R u91 Z1430 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3198,Z6992,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R Z934 u86 86),Z4418,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1632 u16 16),Z5171,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2590 u116 116),(R (R Z6341 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z186,Z3639,(R (R Z7400 u16 16) u80 80),Z186⟩,⟨Z1115,(R Z4588 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5398,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2855 u120 120),Z6754,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z491,Z3878,(R Z7523 u104 104),Z491⟩,⟨Z1352,(R Z4783 u8 8),Z1352,Z1352⟩,⟨Z2211,Z5677,Z2211,Z2211⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6895,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z689,(R Z4150 u36 36),(R Z7810 u104 104),Z689⟩,⟨Z1502,(R Z4901 u8 8),Z1502,Z1502⟩,⟨(R Z2379 u102 102),Z6098,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3234,(R Z7015 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7242,(R u1 Z42 1)⟩,⟨(R u52 Z999 52),Z4464,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5214 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),Z6494,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3696,(R (R Z7432 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R Z1195 u85 85),Z4640,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),(R (R Z5444 u36 36) u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2873 56),(R (R Z6784 u16 16) u80 80),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3991 u8 8) u86 86),Z7565,(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R (R Z4802 u8 8) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),(R Z5759 u36 36),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3112 57),(R Z6924 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z720 u80 80),Z4242,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1518,Z5077,Z1518,Z1518⟩,⟨Z2420,(R Z6202 u104 104),Z2420,Z2420⟩,⟨Z3267,Z7054,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,Z7280,(R u1 Z90 1)⟩,⟨(R Z1038 u116 116),(R Z4514 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1786 u36 36),(R (R Z5317 u36 36) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2732 101),(R Z6620 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z348,Z3754,(R (R Z7452 u16 16) u80 80),Z348⟩,⟨(R u56 Z1219 56),Z4686,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2134,(R Z5475 u86 86),Z2134,Z2134⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4026 u8 8),Z7721,(R u108 Z600 108)⟩,⟨(R u27 Z1398 27),(R Z4836 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5805,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3174,Z6948,Z3174,Z3174⟩⟩,⟨⟨(R Z772 u80 80),Z4296,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1547 u86 86),(R Z5095 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6273,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3283,Z7090,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,Z7161,(R u1 Z11 1)⟩,⟨Z909,(R Z4360 u86 86),Z909,Z909⟩,⟨(R u91 Z1592 91),(R Z5148 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2557 52),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3596,Z7317,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R Z4560 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),(R Z5376 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2811 56),Z6730,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R (R Z7487 u16 16) u80 80),(R u65 Z450 65)⟩,⟨Z1307,(R (R Z4758 u8 8) u36 36),Z1307,Z1307⟩,⟨Z2163,Z5587,Z2163,Z2163⟩,⟨Z2972,Z6869,Z2972,Z2972⟩⟩,⟨⟨Z666,Z4118,(R Z7770 u104 104),Z666⟩,⟨(R u21 Z1461 21),(R Z4874 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2353 u38 38),Z5976,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3202,Z6998,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z5177,Z1643,Z1643⟩,⟨Z2594,(R (R Z6346 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨Z190,Z3645,(R (R Z7405 u16 16) u80 80),Z190⟩,⟨Z1158,Z4602,Z1158,Z1158⟩,⟨(R u37 Z1959 37),Z5403,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z6764 u16 16) u80 80),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z501,Z3882,(R Z7531 u104 104),Z501⟩,⟨Z1356,(R Z4788 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2251 108),Z5705,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6900,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z702,Z4162,Z7842,Z702⟩,⟨Z1506,(R Z4981 u36 36),Z1506,Z1506⟩,⟨Z2383,(R (R Z6112 u16 16) u80 80),Z2383,Z2383⟩,⟨Z3245,Z7026,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,Z7252,(R u65 Z62 65)⟩,⟨(R u52 Z1008 52),(R Z4476 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1712,(R Z5221 u86 86),Z1712,Z1712⟩,⟨(R u52 Z2656 52),Z6512,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z300,Z3716,(R (R (R Z7436 u16 16) u80 80) u104 104),Z300⟩,⟨Z1199,Z4652,Z1199,Z1199⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5453 u86 86),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2879 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3996 u8 8),Z7647,(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),(R (R Z4806 u8 8) u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),(R Z5769 u36 36),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3137 121),(R (R Z6932 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨Z1524,Z5081,Z1524,Z1524⟩,⟨Z2429,Z6212,Z2429,Z2429⟩,⟨Z3271,(R (R Z7071 u16 16) u80 80),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3522,Z7286,(R u1 Z103 1)⟩,⟨(R u21 Z1043 21),Z4522,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1797,(R Z5322 u86 86),Z1797,Z1797⟩,⟨Z2753,Z6664,Z2753,Z2753⟩⟩,⟨⟨Z380,Z3784,(R (R Z7458 u16 16) u80 80),Z380⟩,⟨Z1235,Z4704,Z1235,Z1235⟩,⟨(R Z2141 u44 44),(R Z5482 u86 86),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2941 121),Z6833,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4040 u8 8),Z7736,(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),(R Z4842 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z5816,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,Z6953,Z3182,Z3182⟩⟩,⟨⟨Z776,Z4308,Z776,Z776⟩,⟨(R Z1552 u86 86),(R Z5101 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u108 Z2473 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,Z7112,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,Z7177,(R (R u1 Z18 1) u5 5)⟩,⟨Z923,(R Z4368 u86 86),Z923,Z923⟩,⟨Z1603,(R Z5154 u36 36),Z1603,Z1603⟩,⟨Z2574,(R (R Z6328 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z175,Z3615,Z7350,Z175⟩,⟨Z1106,(R Z4568 u36 36),Z1106,Z1106⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5381 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2843,(R Z6740 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z471,Z3863,Z7506,Z471⟩,⟨Z1329,(R Z4765 u8 8),Z1329,Z1329⟩,⟨(R Z2193 u44 44),(R Z5610 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z6883,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,(R Z4132 u86 86),Z7782,Z671⟩,⟨Z1483,(R Z4882 u8 8),Z1483,Z1483⟩,⟨Z2361,(R Z6000 u104 104),Z2361,Z2361⟩,⟨Z3206,Z7003,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R Z7207 u104 104),(R u65 Z34 65)⟩,⟨(R u91 Z971 91),Z4438,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1653 u80 80),Z5185,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2636,Z6365,Z2636,Z2636⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3665,(R (R Z7410 u16 16) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1173,Z4614,Z1173,Z1173⟩,⟨(R u37 Z1969 37),Z5417,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z6769,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z508,(R Z3976 u8 8),(R Z7541 u104 104),Z508⟩,⟨(R u27 Z1363 27),(R Z4792 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),(R Z5716 u36 36),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3075 u44 44),Z6907,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z706,Z4178,Z706,Z706⟩,⟨Z1510,Z5057,Z1510,Z1510⟩,⟨Z2395,Z6145,Z2395,Z2395⟩,⟨Z3257,Z7034,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3447,Z7259,(R u65 Z66 65)⟩,⟨Z1018,Z4490,Z1018,Z1018⟩,⟨(R Z1737 u38 38),(R Z5276 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z6540 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3724,(R (R Z7442 u16 16) u80 80),(R (R Z323 u5 5) u8 8)⟩,⟨Z1203,Z4666,Z1203,Z1203⟩,⟨(R u121 Z2096 121),(R (R Z5466 u36 36) u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),Z6795,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4006 u8 8),(R Z7664 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),(R (R Z4812 u8 8) u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),(R Z5776 u36 36),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3144 121),(R (R Z6937 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z761,Z4270,Z761,Z761⟩,⟨Z1530,Z5086,Z1530,Z1530⟩,⟨Z2433,(R (R Z6234 u16 16) u80 80),Z2433,Z2433⟩,⟨(R u56 Z3275 56),(R (R Z7076 u16 16) u80 80),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R (R Z7296 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u21 Z1053 21),Z4530,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1812,Z5331,Z1812,Z1812⟩,⟨(R u56 Z2766 56),Z6709,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z400 u80 80),Z3816,(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z400 u80 80)⟩,⟨(R (R Z1251 u86 86) u120 120),Z4726,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u108 Z2147 108),(R Z5493 u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2945 121),Z6843,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4078,(R Z7742 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),(R Z4856 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z5845,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,(R Z6974 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z866 65),(R Z4320 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z5113,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R Z6303 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,Z7131,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R (R Z7190 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z930 u86 86),Z4404,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1628,Z5162,Z1628,Z1628⟩,⟨Z2586,(R (R Z6337 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨Z182,Z3632,(R Z7372 u104 104),Z182⟩,⟨Z1111,(R Z4582 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1897 101),Z5388,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2850,Z6748,Z2850,Z2850⟩⟩,⟨⟨Z480,Z3873,Z7513,Z480⟩,⟨Z1345,(R Z4776 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2201 108),(R Z5616 u36 36),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2980 121),Z6889,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,Z4142,(R Z7803 u104 104),Z679⟩,⟨(R Z1498 u85 85),(R Z4889 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2371,(R (R Z6044 u16 16) u80 80),Z2371,Z2371⟩,⟨Z3210,(R Z7010 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,Z7229,(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1657 u80 80),(R Z5193 u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2644 u116 116),Z6383,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3689,(R (R (R Z7426 u16 16) u80 80) u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1183,Z4624,Z1183,Z1183⟩,⟨(R u37 Z1973 37),(R (R Z5433 u36 36) u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z512,(R Z3984 u8 8),Z7554,Z512⟩,⟨(R u27 Z1377 27),(R Z4798 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),(R Z5754 u36 36),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3100 u116 116),Z6916,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z716,Z4188,Z716,Z716⟩,⟨Z1514,Z5072,Z1514,Z1514⟩,⟨Z2409,(R (R Z6176 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3263,(R Z7045 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7267 u104 104),(R u65 Z70 65)⟩,⟨Z1029,Z4506,Z1029,Z1029⟩,⟨(R Z1761 u102 102),Z5312,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6570 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z334,Z3746,(R (R Z7447 u16 16) u80 80),Z334⟩,⟨(R u56 Z1210 56),Z4674,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2109 121),(R (R Z5471 u36 36) u86 86),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z6801,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4016 u8 8),Z7676,(R Z589 u44 44)⟩,⟨Z1394,(R Z4825 u8 8),Z1394,Z1394⟩,⟨Z2276,(R Z5782 u36 36),Z2276,Z2276⟩,⟨Z3158,(R (R Z6943 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z766,Z4284,Z766,Z766⟩,⟨Z1538,(R Z5090 u86 86),Z1538,Z1538⟩,⟨Z2438,Z6249,Z2438,Z2438⟩,⟨(R u56 Z3279 56),(R (R Z7081 u16 16) u80 80),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7301 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4544,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1817,Z5354,Z1817,Z1817⟩,⟨Z2784,Z6719,Z2784,Z2784⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3830,(R (R Z7474 u16 16) u80 80),(R (R Z404 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4733 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),(R Z5506 u86 86),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),(R Z6848 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4094,(R Z7747 u104 104),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,Z5868,Z2329,Z2329⟩,⟨Z3194,Z6980,Z3194,Z3194⟩⟩,⟨⟨Z896,(R (R Z4332 u36 36) u86 86),Z896,Z896⟩,⟨(R u27 Z1570 27),(R Z5117 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R (R Z6308 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3311 u120 120),(R Z7137 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u120 120),(R Z7147 u104 104),(R u1 Z6 1)⟩,⟨Z906,(R Z4348 u86 86),Z906,Z906⟩,⟨(R u91 Z1586 91),Z5131,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,(R (R Z6316 u16 16) u80 80),Z2547,Z2547⟩⟩,⟨⟨(R Z162 u8 8),Z3579,Z7309,(R Z162 u8 8)⟩,⟨(R u21 Z1099 21),(R Z4554 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5366,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6726,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3843,(R (R Z7481 u16 16) u80 80),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4755 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2160,Z5579,Z2160,Z2160⟩,⟨(R u57 Z2954 57),(R Z6858 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,Z4112,Z7761,Z657⟩,⟨Z1446,(R (R Z4867 u8 8) u36 36),Z1446,Z1446⟩,⟨Z2348,(R (R Z5969 u16 16) u80 80),Z2348,Z2348⟩,⟨Z3199,(R Z6993 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,(R (R Z7196 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z935 u86 86),Z4420,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1634,Z5172,Z1634,Z1634⟩,⟨(R Z2591 u116 116),(R (R Z6342 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z187,Z3641,(R (R Z7401 u16 16) u80 80),Z187⟩,⟨Z1148,Z4594,Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5400,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2856 u120 120),(R Z6756 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z492,Z3879,Z7525,Z492⟩,⟨Z1353,(R (R Z4784 u8 8) u86 86),Z1353,Z1353⟩,⟨Z2214,Z5678,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6896,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z690,(R Z4152 u36 36),Z7836,Z690⟩,⟨Z1503,(R Z4902 u8 8),Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z6100,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3237,Z7022,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7248,(R u1 Z43 1)⟩,⟨Z1001,Z4466,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5215 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2651 52),Z6496,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3708,(R (R Z7433 u16 16) u80 80),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1196 u85 85),Z4642,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R Z5448 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3992 u8 8) u86 86),Z7566,(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),(R Z5760 u36 36),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3118 57),Z6926,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4250,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1519,(R Z5078 u36 36),Z1519,Z1519⟩,⟨Z2421,(R Z6203 u104 104),Z2421,Z2421⟩,⟨Z3268,(R Z7060 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z7281,(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),(R Z4516 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1787 u36 36),(R Z5318 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2734 101),(R Z6621 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z349,Z3756,(R (R (R Z7453 u16 16) u80 80) u104 104),Z349⟩,⟨(R Z1222 u8 8),Z4688,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2135,(R Z5478 u86 86),Z2135,Z2135⟩,⟨(R u121 Z2938 121),Z6824,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z605,(R Z4028 u8 8),Z7731,Z605⟩,⟨(R u27 Z1399 27),(R Z4838 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z5808,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z6949,Z3178,Z3178⟩⟩,⟨⟨(R Z773 u80 80),Z4302,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1548 u86 86),(R Z5097 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u108 Z2462 108),Z6276,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u56 Z3284 56),Z7094,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z7165,(R u1 Z15 1)⟩,⟨Z911,(R Z4362 u86 86),Z911,Z911⟩,⟨(R u91 Z1596 91),(R Z5150 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2558,Z2558⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3603,Z7333,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1103 21),(R Z4562 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1882 37),(R Z5377 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2813 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z455,Z3860,(R (R Z7488 u16 16) u80 80),Z455⟩,⟨Z1318,(R Z4759 u8 8),Z1318,Z1318⟩,⟨Z2168,Z5596,Z2168,Z2168⟩,⟨(R u121 Z2973 121),Z6873,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,Z4126,(R Z7771 u104 104),Z668⟩,⟨Z1470,(R Z4875 u8 8),Z1470,Z1470⟩,⟨(R Z2354 u38 38),Z5996,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3203,Z6999,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7201 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R Z4430 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1645,Z5180,Z1645,Z1645⟩,⟨(R u52 Z2600 52),(R (R Z6348 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z191,Z3651,(R (R Z7406 u16 16) u80 80),Z191⟩,⟨(R u21 Z1160 21),Z4604,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1960 37),Z5405,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2861 56),Z6765,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z504,Z3883,Z7533,Z504⟩,⟨Z1357,(R (R Z4789 u8 8) u36 36),Z1357,Z1357⟩,⟨(R u108 Z2252 108),(R Z5708 u36 36),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6901,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z703,Z4164,Z7852,Z703⟩,⟨Z1507,Z4988,Z1507,Z1507⟩,⟨Z2388,Z6125,Z2388,Z2388⟩,⟨Z3246,Z7028,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,Z7255,(R u65 Z63 65)⟩,⟨(R u52 Z1009 52),Z4478,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5233,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6525,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z317,Z3718,(R (R Z7438 u16 16) u80 80),Z317⟩,⟨(R Z1200 u85 85),Z4656,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),(R Z5462 u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R (R Z6791 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4000 u8 8),(R Z7652 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z4807 u8 8) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),(R Z5771 u36 36),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3138 121),(R (R Z6934 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,Z4260,Z739,Z739⟩,⟨Z1525,Z5082,Z1525,Z1525⟩,⟨Z2430,Z6216,Z2430,Z2430⟩,⟨(R u56 Z3272 56),(R (R Z7072 u16 16) u80 80),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7291,(R u65 Z115 65)⟩,⟨(R u21 Z1044 21),Z4524,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1799,(R Z5324 u86 86),Z1799,Z1799⟩,⟨Z2760,Z6665,Z2760,Z2760⟩⟩,⟨⟨Z382,Z3799,(R (R Z7459 u16 16) u80 80),Z382⟩,⟨Z1244,Z4708,Z1244,Z1244⟩,⟨(R Z2143 u44 44),(R Z5487 u86 86),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2942 121),Z6839,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4044 u8 8),Z7738,(R Z612 u80 80)⟩,⟨(R u27 Z1403 27),(R Z4846 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z5829,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3183,Z6956,Z3183,Z3183⟩⟩,⟨⟨Z830,Z4310,Z830,Z830⟩,⟨Z1553,(R Z5105 u36 36),Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6296 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3296,Z7118,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z7182,(R u65 Z19 65)⟩,⟨Z924,(R Z4384 u36 36),Z924,Z924⟩,⟨Z1606,(R Z5155 u36 36),Z1606,Z1606⟩,⟨Z2577,(R (R Z6329 u16 16) u80 80),Z2577,Z2577⟩⟩,⟨⟨Z176,Z3616,(R Z7354 u104 104),Z176⟩,⟨Z1107,(R Z4572 u36 36),Z1107,Z1107⟩,⟨(R u101 Z1894 101),Z5383,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2845,Z6742,Z2845,Z2845⟩⟩,⟨⟨Z472,Z3864,Z7507,Z472⟩,⟨Z1330,(R Z4766 u8 8),Z1330,Z1330⟩,⟨(R Z2194 u44 44),(R Z5611 u36 36),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),Z6884,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,Z4134,Z7784,Z676⟩,⟨(R Z1494 u85 85),(R Z4886 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2365,Z6029,Z2365,Z2365⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7209,Z35⟩,⟨(R u91 Z973 91),Z4442,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5190,Z1654,Z1654⟩,⟨Z2639,(R Z6369 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3666,(R (R Z7423 u16 16) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1180,Z4616,Z1180,Z1180⟩,⟨(R u37 Z1970 37),(R Z5428 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6770,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z509,(R Z3978 u8 8),(R Z7543 u104 104),Z509⟩,⟨(R u27 Z1365 27),(R Z4794 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),Z5735,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3090 108),(R Z6909 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z707,Z4180,Z707,Z707⟩,⟨Z1511,Z5065,Z1511,Z1511⟩,⟨Z2401,Z6169,Z2401,Z2401⟩,⟨Z3258,Z7035,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,Z7260,(R u65 Z67 65)⟩,⟨Z1021,Z4492,Z1021,Z1021⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6552,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3742,(R (R Z7443 u16 16) u80 80),(R (R Z324 u5 5) u8 8)⟩,⟨(R u56 Z1205 56),Z4668,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2100 121),(R (R Z5467 u36 36) u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),Z6796,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,(R Z4008 u8 8),(R Z7665 u104 104),Z560⟩,⟨(R u91 Z1391 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),(R Z5777 u36 36),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z763,Z4272,Z763,Z763⟩,⟨Z1532,Z5087,Z1532,Z1532⟩,⟨Z2434,(R (R Z6235 u16 16) u80 80),Z2434,Z2434⟩,⟨Z3276,(R (R Z7077 u16 16) u80 80),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R (R Z7297 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4532,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1813,Z5338,Z1813,Z1813⟩,⟨(R u56 Z2768 56),Z6712,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3817,(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1252 u120 120),Z4728,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2148,(R Z5496 u86 86),Z2148,Z2148⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩,⟨⟨(R Z640 u5 5),Z4080,(R Z7743 u104 104),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),(R Z4858 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z5851,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,Z6976,Z3188,Z3188⟩⟩,⟨⟨(R Z878 u85 85),(R Z4322 u86 86),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5114,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R (R Z6304 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3303,Z7132,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R (R Z7191 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z931 u86 86),Z4410,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1629 u16 16),Z5163,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2587,(R (R Z6338 u16 16) u80 80),Z2587,Z2587⟩⟩,⟨⟨Z183,Z3633,(R Z7374 u104 104),Z183⟩,⟨Z1112,(R Z4584 u36 36),Z1112,Z1112⟩,⟨(R u101 Z1898 101),Z5389,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2852,(R (R Z6749 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z484,Z3874,Z7516,Z484⟩,⟨Z1347,(R Z4777 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2203 108),Z5661,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2981 121),Z6890,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,Z4144,(R Z7806 u104 104),Z680⟩,⟨(R Z1499 u85 85),(R Z4891 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,(R Z6070 u104 104),Z2374,Z2374⟩,⟨Z3211,(R Z7011 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R Z7230 u104 104),(R u1 Z39 1)⟩,⟨(R u91 Z982 91),Z4458,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1658 u80 80),(R Z5198 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2645 u116 116),Z6393,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3690,(R (R Z7428 u16 16) u80 80),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1184,Z4626,Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R Z5441 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z6781 u16 16) u80 80),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3986 u8 8),Z7555,(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R (R Z4799 u8 8) u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),(R Z5755 u36 36),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,(R (R Z6917 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z717,Z4210,Z717,Z717⟩,⟨Z1515,(R Z5073 u86 86),Z1515,Z1515⟩,⟨Z2412,Z6192,Z2412,Z2412⟩,⟨Z3264,Z7047,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7269 u104 104),(R u65 Z71 65)⟩,⟨Z1032,Z4508,Z1032,Z1032⟩,⟨Z1762,(R Z5314 u86 86),Z1762,Z1762⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6572 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z335,Z3749,(R (R Z7448 u16 16) u80 80),Z335⟩,⟨Z1212,Z4676,Z1212,Z1212⟩,⟨Z2112,(R (R Z5472 u36 36) u86 86),Z2112,Z2112⟩,⟨(R u121 Z2933 121),Z6803,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4020 u8 8),Z7688,(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1395 27),(R Z4826 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),(R Z5786 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3161,(R (R Z6944 u16 16) u80 80),Z3161,Z3161⟩⟩,⟨⟨Z768,Z4286,Z768,Z768⟩,⟨Z1539,(R Z5091 u86 86),Z1539,Z1539⟩,⟨Z2443,Z6257,Z2443,Z2443⟩,⟨Z3280,Z7084,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R (R Z7302 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4546,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z5358,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6721,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3833,(R (R Z7476 u16 16) u80 80),(R (R Z405 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4751 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2156 108),(R Z5507 u86 86),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2950 57),Z6850,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,Z4096,Z7754,Z645⟩,⟨(R u91 Z1427 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,Z5872,Z2330,Z2330⟩,⟨Z3195,Z6982,Z3195,Z3195⟩⟩,⟨⟨Z898,(R Z4336 u86 86),Z898,Z898⟩,⟨(R u27 Z1571 27),Z5120,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),(R (R Z6310 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3312 u120 120),Z7139,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z7151 u104 104),(R u1 Z9 1)⟩,⟨Z907,(R Z4352 u86 86),Z907,Z907⟩,⟨(R u91 Z1590 91),Z5135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2553 52),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3589,Z7310,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1100 21),(R Z4556 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1878 37),(R Z5373 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2806,Z6728,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R Z7482 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4756 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2161,Z5584,Z2161,Z2161⟩,⟨(R u57 Z2955 57),(R Z6860 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4114,Z7762,Z660⟩,⟨Z1447,(R Z4869 u8 8),Z1447,Z1447⟩,⟨(R Z2350 u38 38),(R (R Z5970 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3200,Z6995,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R (R Z7197 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z936,Z4424,Z936,Z936⟩,⟨Z1636,Z5175,Z1636,Z1636⟩,⟨Z2592,(R (R Z6344 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨Z188,Z3642,(R (R Z7402 u16 16) u80 80),Z188⟩,⟨(R u21 Z1151 21),Z4596,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5401,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2857 u120 120),Z6759,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z497,Z3880,Z7526,Z497⟩,⟨Z1354,(R Z4785 u8 8),Z1354,Z1354⟩,⟨Z2222,Z5688,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6898,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z691,Z4156,Z7840,Z691⟩,⟨Z1504,(R Z4911 u36 36),Z1504,Z1504⟩,⟨(R Z2381 u102 102),(R (R Z6109 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3239,Z7024,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R Z7249 u104 104),(R u1 Z44 1)⟩,⟨(R u52 Z1002 52),Z4470,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5216 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6497,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3710,(R (R Z7434 u16 16) u80 80),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1197 u85 85),Z4644,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R Z5451 u86 86),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z6787 u16 16) u80 80),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3994 u8 8),(R Z7644 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),(R (R Z4804 u8 8) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),(R Z5767 u36 36),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3132 121),Z6929,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z722,(R Z4254 u86 86),Z722,Z722⟩,⟨Z1520,Z5079,Z1520,Z1520⟩,⟨Z2424,(R Z6204 u104 104),Z2424,Z2424⟩,⟨(R u56 Z3269 56),(R (R Z7068 u16 16) u80 80),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,Z7282,(R u1 Z92 1)⟩,⟨(R Z1040 u116 116),Z4518,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1788 u36 36),(R Z5319 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),(R Z6624 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z350,Z3762,(R (R Z7455 u16 16) u80 80),Z350⟩,⟨Z1232,Z4690,Z1232,Z1232⟩,⟨(R Z2138 u44 44),(R Z5479 u86 86),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),Z6829,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4032 u8 8),(R Z7733 u104 104),(R u108 Z606 108)⟩,⟨(R u27 Z1400 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z5814,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,Z6950,Z3180,Z3180⟩⟩,⟨⟨(R Z774 u80 80),Z4304,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1550 u86 86),(R Z5099 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2464,Z6285,Z2464,Z2464⟩,⟨Z3291,Z7108,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,Z7170,(R u1 Z16 1)⟩,⟨Z913,(R Z4364 u86 86),Z913,Z913⟩,⟨(R u91 Z1597 91),(R Z5151 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R (R Z6325 u16 16) u80 80),Z2560,Z2560⟩⟩,⟨⟨Z172,Z3613,(R Z7335 u104 104),Z172⟩,⟨(R u21 Z1104 21),(R Z4564 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),(R Z5379 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2815 56),Z6734,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z459,Z3861,Z7502,Z459⟩,⟨Z1319,(R Z4760 u8 8),Z1319,Z1319⟩,⟨Z2170,Z5606,Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z6877,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4128,(R Z7773 u104 104),Z669⟩,⟨Z1476,(R Z4876 u8 8),Z1476,Z1476⟩,⟨(R Z2355 u38 38),(R Z5997 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3204,Z7000,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7203,(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R Z4432 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,Z5181,Z1647,Z1647⟩,⟨Z2620,Z6356,Z2620,Z2620⟩⟩,⟨⟨Z192,Z3661,(R (R Z7408 u16 16) u80 80),Z192⟩,⟨(R u21 Z1162 21),Z4610,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1961 37),Z5409,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2862 56),Z6767,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z506,Z3885,Z7537,Z506⟩,⟨Z1358,(R Z4790 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2253 108),(R Z5710 u36 36),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6902 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,⟨Z1508,(R Z5014 u36 36),Z1508,Z1508⟩,⟨Z2389,(R Z6137 u104 104),Z2389,Z2389⟩,⟨Z3251,Z7029,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,Z7256,(R u65 Z64 65)⟩,⟨Z1010,Z4480,Z1010,Z1010⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5248 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z6536,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3719,(R (R Z7439 u16 16) u80 80),(R (R Z321 u5 5) u8 8)⟩,⟨Z1201,Z4662,Z1201,Z1201⟩,⟨(R u57 Z2076 57),(R Z5463 u86 86),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2916 57),(R (R Z6792 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4002 u8 8),(R Z7661 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R (R Z4810 u8 8) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),(R Z5773 u36 36),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3142 121),(R (R Z6935 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z740,Z4262,Z740,Z740⟩,⟨Z1527,Z5083,Z1527,Z1527⟩,⟨Z2431,Z6225,Z2431,Z2431⟩,⟨(R u56 Z3273 56),(R (R Z7073 u16 16) u80 80),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R (R Z7293 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u21 Z1046 21),Z4526,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1801,(R Z5325 u86 86),Z1801,Z1801⟩,⟨Z2762,Z6684,Z2762,Z2762⟩⟩,⟨⟨Z385,Z3810,(R (R Z7460 u16 16) u80 80),Z385⟩,⟨(R (R Z1249 u86 86) u120 120),Z4722,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2144 108),(R Z5488 u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),(R Z6840 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4048 u8 8),Z7739,Z618⟩,⟨(R u27 Z1404 27),(R Z4847 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z5841,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3184,Z6958,Z3184,Z3184⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4314 u86 86),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1554 27),Z5110,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2488,(R (R Z6301 u16 16) u80 80),Z2488,Z2488⟩,⟨Z3297,Z7122,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7187,(R u65 Z20 65)⟩,⟨Z925,Z4386,Z925,Z925⟩,⟨Z1621,(R Z5156 u36 36),Z1621,Z1621⟩,⟨Z2584,(R (R Z6330 u16 16) u80 80),Z2584,Z2584⟩⟩,⟨⟨Z178,Z3619,Z7361,Z178⟩,⟨Z1108,(R Z4578 u36 36),Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z5385,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2847,Z6746,Z2847,Z2847⟩⟩,⟨⟨Z475,Z3866,Z7509,Z475⟩,⟨Z1331,(R Z4768 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2197 108),(R Z5612 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2978 121),Z6885,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z677,Z4136,Z7785,Z677⟩,⟨(R Z1495 u85 85),(R Z4887 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,Z6031,Z2367,Z2367⟩,⟨Z3208,Z7006,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,Z7212,(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u80 80),Z5191,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2641 u116 116),(R Z6370 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3668,(R (R Z7424 u16 16) u80 80),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1181,Z4618,Z1181,Z1181⟩,⟨(R u37 Z1971 37),(R Z5431 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z6771 u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z510,(R Z3980 u8 8),(R Z7544 u104 104),Z510⟩,⟨(R u27 Z1367 27),(R Z4796 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2257 108),Z5737,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3094 108),Z6911,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z714,Z4184,Z714,Z714⟩,⟨Z1512,Z5066,Z1512,Z1512⟩,⟨Z2404,(R (R Z6173 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3259,Z7036,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7263,(R u65 Z68 65)⟩,⟨Z1026,Z4502,Z1026,Z1026⟩,⟨(R Z1759 u102 102),Z5304,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,Z6558,Z2700,Z2700⟩⟩,⟨⟨(R Z326 u5 5),Z3743,(R (R Z7444 u16 16) u80 80),(R Z326 u5 5)⟩,⟨Z1206,Z4670,Z1206,Z1206⟩,⟨(R u121 Z2102 121),(R (R Z5468 u36 36) u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R Z6798 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,(R (R Z4010 u8 8) u36 36),Z7673,Z565⟩,⟨(R u91 Z1392 91),(R Z4819 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2274 108),(R Z5778 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3150 121),(R (R Z6940 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z764,(R Z4274 u36 36),Z764,Z764⟩,⟨Z1533,(R Z5088 u86 86),Z1533,Z1533⟩,⟨Z2435,(R (R Z6236 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3277,(R (R Z7079 u16 16) u80 80),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R (R Z7298 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4536,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1814,(R Z5342 u36 36),Z1814,Z1814⟩,⟨Z2771,Z6714,Z2771,Z2771⟩⟩,⟨⟨(R Z402 u104 104),Z3820,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1253 u86 86) u120 120),Z4730,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2152,(R Z5497 u86 86),Z2152,Z2152⟩,⟨(R u57 Z2947 57),Z6846,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4082 u36 36),(R Z7745 u104 104),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z5854,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,Z6977,Z3192,Z3192⟩⟩,⟨⟨Z883,(R Z4324 u86 86),Z883,Z883⟩,⟨(R u27 Z1565 27),Z5115,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),(R (R Z6305 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3306,Z7135,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R Z7192 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z932 u86 86),Z4412,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1630 u16 16),Z5165,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2588 u116 116),(R (R Z6339 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z184,Z3635,Z7396,Z184⟩,⟨Z1113,(R Z4586 u36 36),Z1113,Z1113⟩,⟨(R u101 Z1899 101),Z5392,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2853 u120 120),Z6752,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z485,Z3875,Z7519,Z485⟩,⟨Z1350,(R Z4781 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2205 108),(R Z5665 u36 36),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2982 121),Z6891,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z681,Z4146,(R Z7807 u104 104),Z681⟩,⟨Z1500,(R Z4895 u8 8),Z1500,Z1500⟩,⟨(R Z2376 u102 102),Z6080,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3219,(R Z7013 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7236,(R u1 Z40 1)⟩,⟨Z985,Z4460,Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5203,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,Z6449,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3691,(R (R Z7429 u16 16) u80 80),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1193,Z4632,Z1193,Z1193⟩,⟨(R u101 Z1995 101),(R Z5442 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z6782 u16 16) u80 80),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3988 u8 8),Z7556,(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R (R Z4800 u8 8) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),(R Z5756 u36 36),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3106 57),Z6921,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4230,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1516,Z5074,Z1516,Z1516⟩,⟨Z2417,Z6197,Z2417,Z2417⟩,⟨Z3265,Z7048,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7270 u104 104),Z88⟩,⟨Z1036,Z4510,Z1036,Z1036⟩,⟨(R Z1763 u102 102),(R Z5315 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6580,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z346,Z3750,(R (R Z7450 u16 16) u80 80),Z346⟩,⟨(R u56 Z1214 56),Z4682,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2117,(R Z5473 u86 86),Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z6819,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z593,(R Z4022 u8 8),Z7691,Z593⟩,⟨(R u27 Z1396 27),(R (R Z4828 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),(R Z5788 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3172,(R (R Z6945 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z770,Z4290,Z770,Z770⟩,⟨Z1542,(R (R Z5092 u36 36) u86 86),Z1542,Z1542⟩,⟨Z2449,(R Z6261 u104 104),Z2449,Z2449⟩,⟨(R u56 Z3281 56),Z7085,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z139,Z3570,(R (R Z7304 u16 16) u80 80),Z139⟩,⟨(R u21 Z1096 21),Z4548,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1848,Z5360,Z1848,Z1848⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6722,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3835,(R (R Z7477 u16 16) u80 80),Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4752 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),(R Z5508 u86 86),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),Z6851,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4098,Z7756,Z647⟩,⟨(R u91 Z1428 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z5946,Z2341,Z2341⟩,⟨Z3196,Z6983,Z3196,Z3196⟩⟩,⟨⟨Z901,(R Z4342 u86 86),Z901,Z901⟩,⟨(R u91 Z1580 91),Z5125,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,(R (R Z6312 u16 16) u80 80),Z2537,Z2537⟩,⟨Z3313,Z7140,Z3313,Z3313⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39381 ok39381)
