import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s31555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440961) (lf 122057602613296) (lf 155653)) (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 135804584968204) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 15570108428) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 122060555403356) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 9372062967922403770396) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 1071955127940530202) (lf 7449731087) (lf 7449731087)) (node (lf 2023651) (lf 1152999578522910734) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319140) (lf 126455380754476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605853) (lf 122052099571763) (lf 68725718605853) (lf 68725718605853)) (node (lf 9372081034554964132026) (lf 8191345242015231868948) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140077751713934) (lf 1008922874092453972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389091373) (lf 138551887888456) (lf 8389091373) (lf 8389091373)) (node (lf 123709958095008) (lf 990876586591076364) (lf 123709958095008) (lf 123709958095008)) (node (lf 1157563659344150720) (lf 891800692518862880) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 122052099571780) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 8412499009715336232988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15570903238) (lf 738668407637180430) (lf 15570903238) (lf 15570903238)) (node (lf 1007723) (lf 1153052355081388044) (lf 1007723) (lf 1007723))) (node (node (lf 117110136348821) (lf 756690508633669660) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524477583) (lf 9298167906335885885470) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1112511164489383968) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 140747018862606) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214830101) (lf 1116999921515298860) (lf 2214830101) (lf 2214830101)) (node (lf 2023609) (lf 138550143057966) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 16577822828) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606910172) (lf 738675006653104154) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521357631641) (lf 1135030264486920288) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 1071944679626637324) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 140748226822176) (lf 3326221) (lf 3326221)))) (node (node (node (lf 3020136461) (lf 3375461) (lf 1153051255569743940) (lf 3020136461)) (node (lf 12416589993) (lf 9150422815860589019164) (lf 12416589993) (lf 12416589993)) (node (lf 1695939) (lf 693635709898276884) (lf 1695939) (lf 1695939)) (node (lf 139104127590605) (lf 6051252710184853962766) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 3288719401) (lf 126455112319016) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 891809487940640816) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 6051252713483388846100) (lf 991351) (lf 991351))) (node (node (lf 120957017759892) (lf 13087703092) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362543145) (lf 8265006138411358617658) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 792711602964119564) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 10335420442) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 303139) (lf 1135043454868357240) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 135800423866400) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 11811553292) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 8560181053094384680996) (lf 3277083) (lf 3277083)))) (node (node (node (lf 3288604687) (lf 3359091) (lf 14898937936) (lf 3288604687)) (node (lf 3288702989) (lf 8412724189696705167388) (lf 3288702989) (lf 3288702989)) (node (lf 7315497029) (lf 1071938082557026324) (lf 7315497029) (lf 7315497029)) (node (lf 13503584176538181550126) (lf 9445471634152094990350) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 828750302635278484) (lf 837756401438113822) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 135804584968260) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8560081965106489327636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 891794094777597964) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 738678305187987488) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552483) (lf 8412426952121298173980) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119024) (lf 135800692178956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 13288128524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309867) (lf 11811717168) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 140749300564016) (lf 286739)) (node (lf 11745435815) (lf 7822194192156302082076) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 135805658841100) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 999920069864292364) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83417800140907063963435012) (lf 702645114081869848) (lf 140752387571806) (lf 83417800140907063963435012)) (node (lf 129754184655012) (lf 7379472335485979164702) (lf 129754184655012) (lf 129754184655012)) (node (lf 16040845519) (lf 1112479278651703328) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 9530114062) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 837764098019508268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466995) (lf 139649520484396) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 135805256138832) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067549) (lf 9445804903823055896596) (lf 8658067549) (lf 8658067549))) (node (node (lf 53328528793625) (lf 1135023663659057236) (lf 53328528793625) (lf 53328528793625)) (node (lf 8389140533) (lf 138552693194836) (lf 8389140533) (lf 8389140533)) (node (lf 6913040483) (lf 1071941381091704844) (lf 6913040483) (lf 6913040483)) (node (lf 3293443) (lf 10738073632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 140746078945348) (lf 4630814725)) (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 98415820701710) (lf 876621) (lf 876621)) (node (lf 16040943843) (lf 666610814739972110) (lf 16040943843) (lf 16040943843))) (node (node (lf 954862087519248530) (lf 783712106397941788) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 131403519221903) (lf 139648580960286) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 1153009474127421472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 8560289127390813863950) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241394717) (lf 1008901983371526190) (lf 6241394717) (lf 6241394717)) (node (lf 1564839) (lf 102266661453876) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 1112516666208354398) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 792718202181648410) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 15302418532) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 126459138850916) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 891802890870751244) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178773) (lf 9445723845626832846880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 3154370575) (lf 3309929) (lf 1044943972181082182) (lf 3154370575)) (node (lf 8560118009301034123428) (lf 105563585773596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794243) (lf 792714901700608020) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598604) (lf 87970459942926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619768341) (lf 1035935127148740636) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362477613) (lf 9371729710346070769708) (lf 4362477613) (lf 4362477613)) (node (lf 118211661586583) (lf 135801497845808) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 8117288049742616723476) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165847) (lf 864793392365174842) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639529) (lf 117660227125306) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 9529573388) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881518900173848766) (lf 1153006175592775706) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235080355) (lf 1144052853146370172) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 135805658841139) (lf 4362477601) (lf 4362477601)) (node (lf 108203214782563847118798886) (lf 1062946276330831884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 1044925280483409956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 5436088333) (lf 3375481) (lf 17180917840) (lf 5436088333)) (node (lf 7315234853) (lf 9371954881531346681884) (lf 7315234853) (lf 7315234853)) (node (lf 7315496973) (lf 1112479278249050138) (lf 7315496973) (lf 7315496973)) (node (lf 1076488969238724782) (lf 96766553096206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50029859659795) (lf 1008893187278503966) (lf 50029859659795) (lf 50029859659795)) (node (lf 417811) (lf 109962706092076) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 130849266237491) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 999880487445495828) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 13087801408) (lf 87421577519247) (lf 87421577519247)) (node (lf 104466155454618) (lf 123158187999296) (lf 104466155454618) (lf 104466155454618)) (node (lf 70925010329633) (lf 999880487445102604) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002305) (lf 8781388857392947822624) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125905692565667) (lf 9371657643955939688476) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027619828400288) (lf 12013043724) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273498665) (lf 1062958370958917644) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473717) (lf 1062946276330995760) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 8560289146082511536176) (lf 1204363)) (node (lf 15503581351) (lf 94568469331996) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 140754065293324) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129196200) (lf 1153042459476590604) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83418980840616371656237060) (lf 864774700667502616) (lf 9445795937305731367006) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 87966299349024) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 1062927584633421838) (lf 1728691) (lf 1728691))) (node (node (lf 2214830107) (lf 900827139401121836) (lf 2214830107) (lf 2214830107)) (node (lf 417831) (lf 102266258800686) (lf 417831) (lf 417831)) (node (lf 105181121517887267174711324) (lf 140746078945331) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067180253) (lf 720660608143589402) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830105) (lf 14362894422) (lf 2214830105) (lf 2214830105)) (node (lf 3557138461) (lf 9298167937122211463254) (lf 3557138461) (lf 3557138461)) (node (lf 15504007331) (lf 87965493886988) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 1062937480238071840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490266265) (lf 3359063) (lf 17180917828) (lf 13490266265)) (node (lf 128104984289447) (lf 98966515908636) (lf 128104984289447) (lf 128104984289447)) (node (lf 876611) (lf 9529876494) (lf 876611) (lf 876611)) (node (lf 68726792429613) (lf 8559955861018387841038) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838675991) (lf 837755301926486044) (lf 5838675991) (lf 5838675991)) (node (lf 1071961176731410598) (lf 8412553059507934543912) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879316) (lf 999897534573559844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 9445777878926756741134) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361933) (lf 878304193998700596) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 9298023803242437673012) (lf 2023591) (lf 2023591)) (node (lf 53332690034775) (lf 1112519965414375528) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 8560081968405024210970) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454621) (lf 1135033563021803622) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 9298276031209849946212) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 999889283538255884) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326231) (lf 792723698934480932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95668115988618) (lf 3309933) (lf 122059079008326) (lf 95668115988618)) (node (lf 1342104577880981538) (lf 8265096193911231774748) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925259) (lf 98416223453204) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 9445453619753585475598) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038684137005078) (lf 1116999920441557020) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751783081) (lf 98967589650476) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 999895880608145456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 738671707312914452) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 1008913531397734458) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622745) (lf 125356808634426) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 1062927584632881164) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 140747824168986) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528357437477) (lf 94568200896536) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 98416222961676) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 557068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375401) (lf 122056797306916) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543675923) (lf 3473785) (lf 1153042459476590672) (lf 1543675923)) (node (lf 3288703013) (lf 9298185919634883772444) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 84667764465690) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8707655914397899292686) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501156891) (lf 878296496611885096) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 135802974240838) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 990873288056635412) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 1135014321366990912) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362559541) (lf 136352327729216) (lf 4362559541) (lf 4362559541)) (node (lf 70925010214945) (lf 1153002877057400844) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751841) (lf 8191147090228696973344) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 16576544780) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 120952453726220) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522871) (lf 8191246178216592326704) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 13288128580) (lf 1597587)) (node (lf 57727649128485) (lf 6862972507520915324956) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 1112470481350590478) (lf 57729259987013) (lf 57729259987013)) (node (lf 893035) (lf 1062977062656868364) (lf 893035) (lf 893035))) (node (node (lf 99516339626131) (lf 13087473688) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154436111) (lf 8486403080700132130846) (lf 3154436111) (lf 3154436111)) (node (lf 6107603027) (lf 16577200160) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 122055320911886) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378253) (lf 1026927928967725100) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 123156980039726) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 14765416540) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 8560009910810986151962) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830169) (lf 15033983072) (lf 6509830169) (lf 6509830169)) (node (lf 11658630516849915559964) (lf 9150612004428334268512) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 59930430971973) (lf 990879885126008844) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195149) (lf 122056528871456) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13423149208) (lf 3318163) (lf 1153043558988234820) (lf 13423149208)) (node (lf 128104984289445) (lf 7822257242551085383708) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679555) (lf 1044933529370951694) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845393964) (lf 693632413309550606) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10268893331) (lf 900805696709787676) (lf 10268893331) (lf 10268893331)) (node (lf 1071961176664227982) (lf 109962437656616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120960574963860) (lf 1112519960850972708) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443547861) (lf 693635711844433940) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682645) (lf 963877534721294388) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 666610811518697484) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 990876586591420442) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079196) (lf 16913031292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 139654620758136) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 1153011673150554124) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490073) (lf 8707655926492527198244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 927837191354310794) (lf 3285391) (lf 8781650087062056714310) (lf 927837191354310794)) (node (lf 1342130966965370914) (lf 9298113862040845713436) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241787981) (lf 990890334245060628) (lf 6241787981) (lf 6241787981)) (node (lf 69826438291503) (lf 90169483231246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 1144021518205829148) (lf 10805780631) (lf 10805780631)) (node (lf 97318457409704) (lf 9297996777246626889772) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376104027) (lf 16576544836) (lf 6376104027) (lf 6376104027)) (node (lf 13872496543863466164280) (lf 792714903646765076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357615247) (lf 1116999922454822970) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 720657306387382284) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 8781650062872800903194) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274414894044227608610) (lf 6862900449926877265948) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695665) (lf 135800021008396) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 129749620391948) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162411) (lf 8781695104366632828964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10403094675) (lf 3219847) (lf 1062977062656868432) (lf 10403094675)) (node (lf 7315267629) (lf 136349911810076) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 990876586591281178) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 9530015758) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 954870334661230632) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568007182266614972436) (lf 8486529189186280128556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 1466448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 1153002877057892372) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191075032088930599054) (lf 13422911560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3959857197) (lf 117661166649416) (lf 3959857197) (lf 3959857197)) (node (lf 123710025212065) (lf 84666958954508) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564759124410592) (lf 10737975328) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1026919682362613922) (lf 92369446043676) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 97926090784102505085681668) (lf 2023436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 130849266335756) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309885) (lf 1044931877553176624) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 127555160834096) (lf 286725)) (node (lf 6912548903) (lf 6862963500321660567580) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768226848834) (lf 127555362160652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 15838576652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3506559) (lf 129757136912476) (lf 1220629)) (node (lf 7315234829) (lf 9372080982320913285148) (lf 7315234829) (lf 7315234829)) (node (lf 14966972615) (lf 1112519960179884058) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 891790796914212878) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1144021519011135528) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1098979476296319124) (lf 9150620983040286703660) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057749) (lf 135804584968272) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 8560280123490093989908) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 8389091357) (lf 139651399532616) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214564941984) (lf 999883785980035084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 127550328799300) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 95667980976156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 647245) (lf 792711603165724686) (lf 647245) (lf 647245)) (node (lf 16040960235) (lf 5682263785514463297550) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733705035423890) (lf 878294296783290396) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131403519221927) (lf 125354929586206) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1044923081459916832) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 8191345238716696985614) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521685) (lf 1135001673426501676) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 15972810803) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1139548161054703836) (lf 8117306067439661121562) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 106113677910173) (lf 1144037459983581280) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 138553498501216) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 1153009474127265804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 8191345248612301635616) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9887797121271134789636) (lf 3391845) (lf 13288210502) (lf 9887797121271134789636)) (node (lf 128105521225897) (lf 9297996768450533867548) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 720657307662549012) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 6493974567954688507918) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 1008892087766876188) (lf 14429708439) (lf 14429708439)) (node (lf 4362477615) (lf 136350717116456) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 1112497971423395888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040503) (lf 720657308803399700) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 1116999922052169780) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 105565599039546) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 78069889089548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 990876586591518746) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 16576544819) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 990888681219162124) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293467) (lf 11006509092) (lf 3293467) (lf 3293467)))) (node (node (node (lf 5436088335) (lf 3391859) (lf 15570108496) (lf 5436088335)) (node (lf 7315267629) (lf 123155772080156) (lf 7315267629) (lf 7315267629)) (node (lf 5167947789) (lf 720660606197432346) (lf 5167947789) (lf 5167947789)) (node (lf 140203773452463) (lf 792711604306575374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 878304192522305566) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 9371810775139363586092) (lf 434227) (lf 434227)) (node (lf 6107586587) (lf 127555362160708) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315284664) (lf 81369229721620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 1008911878976176192) (lf 105014166282383) (lf 105014166282383)) (node (lf 516155) (lf 116561118134336) (lf 516155) (lf 516155)) (node (lf 53332690051105) (lf 81369229328396) (lf 53332690051105) (lf 53332690051105)) (node (lf 14167680481138641207360) (lf 90170691190816) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 99517145063587) (lf 86871887822876) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119008) (lf 98418102239244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 990900775847247884) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 990888681219326000) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 8191345257408394657840) (lf 548883)) (node (lf 15503532199) (lf 7895981168451274506268) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 140746078707724) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 1044956066809085964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980732527781374738436) (lf 878287699444989976) (lf 130857722298476) (lf 83418980732527781374738436)) (node (lf 15839133869) (lf 7895981169550786134046) (lf 15839133869) (lf 15839133869)) (node (lf 14966972559) (lf 792721498770374688) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 990869989521752078) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 878304193461829676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466983) (lf 8264952088618760306734) (lf 466983) (lf 466983)) (node (lf 105181121531399715726983244) (lf 129754385449040) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389501021) (lf 6493974574551758274586) (lf 8389501021) (lf 8389501021))) (node (node (lf 4362346527) (lf 1135023667417153620) (lf 4362346527) (lf 4362346527)) (node (lf 4362444829) (lf 9298276022413756923988) (lf 4362444829) (lf 4362444829)) (node (lf 15504023779) (lf 1153006175592333324) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 990879885126402080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 15570108484) (lf 4764852231)) (node (lf 11342766245) (lf 7084360458003596869660) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 78070694699022) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 666610815545278478) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087519273109) (lf 878297595318222876) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 131403384938639) (lf 94569274638376) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 98417297096740) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 8781650056275731136526) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946329101) (lf 1008913530592428078) (lf 1946329101) (lf 1946329101)) (node (lf 1564823) (lf 9297996781644673400884) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 1071978764487606323) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 69826438225983) (lf 96767358402586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123708011454623) (lf 1117018065000661092) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 136354743648356) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 90165322481676) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227925) (lf 8781650066171335786528) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5301985295) (lf 3178861) (lf 1062958370958999622) (lf 5301985295)) (node (lf 3959808045) (lf 9298023790048298139676) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 98416223354900) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598572) (lf 8117288046444081840142) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1261025489527685140) (lf 10470121500) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362477609) (lf 6862999537914772619308) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 12013928496) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 8560009907512451268628) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639513) (lf 123157785346106) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 990869989521211404) (lf 123710025162911) (lf 123710025162911)) (node (lf 9408965512754617893054) (lf 120956614574106) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1017911383462019235) (lf 1144052856904466556) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575985) (lf 98415820259340) (lf 8657575985) (lf 8657575985)) (node (lf 108203214755541699262988326) (lf 1071953475719790604) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178789) (lf 1062939679261327396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5436219405) (lf 3408249) (lf 999920069864292432) (lf 5436219405)) (node (lf 368653) (lf 8486529180390187106332) (lf 368653) (lf 368653)) (node (lf 15906611405) (lf 792718200235491354) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696787118) (lf 8117360104038119899150) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 50031738740763) (lf 1008913529518686238) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482931) (lf 116559775957036) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 135805658841156) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 1071938082557165588) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076311) (lf 1116998270033264704) (lf 122606218076311) (lf 122606218076311)) (node (lf 137451705688242) (lf 9298167925027583557696) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313297) (lf 1044916484389896204) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969569) (lf 792721499911225376) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229436579) (lf 6346436651858344083484) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 7986511884) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 1071965570347876364) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522869) (lf 891809488611885104) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 8781650074967428808752) (lf 1335435)) (node (lf 1035923583082487970) (lf 9150359765465805717532) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1035945575865442498) (lf 666610813599121422) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020815994978472) (lf 1044957166320730124) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86321931657363) (lf 878307490654584856) (lf 9445804944504986124382) (lf 86321931657363)) (node (lf 3288719375) (lf 102265185058846) (lf 3288719375) (lf 3288719375)) (node (lf 12396644407632502292552) (lf 98417028759584) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224480056518695862450) (lf 1071934784022380558) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 954870334929666092) (lf 15944730714125) (lf 15944730714125)) (node (lf 417815) (lf 105564793733166) (lf 417815) (lf 417815)) (node (lf 105181121531399715324264476) (lf 140749501890640) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224719085) (lf 87971265249306) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 1117010368419266646) (lf 4362346525) (lf 4362346525)) (node (lf 8389042221) (lf 125358687682646) (lf 8389042221) (lf 8389042221)) (node (lf 8634112179769926238370) (lf 891800691847462924) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3358983) (lf 1071944679627030560) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1376408) (lf 3490135) (lf 1062970465587003460) (lf 1376408)) (node (lf 15637749927) (lf 9297969746852769595420) (lf 15637749927) (lf 15637749927)) (node (lf 876635) (lf 12013649934) (lf 876635) (lf 876635)) (node (lf 13429788191944845590604) (lf 5903651735997144842254) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838659603) (lf 878304192388087836) (lf 5838659603) (lf 5838659603)) (node (lf 1071953480082833550) (lf 102265856147496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509764628) (lf 1112511164757819428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549861) (lf 9445804900524521013262) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397525) (lf 864790093830291508) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023575) (lf 8412616116499787612212) (lf 2023575) (lf 2023575)) (node (lf 69825498701915) (lf 1153052355081388083) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358985967) (lf 891797393312874522) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454617) (lf 16644137080) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 136354877866086) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 1044925280483049484) (lf 134706081079461) (lf 134706081079461)) (node (lf 3408153) (lf 792723699739787300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 113260302033034) (lf 3342701) (lf 127556637229126) (lf 113260302033034)) (node (lf 1342130966160048162) (lf 8412670146501176623132) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8634058124478226382986) (lf 135799618797588) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1135037413527748780) (lf 6493992582353198022670) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1261038684137005076) (lf 1134992877333479452) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 106114751766697) (lf 9297969755648862617644) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 1112516663121346608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515496) (lf 738671708118220820) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 52228882915343) (lf 12483387450) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1071934784021839884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 8191345245313766752282) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528894308389) (lf 105563317338136) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 81371846574092) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 120952453627916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424553) (lf 127554355527716) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1812111379) (lf 3506553) (lf 1044957166320730192) (lf 1812111379)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 98416626106394) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8781442890692871716878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 878300894658461736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 13289021510) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 999880487445594132) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 1144019867797536832) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362559533) (lf 138551351017536) (lf 4362559533) (lf 4362559533)) (node (lf 12987084341976450695200) (lf 720660604922314764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224751809) (lf 8560081971703559094304) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 417804) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 122052099571724) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178813) (lf 11811815472) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 999907975236206660) (lf 1597603)) (node (lf 57728185999397) (lf 7379481341585722294300) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 693632411363393550) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255299691) (lf 1071984262045827084) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339658901) (lf 1116999920173121560) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243471) (lf 109961766567966) (lf 4228243471) (lf 4228243471)) (node (lf 5839151123) (lf 990879885126164512) (lf 5839151123) (lf 5839151123)) (node (lf 8121131093) (lf 127552879132686) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 11543863340) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 9298167915131978907694) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 16577708126) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8707583863400931000346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293657) (lf 1117015862219309152) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900736126495326236) (lf 9298185957018279116896) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 59930430971941) (lf 999887084514967564) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 127554087092256) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13423149208) (lf 3440993) (lf 1062977062656868420) (lf 13423149208)) (node (lf 12416524453) (lf 8264979100320919928860) (lf 12416524453) (lf 12416524453)) (node (lf 1794253) (lf 1112516660839645198) (lf 1794253) (lf 1794253)) (node (lf 110016824868412175078228012) (lf 84671925010446) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671562903) (lf 900827138327379996) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (node (lf 134154714497172) (lf 1153057305299779620) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547829) (lf 84672327663636) (lf 16443547829) (lf 16443547829))) (node (node (lf 87971467575444) (lf 1008913530995081268) (lf 87971467575444) (lf 87971467575444)) (node (lf 3825639465) (lf 136351522422836) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 693632409685573644) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 999883785980379162) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008911880453079192) (lf 17046790270) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 96761587040268) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162395) (lf 90165322743844) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2214715405) (lf 3309935) (lf 8707908146763358076998) (lf 2214715405)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 7315529805) (lf 1112510064172433428) (lf 7315529805) (lf 7315529805)) (node (lf 13503584176538450182222) (lf 8117306060842591354894) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805780629) (lf 878294296917508126) (lf 10805780629) (lf 10805780629)) (node (lf 105564995961004) (lf 7379562415175108132908) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869851) (lf 1466436) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283625) (lf 96766955749396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014166282395) (lf 1135009370007896122) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 138550948364346) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 738671705165299724) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 9445804907121590779930) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274378863047984037892) (lf 7379409283991684235292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695649) (lf 98417028366348) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 130849266237452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195179) (lf 9445777891021384646692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 14161191059) (lf 3416479) (lf 1071984262045827152) (lf 14161191059)) (node (lf 59926672416781) (lf 138548935098396) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 1044933530176258074) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 990869989521653774) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 963877533915988008) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 125355869110316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 974928) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 129752305074196) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104918) (lf 13423370312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959857181) (lf 125357748158536) (lf 3959857181) (lf 3959857181)) (node (lf 141302345490593) (lf 891797393312530444) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124410560) (lf 990879885126303776) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1026919682631049378) (lf 9150341751067296202780) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 120958292295692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 140746078945292) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326269) (lf 1062946276331094064) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 129754184122416) (lf 155655)) (node (lf 6912598055) (lf 7084324429206577840156) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 135805256138764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608430249) (lf 15972810764) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 3309953) (lf 140752253354076) (lf 46732801155093)) (node (lf 130304007577765) (lf 92369580261406) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1153019921233346586) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 108861181181966) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 783720902490964012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002839869819446395028) (lf 136350985551916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767837) (lf 127550328799283) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 9445723839029763080212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214846493) (lf 14228676692) (lf 2214846493) (lf 2214846493)) (node (lf 4362510381) (lf 123159530176596) (lf 4362510381) (lf 4362510381)) (node (lf 140752589668512) (lf 1044919782924828684) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 8707755003485306273824) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 129749620490308) (lf 2483200005)) (node (lf 10920940896786848227366) (lf 9150368772665060474908) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 630851) (lf 806241099852414990) (lf 630851) (lf 630851)) (node (lf 15906726115) (lf 5903624714399380570126) (lf 15906726115) (lf 15906726115))) (node (node (lf 954848893111279762) (lf 774704907143184412) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015240155279) (lf 126454441230366) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1071944679626792992) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8560280120191559106574) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214830093) (lf 1144021519279570988) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 7084387492795500675124) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 1071977664975962163) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609204256988) (lf 792718201376342042) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 123705863954589) (lf 1144037463741677664) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592303) (lf 139653010145376) (lf 4362592303) (lf 4362592303)) (node (lf 107598382910851810972958756) (lf 792723697592205324) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 8560280130087163756576) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171471) (lf 3539301) (lf 990900775847329862) (lf 1171471)) (node (lf 15637815465) (lf 9371783744745506291740) (lf 15637815465) (lf 15637815465)) (node (lf 1925327) (lf 806234503185203220) (lf 1925327) (lf 1925327)) (node (lf 130307497500845) (lf 720654010268516366) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963857191877664914) (lf 1008913529384468508) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 96762392371248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 720657309608706068) (lf 974951) (lf 974951))) (node (node (lf 18144022454287) (lf 1135014320561684532) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 9298023806540972556346) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 891790796242665484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106302) (lf 999883785980477466) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532131) (lf 1144050654123114616) (lf 11208532131) (lf 11208532131)) (node (lf 4362592289) (lf 135804450734131) (lf 4362592289) (lf 4362592289)) (node (lf 61029808365639) (lf 999895880608120844) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326235) (lf 990882084149657636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5436219407) (lf 3424627) (lf 15838576720) (lf 5436219407)) (node (lf 368677) (lf 9150593952646429409308) (lf 368677) (lf 368677)) (node (lf 7315628109) (lf 1112477079225761818) (lf 7315628109) (lf 7315628109)) (node (lf 1144045712696983758) (lf 7305703364793423233038) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 32437673631771) (lf 864777999202385950) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 8412616112101741101100) (lf 483379) (lf 483379)) (node (lf 8255135771) (lf 135805256138820) (lf 8255135771) (lf 8255135771)) (node (lf 1121531563521933496) (lf 9932668948) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326799) (lf 1008913531800387648) (lf 122606352326799) (lf 122606352326799)) (node (lf 483355) (lf 9298113881832055013440) (lf 483355) (lf 483355)) (node (lf 70925010329681) (lf 9932275724) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002361) (lf 8117306070738196004896) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130211) (lf 9150296715071022415900) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231053472) (lf 135801497583628) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500755045) (lf 999907975236206604) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 999895880608284720) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 8560280138883256778800) (lf 548899)) (node (lf 11745419427) (lf 8264916049926136627228) (lf 11745419427) (lf 11745419427)) (node (lf 963883583378350274) (lf 140749501890572) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136904835670185) (lf 1062970465587003404) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840614172431630340) (lf 711652313336627224) (lf 8781650099156684619868) (lf 83418980840614172431630340)) (node (lf 15839109284) (lf 8264916051025648255006) (lf 15839109284) (lf 15839109284)) (node (lf 16040714383) (lf 1112485875721568288) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 999877188910710798) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 864785695783780396) (lf 1286173) (lf 1286173)) (node (lf 466967) (lf 98967723868206) (lf 466967) (lf 466967)) (node (lf 105180088500219139439820828) (lf 130849266335795) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224768237) (lf 720660607338283034) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509830175) (lf 1144030866671910996) (lf 6509830175) (lf 6509830175)) (node (lf 8389140525) (lf 9372081013107238862932) (lf 8389140525) (lf 8389140525)) (node (lf 15369789603) (lf 738678302235164684) (lf 15369789603) (lf 15369789603)) (node (lf 3326211) (lf 999887084515360800) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3342673) (lf 15838576708) (lf 4764917767)) (node (lf 128104447402149) (lf 7379508363183486566428) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 98415820800014) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 81373390077966) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 810733704162213916) (lf 1237015) (lf 1237015)) (node (lf 131404458745999) (lf 8412499016312405999656) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995510293) (lf 135800692539428) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 8707908115977032499214) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237020685) (lf 11678081070) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023615) (lf 8265006135112823734324) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 1071984262045827123) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747998) (lf 8117360110635189665818) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 138553766936676) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 11006148620) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277077) (lf 9445732852826087604256) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9961593105864873598982) (lf 3195245) (lf 1071965570347958342) (lf 9961593105864873598982)) (node (lf 7181131821) (lf 109961632350236) (lf 7181131821) (lf 7181131821)) (node (lf 1925339) (lf 891794094777851924) (lf 1925339) (lf 1925339)) (node (lf 1067481769849749676) (lf 8191075022739054264334) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330428900450345598996) (lf 13087506460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 7084360466799689891884) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 16577331248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 8781370836397368541204) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 954870335869190202) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526453) (lf 9298167921729048674362) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 999877188910170124) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 122056126218266) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 8657575969) (lf 135799215603724) (lf 8657575969) (lf 8657575969)) (node (lf 131407277777123) (lf 108856349327372) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227941) (lf 1153011673150914596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5436219425) (lf 3424633) (lf 1044956066809086032) (lf 5436219425)) (node (lf 892973) (lf 125354795368476) (lf 892973) (lf 892973)) (node (lf 1695823) (lf 806241100657721370) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 8191147080333092323342) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404224882845128286226) (lf 13087522846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1532083) (lf 8265105209906579554348) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 108857020432435) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 891794095449096212) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 125357211287616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 1062930883167813644) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358969537) (lf 792721500716531744) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413531813) (lf 6420223628153316507676) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 135802974158860) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 1153030364848504844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359031) (lf 108863462883376) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 8781695110963702595632) (lf 1597579)) (node (lf 1384489) (lf 9297933718055750565916) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 806225706689396750) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1071978764487606284) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 1008889888743620632) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 9297996769550045495326) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 135800424103968) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1152999578523009038) (lf 2007157) (lf 2007157))) (node (node (lf 1946378261) (lf 1008913530458210348) (lf 1946378261) (lf 1946378261)) (node (lf 516135) (lf 116559910174766) (lf 516135) (lf 516135)) (node (lf 139103322218715) (lf 140754065293392) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 8117288053041151606810) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830173) (lf 1144031966183538774) (lf 6509830173) (lf 6509830173)) (node (lf 8389042205) (lf 126458199326806) (lf 8389042205) (lf 8389042205)) (node (lf 1876069) (lf 87966299193356) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 1153009474127659040) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1638552) (lf 3277149) (lf 1071977664975962180) (lf 1638552)) (node (lf 101716705222821) (lf 7084387479601361141788) (lf 101716705222821) (lf 101716705222821)) (node (lf 12175328519692063703106) (lf 16577052686) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 13429788191944845590572) (lf 6493947546356924235790) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838725143) (lf 864776899690758172) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176731410574) (lf 9297996775047603634216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 1071946878650048548) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 6493947549655459119124) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682651) (lf 878307492533633076) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 116560312827956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034719) (lf 1153052358504087662) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358887647) (lf 84667764604954) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 864779649745649816) (lf 16644595832) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 139653412798566) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 1062939679260966924) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3424537) (lf 96768029491236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113261375774858) (lf 3162479) (lf 130855172161606) (lf 113261375774858)) (node (lf 1342130966965370924) (lf 116558702215196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679437) (lf 12013699092) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 738668408778031118) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 1135014318951071772) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 7084387488397454164012) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798001593970114710) (lf 135802974158916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 792714902841458708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572064459407374) (lf 13087752250) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526441) (lf 126456320278586) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1152999578522468364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 8707854079378573721626) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894341157) (lf 6198817663272125448220) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 135799618306060) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 122052099473420) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457321) (lf 130852890460196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 1071978764487606352) (lf 82814444134824463330082835)) (node (lf 59926672416805) (lf 126454307012636) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 135800021450778) (lf 5436465167) (lf 5436465167)) (node (lf 2023669) (lf 891790796243107854) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 878304193193394216) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557072917) (lf 9298167914032467279916) (lf 3557072917) (lf 3557072917)) (node (lf 14698569883) (lf 1044943972181000243) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 1044916484390387732) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362559517) (lf 139650862661696) (lf 4362559517) (lf 4362559517)) (node (lf 12987084341976316379168) (lf 738675003700232204) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224555201) (lf 8781442900588476366880) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 810742502202319010) (lf 8412471988117571960860) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 55531042054213) (lf 1466380) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139051561) (lf 127550328799244) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244349) (lf 990888681219424304) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 106663500726410) (lf 3195211) (lf 655428) (lf 106663500726410)) (node (lf 10920724719606218145828) (lf 7822203199355556839452) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57729796874309) (lf 720654009127665678) (lf 57729796874309) (lf 57729796874309)) (node (lf 909419) (lf 1153049056546455564) (lf 909419) (lf 909419))) (node (node (lf 117108525703317) (lf 711654512359882780) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468943) (lf 9298113863140357341214) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 1112510064977739808) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 129751902421006) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361947) (lf 13087637548) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 9150611976940543574062) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 15570722920) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975724) (lf 8781370839695903424538) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092321) (lf 1117015865977405536) (lf 6510092321) (lf 6510092321)) (node (lf 11658900732827557789724) (lf 126458870415456) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 57731139018789) (lf 1044923081459761164) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 129753110380576) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171595) (lf 3490145) (lf 1071984262045827140) (lf 1171595)) (node (lf 128105521160357) (lf 8412553052910864777244) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925325) (lf 1153019920428040206) (lf 1925325) (lf 1925325)) (node (lf 13429788191944442740780) (lf 8117261024846317568014) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14429659287) (lf 954848892238331932) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 9298167911833444024360) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 98418102403120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 8117261028144852451348) (lf 16443416757) (lf 16443416757))) (node (node (lf 120957017759898) (lf 1026927929504596020) (lf 120957017759898) (lf 120957017759898)) (node (lf 3825639449) (lf 138550545711156) (lf 3825639449) (lf 3825639449)) (node (lf 52232909938719) (lf 720654007852449804) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824383) (lf 1044919782925172762) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1008911880453062808) (lf 17046683715) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 135799215906830) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 891809487940616204) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195163) (lf 11006410788) (lf 3195163) (lf 3195163)))) (node (node (node (lf 3288457229) (lf 3342703) (lf 8781695123058330501190) (lf 3288457229)) (node (lf 3288703013) (lf 117658213859356) (lf 3288703013) (lf 3288703013)) (node (lf 5436448781) (lf 1044933529773604884) (lf 5436448781) (lf 5436448781)) (node (lf 13503516619794991923246) (lf 8560027918612425900046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416393365) (lf 774706006654812190) (lf 12416393365) (lf 12416393365)) (node (lf 105564995961000) (lf 8265006130714777223212) (lf 105564995961000) (lf 105564995961000)) (node (lf 6376087635) (lf 2023492) (lf 6376087635) (lf 6376087635)) (node (lf 141303956185273) (lf 8117360107336654782484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326811) (lf 1135014320964337722) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 139650460008506) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 792714901499052044) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 6493992592248802672672) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044026257412) (lf 7895918118056491204636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197630113) (lf 135800423710732) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 140746078846988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244331) (lf 891809487940780080) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10403111059) (lf 3359103) (lf 1153049056546455632) (lf 10403111059)) (node (lf 3020201997) (lf 139648446742556) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 1112516661644951578) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1044913185855406094) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 1026927928699289640) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702322458773) (lf 9150611975841031946284) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 2023504) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 130851816718356) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389091381) (lf 126457259802696) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 84667764260876) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564759124213952) (lf 1044923081460056096) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1026919682631073957) (lf 9297915703657241051164) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 97926681115941660810297348) (lf 135804450734092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 14764703756) (lf 136904835916005) (lf 136904835916005)) (node (lf 3350935) (lf 1071953475720052784) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 130853695766576) (lf 286727)) (node (lf 11342766243) (lf 7379472334386467536924) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 130853897093132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 17180917772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801187861) (lf 123154631229507) (lf 130856782774366) (lf 46732801187861)) (node (lf 11812577444) (lf 7084324430306089467934) (lf 11812577444) (lf 11812577444)) (node (lf 13893165199) (lf 738678303241830432) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 9445624756539425865742) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 878300894926897196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098977826827436180) (lf 138550008840236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057693) (lf 127555362160720) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067565) (lf 9445732846229017837588) (lf 8658067565) (lf 8658067565))) (node (node (lf 35736342749209) (lf 1117009268907638868) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362510365) (lf 125358553464916) (lf 4362510365) (lf 4362510365)) (node (lf 140752589652128) (lf 1062934181702746124) (lf 140752589652128) (lf 140752589652128)) (node (lf 3260675) (lf 8781541979780278698016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 130849266335812) (lf 4630683653)) (node (lf 10920940896786848227364) (lf 9297942725255005323292) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 745549) (lf 1112485874513608718) (lf 745549) (lf 745549)) (node (lf 16846266603) (lf 6051198666989325418510) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250813074) (lf 878296495806578716) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 131404458762415) (lf 138549069316126) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 1112519960582537248) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 8781641049076476379150) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521677) (lf 954870335063883822) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 8264979113515059462196) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 1044957171353976926) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089087) (lf 7305703371390492999706) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 15301959780) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 9298276029010826690656) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304034852) (lf 90164517175308) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391763) (lf 8781641058972081029152) (lf 3391763) (lf 3391763)))) (node (node (node (lf 3154239495) (lf 3359079) (lf 999907975236288582) (lf 3154239495)) (node (lf 15637881001) (lf 8265006121918684200988) (lf 15637881001) (lf 15637881001)) (node (lf 1695883) (lf 1112479277846396948) (lf 1695883) (lf 1695883)) (node (lf 139104127393965) (lf 720654011073822734) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 95669054717996) (lf 3288703017) (lf 3288703017)) (node (lf 122609976631495) (lf 98418102501424) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 87970862596116) (lf 974935) (lf 974935))) (node (node (lf 52229017165851) (lf 1144021519816441908) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825541145) (lf 116560715481146) (lf 3825541145) (lf 3825541145)) (node (lf 123710025195735) (lf 78070694395916) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099733975230) (lf 1044919782925271066) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 4362543137) (lf 135804584968243) (lf 4362543137) (lf 4362543137)) (node (lf 61029808136231) (lf 1044931877552914444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490079) (lf 999889283538616356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 3288604685) (lf 3252619) (lf 15972810832) (lf 3288604685)) (node (lf 3020201997) (lf 9298167905236374257692) (lf 3020201997) (lf 3020201997)) (node (lf 6241755149) (lf 806234503587856410) (lf 6241755149) (lf 6241755149)) (node (lf 1144045712696983726) (lf 792711605111881742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 50031738724379) (lf 954870333990141982) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 8486403088396713525292) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 135805524607044) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 990873288056537108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365609119) (lf 12886040640) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001528610971) (lf 117660629778496) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332689952801) (lf 990873288056143884) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002337) (lf 8707601881097975398432) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499043) (lf 9297870667660967264284) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933327044768) (lf 4563820556) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498697) (lf 1044943972181000204) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391797) (lf 1044931877553078320) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 8781641067768174051376) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 8412490002516081475612) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177416278210) (lf 140746079264780) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1117020816129425576) (lf 1071977664975962124) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371454885892) (lf 774702708119928856) (lf 9445732885811436437596) (lf 83418980840616371454885892)) (node (lf 129754184655012) (lf 9371720695450234617886) (lf 129754184655012) (lf 129754184655012)) (node (lf 1071978770998018190) (lf 98417028661280) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1859763) (lf 1044913185855504398) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 878307491996762156) (lf 18143888236565) (lf 18143888236565)) (node (lf 516147) (lf 8264979110216524578862) (lf 516147) (lf 516147)) (node (lf 105181121531399715726917660) (lf 135805658841168) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224768221) (lf 7305631313796454940698) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 53330676293663) (lf 1008923977362178134) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389140509) (lf 123159664394326) (lf 8389140509) (lf 8389140509)) (node (lf 15772475619) (lf 792721498568917004) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 1044923081460154400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9666409167489918418951) (lf 3391829) (lf 15972810820) (lf 9666409167489918418951)) (node (lf 11879653543) (lf 8264952078723155656732) (lf 11879653543) (lf 11879653543)) (node (lf 745539) (lf 135799216144398) (lf 745539) (lf 745539)) (node (lf 68726792478821) (lf 8117234003248553295886) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 878300893853155356) (lf 2080579607) (lf 2080579607)) (node (lf 855780697969049742) (lf 95668786282536) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544200348022960848916) (lf 12013830180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114389) (lf 8781695092272004923406) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361941) (lf 13087653934) (lf 6241361941) (lf 6241361941)) (node (lf 1368215) (lf 105565196386356) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 1071984266676387944) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 8191147086930162090010) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 139653278580836) (lf 12953575611) (lf 12953575611)) (node (lf 134706081112293) (lf 990882084149297164) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293461) (lf 9445804910420125663264) (lf 3293461) (lf 3293461)))) (node (node (node (lf 113811198828687) (lf 3244397) (lf 1153030364848586822) (lf 113811198828687)) (node (lf 7181033507) (lf 9298059818845317169180) (lf 7181033507) (lf 7181033507)) (node (lf 1794187) (lf 81369229582356) (lf 1794187) (lf 1794187)) (node (lf 1135037413930401964) (lf 8560009904213916385294) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1261038683667218452) (lf 1116978478823964700) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106114751783085) (lf 8264952087519248678956) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 990888681219186736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 6493992585651732906004) (lf 2023639) (lf 2023639))) (node (node (lf 17044242358287) (lf 1008908580441292858) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622761) (lf 8486529196882861523002) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 1044913185854963724) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841401) (lf 129752707727386) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 29140078370853) (lf 85772107743256) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268019740704) (lf 81367283171340) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 5369266188) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 120957285662756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204243) (lf 3449251) (lf 1071977664975962192) (lf 1204243)) (node (lf 7315234829) (lf 9150611967044938924060) (lf 7315234829) (lf 7315234829)) (node (lf 5436465223) (lf 1112485875318915098) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8560081961807954444302) (lf 958563) (lf 958563))) (node (node (lf 10404368998033204142098) (lf 1144021518340046878) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 108863664291910) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 9932767252) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 1135012668542779456) (lf 122606218076303) (lf 122606218076303)) (node (lf 137451504287898) (lf 126456722931776) (lf 137451504287898) (lf 137451504287898)) (node (lf 70925010313249) (lf 1071938082556772364) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358772929) (lf 96767761055776) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692598437) (lf 6862945485923151052828) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 12013142028) (lf 1630403) (lf 1630403)) (node (lf 57731273269289) (lf 655372) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408183) (lf 8117459201921619902512) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 108857020432452) (lf 1335443)) (node (lf 57727112241189) (lf 9371720694350722990108) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 666610818162524174) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1153043558988234764) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 1008913529116033048) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026184060943) (lf 105563719991326) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 12013797408) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 120955809267726) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 1026915282369413164) (lf 51129237069845) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 9298113871936450363438) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 14764703795) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 8191075029336124031002) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346521) (lf 15033524320) (lf 4362346521) (lf 4362346521)) (node (lf 8388976669) (lf 125359358771296) (lf 8388976669) (lf 8388976669)) (node (lf 59930162520133) (lf 10737680396) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178765) (lf 120957017227296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1638568) (lf 3162463) (lf 1153042459476590660) (lf 1638568)) (node (lf 11879653541) (lf 7379535384781250838556) (lf 11879653541) (lf 11879653541)) (node (lf 1695949) (lf 990869989521514510) (lf 1695949) (lf 1695949)) (node (lf 13429720636300764741676) (lf 693632412504244238) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517438318590189256710) (lf 878307490923020316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715618958) (lf 105564391079976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283858) (lf 1071955128611618852) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549813) (lf 693635711039127572) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230805) (lf 954870335466537012) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1153057310265835630) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 10335322138) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008894837821505688) (lf 16912572540) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 138555109113976) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 1071946878649925644) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473689) (lf 8117360116132747804708) (lf 3473689) (lf 3473689)))) (node (node (node (lf 927837191354310794) (lf 3211631) (lf 140750776959046) (lf 927837191354310794)) (node (lf 1342130966965354530) (lf 9150539909450900865052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436448837) (lf 16577101844) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324327) (lf 738668409583337486) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893333) (lf 1144000076588236828) (lf 10268893333) (lf 10268893333)) (node (lf 864788446912544936) (lf 102266124582956) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 12013142084) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 7305703368091958116372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615255) (lf 1116994971498381370) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526425) (lf 9298194943326812946490) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 693635708220506124) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 9445723842328297963546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88253503491431971867082756) (lf 6346391615862070296604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 98416625664012) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 127550328700940) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522857) (lf 140748495257636) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10134659219) (lf 3187075) (lf 1153043558988234832) (lf 10134659219)) (node (lf 3288702989) (lf 9150620974244193681436) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 16577151002) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 78070694838286) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 878307491728326696) (lf 120407194837147) (lf 120407194837147)) (node (lf 7852171301) (lf 9371954890327439704108) (lf 7852171301) (lf 7852171301)) (node (lf 16846119067) (lf 655411) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 1071938082557263892) (lf 17114816747) (lf 17114816747))) (node (node (lf 7010483411371519295630) (lf 963880284506996808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389140539) (lf 116561655005256) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490653) (lf 792718200033984524) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956119745) (lf 87966299488288) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1026915284316102818) (lf 8486258964412544385052) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115943860034904130) (lf 974860) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500509225) (lf 129749620490252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277117) (lf 999895880608383024) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1409392645) (lf 3260747) (lf 120952453726276) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 8264925057125391384604) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012103) (lf 806232303759261710) (lf 15638012103) (lf 15638012103)) (node (lf 876643) (lf 1153051255569743884) (lf 876643) (lf 876643))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 117110136316053) (lf 117110136316053)) (node (lf 91277957943850287122137102) (lf 123155906297886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 999887084515123232) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 130851414065166) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 1116987274916986924) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515671) (lf 126455514972206) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 16577790056) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 6493992588950267789338) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87046201075363972919820312) (lf 1135030260728823904) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11658900736126092673052) (lf 9298194964217533874272) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 64328745918533) (lf 1062937480237678604) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 130852622024736) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1269899) (lf 3514795) (lf 1153049056546455620) (lf 1269899)) (node (lf 15637749925) (lf 102265050841116) (lf 15637749925) (lf 15637749925)) (node (lf 1679499) (lf 1153057303823384590) (lf 1679499) (lf 1679499)) (node (lf 139104127639725) (lf 8559982882616152113166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 3288719405) (lf 125355600674856) (lf 3288719405) (lf 3288719405)) (node (lf 134155184283796) (lf 135801497747504) (lf 134155184283796) (lf 134155184283796)) (node (lf 9298276040562678857908) (lf 9445426601454356086804) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120956816408724) (lf 12080734260) (lf 120956816408724) (lf 120956816408724)) (node (lf 8120639541) (lf 139650057355316) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 738668406630367244) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578693311) (lf 891797393983979546) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1335331) (lf 17047249022) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 135800021213210) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 96762392346636) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 891802891542118436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5435940877) (lf 3482023) (lf 14764703824) (lf 5435940877)) (node (lf 401453) (lf 9371909845535072895004) (lf 401453) (lf 401453)) (node (lf 6241755205) (lf 1112516661242298388) (lf 6241755205) (lf 6241755205)) (node (lf 13503584176538449985582) (lf 8707601871202370748430) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416458905) (lf 878297595452440606) (lf 12416458905) (lf 12416458905)) (node (lf 105564995944616) (lf 105564659515436) (lf 105564995944616) (lf 105564995944616)) (node (lf 8255168603) (lf 135804450734148) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284712) (lf 8191147083631627206676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357582479) (lf 1144016569262653498) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622809) (lf 9298276008120105762874) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 81368424022028) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 738678304382681120) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044227608580) (lf 8264852999531353325596) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 98417296834572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266164902) (lf 108857020432396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 96762392510512) (lf 3260715) (lf 3260715)))) (node (node (node (lf 14161240211) (lf 3383707) (lf 1153052355081388112) (lf 14161240211)) (node (lf 7315234853) (lf 9298275991627431346204) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 1071941381091909658) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 1062927584633323534) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 13087604776) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 9298185928430976794668) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398294557) (lf 120952453726259) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843072142) (lf 1144024269602144328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959791645) (lf 136352864600136) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668572) (lf 10334978060) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157564758855778496) (lf 1062937480237973536) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1368103) (lf 6420241642551826022428) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 122057803939852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608659657) (lf 14898937868) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375425) (lf 120958090969136) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643fb51a184f209dc6f447a18ffa1e82787c4751e1e3e160358d449e1f46842388f0f02ca3e0e0358de49e1f00f48d0825f08e211b40368f851f063c3c425887700aa1f648d447c990b21f228d4c42d0522469e1b28254a34b139c2ab51a389ce1cd42bb8556a34311d40358d45233f11b48cb519d8d6a1c728cdc03f233301e48865197807a014a7c2c42d08463e1413c8638a32b1b3c365855aa3271b3c36585508d1f0c9434785daa32317e41fd518f85e607e2787c16502de3c3a3e0c8590f81463639a8556a3170f541ed8334a31310e421f918785e20bbc00e50b5a16a18e28c2d0810ada3e628c1c24701ba00e28c0c037006a0d6c070517f82be058c19a517d88d2007c02190b50c6d156641c88508aab15642218554a2f74184892ce9900be37fa88bc0c1099d272636583bb22491d1e365874693831bd438e49b785d6026c1a88302933700fc1b4c2ed06d125ce4ad875d12ad25be4e0899b12de1d3c4b9499b8eae1d744e4496b936e26ca1d2c46312d50a6614c83a492d7167486a417d92d605f488b899aa2f315e42944823904610d28bbc809104d0da61dc83688dc71b2437150ff8d9243fa8bac4ad11791b9e36486e6a19b00fc01e8365219945ce1b288b0a27f44fc4588381114944fe1c183971211433671a8d7700be3ca24b1c3550065225622784470aae06242a8487da27e21f2448c8791099066e36490cc831f0d7c8664189807e00f41d980c302ed061e0c48963030e22520c4c189031e22420c4c19b031143d600a8013088e02f487a5171863e0c6c0bb516f90fe21f28b6cd4100d2399a4b5c17d12d545ae270815301dd45a60d883e4a2cf01cc07747a58f4a202643c8808a2cb03bc8b1d0b90f2d43fe30690fea2c31274268488d8f421ff4408418f831e22320c3c187033623a28afc3bd055d457602f8f76a2b7046c75b5159807e442a8abc20b0bb9454e1d8915286031acc1aa82eb03e20c028aac5a90d251ede364835d0f6d454e10482d1055d454636486090dc1453e36487b6a29b1a2438f49a3877e19a24cbc99713661d844b344bf934612fa4ddc9970eaa26ea8a5c09f0a494526360869b098a1b64418d13f106144f60c680491c99268e89e89a2a14f04bc6c047eb8776429a3c8c7910fd5451e36586ef0e85451643d882ea2871e3c067514185d60d3435b8302a27f21fc43449b7936e1d744b3513986921b0489c485fa26e08923eac85f0fa9034610180d0a14f00fc17690a6934725cc3b089a290db21bc43648e58d661c7a0c4c18911c91e3e3c78872860f0bac183513d8eaa1d5c4b1513b807e44b6176912ca273089436c91378faa217c438513585d60d34181513387220de445847e78fce21aa0bec17d133e1d744b1417d8eb61d844b7417982f20cac0be4f1786ca3c5a898c6b70e3d200e3c88802a25f162c2da512d875e0da2895c6c90d5a449c18e86e090c31b2435883530dc11ece43d87b28f2b1e544308672a2531f9c3d951278b1617723f3c87b0fcd449637d87468fdb1e543f68316a24720043e9c86f0fa5211e43f88468f6b1ed443788008f6f1aac370468b8d160cd2068c347044a03443ea885f0f6d44863778692a23f0a8c19a47b98dde1c7a3c7c78f0f71447617686cb0df61a4a88dc2eb06010c161758304938b099c1348dc8938327044e2875312d544667dc826f1b49445e3af89c0a22b21fc41842b58dde1d12159c2b306520ad2889c1390379022e887808aa2230714109510f901a1eb642c87aca21b13b4082472585da0dac33f833485ff0bac17f47218e4a19dc390510b85da1bd41b751098d9e02f424e84cea1e31b2435690f6a18b0bb41b44bb78d922eda3ffc6b50e450e961d283cf062e43143ff45bd8d9243c22dbc6cd041e16442ed43e98b6e19e42de43e587d20c6c1f24bb786ba1abc372484996e22edc3a98bb887b30f641e983348bf3203c2fc878b8f162122883c84f1017219c405510586520f82881c3590dcd103e1f7840ea2031b2487fc35d0dcd12fe4e2899b0eb225aa25cc4b90cf612fa87ec6770d1212da87dc2f1017e42aa87cc20b0bbd43de1ae86e4a1eb02ec05c8553089e0072879c35f0dcd43c61af86e4a1df00f402a50ed8422162c2ed50eb8d5a1b7a874c03d00a6015401b803501860ef41ad90aaa1cf21dc3ec50e587d61e5c40383f90956010c086852aa1c711842cc8636a1c30d341f150df8f3a437642c8834a1b70fac23085a100520fea3f0c78b0fc143663118452a1af036c05150d580520fac1fd81dd21a7203c3e7c8390f9d13be27786928fb721e43ed50b7a16e1f6a868c4f308a5433e30e829504a5433635586e2a19700a410c859d03b543261228036902721dc40950c78c3218da862c87f0fd9430e1d882b8a18308dc01b50bf8fb221dc3cb50bd847e00da858c3c10dde42c23d1c8770f4542ee06c8334a17321dc3dd47bd8f7a42de43c87a4a16b214441c879ea1671e6c3e6c8670f9920f641f883c898b125c26250b18d9615343b38746a15f024c00e50ad891219b2855c6cd04160cd2854c3bb214f1bec1b64059891a0162852c1e50039428e1ab81ad01c142863658663213f08442f0509d976617a4561509b8bce2dfa84cc20b0bb52e765cb85e51739425e05e84ce8463090c11883348b9316242e4509583c20072369c6c10da5) (ReplayFast.packedGroup 6 0x21dc41b467390ca19ca21ac81f08691e9e40e84348f27208421a4787903610d218bc7ef062d02de3d880b680eb1e9c03a402f8f2600ba007c787001d1e363c6800e8f131e2400747858f0a003a3c1c783001d455e01f803d02f1454623091da831f1b240c7512b8d9a455a88bc4a5222d0ad636582b4a24f0d748a845fd8bfa44aa886c6cd224d440e01f910ca1d71b2487550f98d92440a87bc6c921ed43b636690eca13f1b3487c4107807e041a081c03f0205042601f8108821700fc0854051807a014202cc03d00b1104e1f784128e871b2c3a1436f85da0dba3a5c6cb0e951d163658744820b00fc08244a987e212a2372c6c90dc91b8636486e08dbf1b2436f47498d961d22040c2f101010c0e17583028bbb1b342ee50998d9a427a2f0c6cd0bc1176636685d8a12f1b3484c45db8d9a176a2efc6cd0bbd10461f78410881b0fbc206459387e6164a0e5c2ef03951a3e3679096899b1b3c26644d58d9e1352267c6cf099d134e36784d280ab123402a46858d0a1a3a878c60921e147d6089807322cb459402151f38bae084a8f8c2fb014547be2428452a39f13ac8e751ed81be090401951e381b600cc120822f22fe478c0da5199807a46628f5c437088614928f4c2a10669216e41c885aa3cf1ca432f51e5855219a28f1d17f007a0b4402851e181b600ca8efc3d1054e0b728eec6170cbd476e1fd91d9a20e18da8ebc24500754756385850e847b08f419a4055807a0aac02a51d382d20cd28e7c4e90d25416682c847708f241d28e6c357069a029a8dbc24706693c467888125236d3c466ca81191e2147263f087c28fe30c5c40287f0a3831df48e0877ea35b005c05351a98db61e02029c03d02de014a3ccc8790f31469e1f88452a33f467c08e812f1c45467e71781151c7942a617690a890b325944ba875512d920d641a885910193d4e7a98e09023a360a7a9c11902623d4a8ccc159233143ce37c87469f0b1c2c31c47d99f0a1f627c8c0a7027d3c5639b82ad0cd50db617683b906d9360678a8125022204a46c04f159e2a04c408e8d729e2b366408c8f149b271b2487944d185da0db21b5c2ed06d500066c9847b08de0004744442b8d9e1342000c03d0002364c23b846f08da10ac12f919f028605940ac8df31e8a046402a8291234d2b8e0dc81b706ae0f82543c49d0d25218e1ab803290a308ec3e3c0dd00651eee36e877a8e5b218c339442386ca3d220aad1a901e500066c9847708de473c4288d9308f611bc000815500ce351a0aacd9308de11ec428800123ae364c237885108f60004216842304f205540a1816f0e5a1c2c3dd472d80ce37c20aacd9308de11e4428847b0002475413c803d1f220f2423b82bb08da015c156828b02aa0f943908ae10e0e1c2c83841558e9a1cd4508813d0282038c2798079232a156c08582ed06d61a2437484d1015a0c7c1ef8a8715c60eb4361872d02aa220c41f87c69f2304940948df0800311b421684231f223e2c72382790e1600f431c8053028605bc00048519b2621448d651a98012095a428c47b08de474c8e6857708de21448eb846f239a15dc8d48850a36f04446be51ad9b2646dc23d846f239a474c23788512352475a3ddc639109621dc3dd91aca35309e41e482bb07ca4722428c03d085a108c7c88f951b2a09e4383863910a220e43cf91d9021a04640958f1123523b128ecc4230086008c7bb51b79b2611bc8db8f9123af019c6fb51b79b2611ec23791cd236e474a8e6c47708de473a8dbcd9304f2108c21691b70c72473442588770f7611bc23691a3028605bc00091ad8856019c6be8111235900066ca8f11023200028e6c47908de47328eac0671bf146de8db8d92a39b47346fc51b788f611bc8db91d39a8e47460338e46a36f1c0c23b846f236e473e6f980671f1946de23c846f057611b48e791b71bf1473e23c846f057611b48db91cd80ce3e4a8dbc735236d472e05d9180909b213443c8826a36f1df43bc835907be05d41568557089a19aa8d7c32b07bd468610482b0a2f31df43bc835907bd1eae43387aa907721b441d51618f763e1643b88069e1f139c8bc4deb8d9e45826f4c62b0c521a4a6c9cf0f1b2637a40358dea9f0705948c64deba0961c2c8224057807a015a6f4cde90e16378a6c9d1a11e1e11b42158d931bd63e147c18ddf208e11fc741919721de050c0ac8291236e3cfc8d3d1a706ca1f7c3e080f09f0b4684381842b0846139c2bc85290a46043409c813509563e146ef8eed1e7e007c03991cb00853e1623a91af1f09472e3cb879b10ee219c3dd87ab01e60df40474deb9b26468423684231bd63e0c6ef9047202e11fc0118e83232e43bc0ac82911e7e46dc02190bf234d3e0e2388f829bd7364c6f591c7235f11b40b291969bd737ac0358de89bd711d47c28f0f0e0e11cc21d846d02ca01ac6f6918d1bd5364e8d7806b00da364a82cc82f209a11f4823482f88e611c482c47b38f6620ba8e4c28b15bd471e6ef805d1d0546362bd918ca38b1d042ab51c38e6a19aa8e0c6ab0e4546fe37a836aa37b0fcc3494f0f9e1e410a8ddc35707bd46e62b0850ea36f046479f51b586aa0f82000c42b0846212c428887710721eec3cf80ef0002010a8d3c42d234d46ce873884aa363037419a51af9f02019c6ef51ad86ca03c28d5c0db006946a60b791988fef)) (q (ReplayFast.packedGroup 6 0x33a9acc7490e860c6c9abc6770dc5194e30690f68c97192c21e8652a6ab13cc083420d803a461c1068334a247089489183ce8de31bc43798452a6a70ab40b18056a6a30a5412a45cf883e173a9a7c77f0efa1aac87b534d8d3a1b629a5c1b107c54d26375872ea68f1e3c36b53458d6e26da9a1c08501990db607a836ca683188c327533f8dde1d1a8dcc4d923714cf6273848908a54cee2af8492a15b1cd485653398ad6124a3f4c7d50fd14bbe97791c4a66f0ee44175335889a1932999c13509da1492998c44d0a494cbe2bb9232a65b0dac0855233891248ca285c43521ba142a995c13302ba4712994c6c90c1d4a6e329864d0de24a6a993c239264b0a1416f518f8e2e15f4294844d0c9102368c7808ca6470f7416f407580ea0c5a990c82f0215076e0e081daa63f124c40a8828a63b00a42ce90cb21a60fea98dc483081d4c66279817ea62f188c33553078d764c1a98ac07706694c4e3e382cd017600ca988d1fd0f25493e92780f289a31bd426852f980524be2987d0d303b54b8e13192e2a61b47a4985c173232d4c2601485a107fd4c1e0f9911aa60b18643d353038c32098c12953018c32094a97fc23f03f143a624390e8a5fb117c256925f106a490a97dc33f0da94be693790d3219545462cc9150a5ef1f641fd52f588c20fe2979c6fb07761d12978c3c305b94bbe1dc8108a4bf009c92f51cba39600d2007c7c1001d4bb62d092b8a5d712ac40583f88f8f47a443d87c6a5d3439c43b52e785e6075a972c7c7066946de11991b6a5c7186487152e189c24b7e23e8786a5a74b4c8ed50e9881a43a420752dd80f200740e2833502da0a9402851e9a32e47a487752db8842430296cc35106054b5e94f8042a5ab0aac156833482eb05cc0ba8334a5a7465c87780dd01ae47a61de91e8a5a3129421552438ac6490a967c29121dd4b3609b807902114b2e22981090dfa0daa964c4c709514b1e0f5801ca58b187412952c3891a465a8fbc47923ed474e0b691d2a58301e48e2852b257f04240b6882ea57b0eec37d836aa56b0fbc95a52bb81ae0cd295cc6170c6d4ade31190d1807e43422e7c4850b9d4ad631191eea5671eb43ce52b18ba61042957c26700854a263589288a55b054c43352ab81461af405252a982ca122c8cb52a7891a4a9602a92a3a2fe465a950c57d0a5146fe24691bea53f22341fd529d8c4e4a6e3128692a533028c05286bd22354a5e039811322d54a560fa81f70b660c0a949c01700de07d4179808ca523099c907c61d0382483a947d1cf0d26189c2295283807a123431185b125054a362ca83faa517176c34684cea47b11e491e528986a61b8a943c07b09514a1600b81f6a507463493e528182b2015a93fc4f50d2508c60b1815f22fe08c41eb82dca4fb11ac32491a78e321c448e791a70d2549ee0ac9214a4f30edc41752778c3a1e1a93ac11322cd49ce31182850c99497e22f925ea4e3121c877526f88324982936c143243d49ae0d0816302be49a643d8032a4cf1c4c349526588d6498e38b8648a4c316741fd525f895a0fe2924c2852491494e9298648a4bb1e043bf86ef0e95496e1dd86fb0e9545562d79154a4b3162c2ed52578eca1c7a92ac437088a1932929c7030a21494624e84cea49f1f0421a524d8c461932925c4db01e5492611b82d923be491e1519245a17600ca921c4d90a1942ee06f90baa483132c062523d8b3a106491e523f9026201a91ec3fb0b82201c4098406a47716c432652398d6a1c7a911d223246148de11f8032a46b46cc12952338e6a1542918c073022e03ba37fc6ff06d948be19a922d817e0072915c15b02120dac4178689245319dc913c4bb0a55489602690b704a518be3178510a447458490152218382094a868c48921a1487e1488050a43b094c3f188228ce719cc440521b889a199290cc28d05bd46360e3918ca42f0f740dd521582664712909c415006d484612282dca41f0a74129520d838a0072905c4db01e148261ee82dca40f04b400f80429e2b04cc78a52058bae444242ac4f310a9480e25683fea4031cd43be51ff81b221ea8fec85b0cb947ee26d91f980e603ca8fbc5c1080d205e203865d10b6205a8fac23705bd476e11b8032a38b01e408251bf855243ba3d2c7a50099466643d9198a34713844335199866a0a8c16e5191890a10328c6c5ab0b9a164a872c2a900b1426e14a8ac6a0b314f43c34f83890e015a78ac079014922162e8821290ff096c16f45cf8b9e103a43dc22f04820cd243cc487232d21de23190e490df0fac8c84867803e47d2432c48d1e292156244918c908712347c1483f8912471241cc25d1389172636285c88b971b142e543f987d60fe21fec3eb07f90ffe1f583fe87ef0fac1fb43fb87d60fea262c6c709891b5e36086d68dab1b0436a46d98d821b62398c6c30e611cbe361872e88070fb4201440787da101a41bc5e521350be617182f8880b0fb4202483382664662417c2ed237d208682c880588de20ba3fec48923451f5e40287d68ce721bc33940b78ffa02da3c6c7fd0f191fee3fe87fa8fc71ff43f147c58ffa1f123d3c8790f4d207e41f88328e5b21ec396407590f601d240ec87b108500be43f802e8fcb21fc3f2481b907222123fcc8390ff11e164338784902b219c40a478790ee1e1a3c1c8770f051fbe43b88548f63) (ReplayFast.packedGroup 6 0x1ac49fc515787660f8a0c3c18322ae061a9fdc35306054fe61a986e4a7e70d4c358911aa7e3146405252778fee1e7287ac451087e0a1432743a584ce0e92486c26b21ea03ac4869277268f45d40195277a4ee0d944845277807e266c86288dd076e0124482490da1ea03ac01f803d06ca00cc1a79175121244ec862836f121a0edc33b890522360b0c8ed8e68a2eb114421f834f03da0a3488d86bb0d6e192248bc29305310c06075844f087e14a40db83b3030600441a6929901061af401a803323b6194c8ba830107c2223c48f89170e9a0d2c0658699268d45d61a6801103da4a6287ac03f007a38ec02f8f4081d703ac9f890f49303141c4cf8509130143d606d93fa925300fc4944147a1ea39240a38e98a1eb054c0a28f98925304ec0d793f891d315ac70348bd835e148a075c0c705e600fc01e80eb1c5a352471d8e89003e01cc089845d01121eb4443c79d04d6010a075d3f127f643d406382f3007e00f4075805f00ba3bbc7a08ff3003e01cc08980890f521eb485c879d101a4a5c8bd888708ce417c2bc93f31185221e009804304b6099c7e1823703ee00dc2ca841507f64072075c8bd007e35fc6b293f127f643d46e880eb0342045446140eb9bde115c0138887007a2b546e08475007e35fc0398bf927e24fec06382f305d6113c22388e902a601248bd89290aae1fac1df894f2176039407582a30112381493b87a8917b00fc6bf8d6527e24fec0d793ff0af222f408b8dd1097245d29ffd3f127f606bc0d4803d007e35fc6b2917b02a6045444e53f1a7e2018c02d8deea7e300f46a480691d1143d61a8803d0aba4fc407090f522f64fec2b393fd9bde016c74453fb807a39246cb805f1f114fc69f8803f01364fe69f9813ea7ef3a2402e8ff2a7eb070486a53f38136113c21f835106064d1435e8522a7e3113c21f835101b64fc429286bd06054fc645e83510972141c4c4c6b7060522f601e905f1bfa017c74b4507917a14142838988917b22f428188d2a7df186485a53ed87de0fc49da5379877a00d401b9379239603741048334a7d71abc2de47bd82a645ac3de9392a7d30d6c19a53e7a1fe364c01953e58382433a9f1c1c104ad10be1e5842ea6a318749a842ff86a20bfa9f0c06d1efd198630e81c104ce197442e82528cb720ac330885b0866196a9bdc45926f54f7e225801ca7bb0aa493853db84d6376290ac079242a13d488193d9a55612dc05253d790b6197a9eac65d10bb1f8c42e53d38fc24a42218c241045e45fc028442f8e120e6a005c42f001610c49e783650f864f463f08256a79f0d9408e80f2a79b01f40ab8104a7970d3c17f53c9845607140fa53c780ee035c05353c58b6616b43494661890e20ac412885b0f6215142a181430982015c20982910b7e19820d2c1a510f14cd621d9334a7871c2c30b90b48fe311cc22b925f22ee4ce23c9c2e507521fc22e5c5890b9510d630c826d06ca10d43c987c10fc203cc004935ea3ab04a42b184d908ca47529e0c46300460fe29dfc3b105614ef640785590c654d0e06184ce8ce316c432544c582ca21e2259c23505bd12be2598671095d0c3619e934281a702d426240cb81a60c3406553bb867e1b5a9dcc21f226f44dc36c44b1892e12c28f7c3ef23dd4ede1ab83e2a76b02f421547e78fce0be29d9c109020a4ec61dc836aa74b005c0fc537188f64dc298dc69b0dad3ab628c86b50e35397e7568e551cba166472f4eada63616742d08eaca63739fc2cd8e7ca35310ac98d84ce812f025c00e4ad59a9201946f7438b87160e441bf8b2494032b545668a0106e22812566cad506ea0dec5665163850a4d026fbc46108ae37da617c46308ba335a570c073003e03cc8b1804295ab280c565838715a92b6638a91a895a730bc5708ad306e22b62617cc2f15aa0df45664c2f86ee0e24565463d8172007231ac635085218f25e6cc2f179a01945f84c2f80ba01ac6174be3a74a2f8a9d7c59927354eb62d0859b1bad4eae20e8e78a75311842cc93a7883a0fea612c88d00852f8e6638c2500be2f8a9d2d3a500ba01ac61653a597de01945e553a39b9e01946a150d387f6434c0ef53a18f9e4e7e3cf8042a73b16a48e74ffb81820072738c5d5082535467388dc91aa201946fb4e71a73a3fec02f8e70a73b01ac02e8e90a73736cc2d08e18a73301ac7375397a72e37d422b8dd6a72f118c22e9022a72b418c74d806520054e4e015847b00994e4602e8e76a71f40840a98e76a71b009c9b14ab9945e28ec1be8a668beb17d455c538b889a4e2621d8648a5f71a7497d53878bda29d29c2c44d08864e0e36686cb0cc94e0620d841920394c5630186e4a03302ac05282eb26292b0e20e841b203117d69c08ac30bea2eaa9c0c5f70be22afa55ccab916f617cc5bf537f8c2e11cc3c3537d904e202492f537b89b211c43d3452d8056101a293c527087614b29bcc0bb00690db637a836ca6ef042499b8104a16b11a485a8042a6eb059c0b0887aa6e704d48815371805610128fdc4f302ba154a288d1fb011e0df4288523189b648c29b7c8350a214db61b288230fc609529b5c79700854da61fc88350a194d9e0ab9268a6cb036c1e883d7253201dc934522ba45604129b1c45707f14d86210803aa6bf186412b462f8c5e0ffa9aec035006e02ec43d535b8682448a067c2f92252))) (q (q (ReplayFast.packedGroup 6 0x34146768bc908320fea5e2c64d0b2a118c0118bc5189f2f241fd841d082e33d25e4c80f0fc250e25e2c46300463494135813119d2010a1d2c259086e1114327848b0fee46fc65283a50e221c5c3a18bc5178734045e18d10978b01a464f8ca9178709ac3948b08874b46fc5e48069074909661708bc504b22f0c6274259978a43bc14891bf04b1328e9db82de84b30b94173846300463434648861d04b209ac0928bc698e300f4916887a9793118c0118d0d19fe32441359439024e2f1e3f0939e978b43bc1489197077a1fdc8df82e905c2118c1f58069178a11ac63892a902b2313c5e48bc7177e11cc27081191c6531c603482e505ce118c01183eb194a328c30e826b287211cc20e921d21ce2b5c26b8877905e21da5e2d197237e0ba4170846307d60e949548159189e2f245e28bc7177e11cc09884d91c65313e8cb815f21de0ef443d91e907ae0b7a5e0c6b30b710e961708ca317821074a1683a5190e43049698acb890e10821d2c2e705c60e923fbc2e505c6091416f83c31a462b2c13594390fbe1fdc1cc8131023204ac0928cff18e2313c4198c909597091416c82a1054a0b7c0348acb2886465aa22c7dd0f9a0772565c2e505c610dc222864f247620bc482826b1595510e1709441017619b40d38bc107b151061228032a85b326c8878c429a4746fc69153ff81ae00ca652cd0d00d23292696c0bb23d132d617382e308c634346968cb5083a099c86a53d9817603829e1c0c127b14c3e014930ea42b04cc90a522385064f0a067c33d019d2b36013922287170e2c56652ad89c24ab2570c11315c14dfe22d937ea31f11ac8c7533988e64ce291ec02924794f3e142942c9303136c9e7414f821a2602006d0eb029d002e006800aa6970d349a5526f805249ba91dc28524754bb623092eca407009c901466d876619b2296c47b0a590eae1d593fe9ce3121473853158d5e4c526fbc4631bed4c262309308a69b0cfc9a65353891a4d4a903c467240d21560ae8854a3b311848ec83faa31b1dc40c74deb817a37aa314c6292319445e3679116a24f1ab4893543f888a193aa1ec2e505ce50ee30e8256a8731874a1854378f3e50d630e93d0a85b11ac12285b103fa49cc0fb81c5038e192c38b942d2867107c2f092890c1d50b6a168038a8630b94173826b04ad50be27681350a5150b60c78612a8570ec415b54298cf61b8aa0cc2672439443e011812d24be443ca0c542789563c52925c11b24954f6605e84c927b1509601182e705c6167413e81dca8471aec2da4f1581b63c52925c2e905ca492aa10c05f19ed268e4d18664a83f056c1e881b8a83b162c3009096a74f01e408491c50772036c9e6926899d31e6c405879f0f9e11743268595283a32d491d8d2d19d2008c9d3541d85ce0b8c01081dca8371054864541985d20b8c256808ea33704dc8cd541785ce0b8c01081d6a5674acc04452ed84ea4bb2a0ac45708e649bc97ed177092547fe09192fc987f00d48ff8036987b3454608805f187d30366898c3d00be3032a09c0db23b550461de82b0a81f16c40fb540d86be1b8aa05c163236d50262e0886ea80f105c86d54018886465a9f8c7cd0fb94c4623e9310a777025400e53478a2a114a995c453237b0fc48de46ff89e64caa080c1010dfd4c3e98783faa49f041c0858079028147de24e84cca2e7136496f515187d645428acc41b23ed19b60d393b68ccf19b422286669c670d9430e924e95ab01e4081499b87de48324b9c03f1b0125be29c80d292bf1af404f92d89253026c4944895889e111c44a81a70aad253e34c85f3122f0d2436a490d8caa1cba329c6af0ca524263e78788920b0d34470c6b7223523763b983590335235e04d80e09153026c09d489d86ca38ca447c69d2775222611b81f68fd70efc3a447b58dd61cc2180c3b70cd5053e0099289220207e2075c90d15aa243401f8d7f06ca0c040a78e07251203ac3da87eb22b225ba3dac94912ae25cc3ab87610d6e257c4a7851f0f7103ae486803f1afe0d94a0380eb22764d1c484414f921a370401f8d7f06ca0c040869407007a35241798451088e053c1cc87f305320a4414e8e050cd61fac4a483dd0ed21dbca004299a1ce42e412a825108660024079414f81d624345fb8bf3007a352401f8d7f280e0d943a6814f22ea50220a7c03f111e24241a190c513360edc46e8905028a053c14c4301a80e00fc4868d7f007a35245f98bf701d60c0445288890f6a234c01f836522ea22c445087eb227643144cd834711ae22d41db889d0ea622a40a2814f122d1ed6180803f121a35fc8ac91728603501c01f890d1afe03ac00887b511c24fc48a080a5022204746cb83011bf94fc6470803f121a35fc0758111037a365a470c7b5007e24346bf80eb0022045408e8d6527e237f23dac03f121a35fc01e8d49087e502c3da874d2512044408e83651b2e37f47878dff02a625ac89d81ab11c11ed6a06940a81971ed4065540d921a00fc6bf8e07022204746cb857d1bf9502e01f890d1afe113c21f8529023a37f256ac03d15a950260758032a80f2434075825f04ca37048ed8daca6eb4dd40195405a166077275dc11902563aea0c4c03f007a05e4227844703121dd43b48550a8070cbc15c5401889e10fc01f813b027a028429153ff8dda1cc20a6c14d1e9926ee4dd89b2a7f3) (ReplayFast.packedGroup 6 0x47c606e91f0a3fb07140fc485190a237ba15ec5c10b32185c23083fb23b221bc40782bd23f9516613f91d8a8af185c13a5455a2364f1a981c80f0ab218d293fc61924fe4764425800321ce4c0aa29c035246e1082a28c3b307bd313e2b28c4ea89f4bf486d4e3389c238caa26c7350aee1dfaa25c5a1282d51260df9300a88f01f400e42758052168413a91d8a88b0bac17781f8a8871eac04440c98052498205bc0d700ee0292016c071005a03240a484c3016d4c3611d822b06694b8e148942490a34c346e0417382e62144971543f9c0a37fc6bf8617062150f605d8334a87317045be543781ae01dc06251b3852246caa16d0db101e1f84a12c61904d248828d9c5990c32098c8d9800323b150868e9919aa57f436c2d092bea82f185c8ec541189b6047421a53a78ab24ca29d0c82710124ea2971d3ff02f54afe95f880ea3674b8c8d993028bf317e41fb539f8ace4612994c61904da438a974c4710ace124a0b9c17325d1214642891d2a61b01b46cb50e987de3e9487451e78476479a976c01703e94ba64288334a5bf0ab47c152cd837e4d7a962c48719ed4afe2ac927ea51f1c1c31c527f84c6431a8b3c10f22cd49de01e924b87de461a921c2950cbd48c6004808ea0df09d430c906e847b08b411e516180fa042a837d16120dd48a6276852aa223174488851e785f607d2865c29504c6432a8b0d1b32441448e2ac863aa21f048c2569242a1cb13b408350cb983a46cc976506f8b4209d431b4faf90f250449384fad9f5a37d420c8dde9f5b107420b8de69f5713b49664fa7824a04ac7624fa5807a461a7c3c3b305b53b2e0fe914105bd34ce11a82fb03f934967b0859d1f1d348e09281311f1533d60a08cf50279143e23180230236143c68cd0df0085143e26d811b0a1d345e7e28c1d20dd343621d844d0c9d33fe43c815f23d133de36686cf082533460ac8106998304c40958ec8994b127425b4c9b82b220cc27681352206041c03f8c8706d620bc9144c91808622341fc4c8b88c6008c08c8365286e010a643c2a518ff058c0284c79985600ea638d25f22c248c2262d271054a0a8426284871856107c207840d00761b3434786912175090e1eb824305bd315668c84ad18a931ae92f888d240d318e239846f1f0d31867d785651f5531362af856b1f5931262ce8c4383824c3a620cfa5025a3b2a61bcc2b24e20a941508879090e0fbc01e93ff0066461c06e87c718621b342094c2b8482091493882a5054221e424383ef237e00f48c38c3108261b342db8c709847108401b4c219eca3e9c60ec1c12589306e235928e982711ac324844d0a452f1621b943e978711cc2494bbf80f24afc8e24bbd84ce3f0a443c2671f9121de1338ed28fcb11c4188c4e10f0d0c3e26c861d25bd0c26245930c85c302fc05d80a2853f159c2b8908e84b3465c0b491e8805f50840178c2b00d600bca108c2b284200bc12c8c23050a308412d8311061e0b941738463004601a460e8309186e0b84021879f0f9e1f844438251287a1f443f2829e85c32ef4170810d023204ac60d8c13062713b49d3430986120c4418782e505c6118c011813100862f0c3cf87cf0ff2505c1ce83990e12448a017cd2319ee31e4235825904b60ba417282e708c6008c017831300861e7c3cb87e12172095c128943d08660a44079805121de05642468c7e8627096c086812b0232312443b84ed02b20c4c083927900a121de1708c41177e478a189c02309da056441990e510f23184626943d082e4ba2017c06918f211ac12c825b28420c4c18482e906220b9c231802307d6322c14291bf190e3294239943d0c3a2f143ee87e121ce1f8c41187cd0f0a1e7c26b941700860894086811902561f446318c43005e466c03c841702da21dc0844c4982560464624883318d531e66918c911982324412c825b193631e423180230262010c3cf87970fc242e492591bf287231fa63cc463004631e4021879f237e1f84a1c8d249937118c0118d171936331609880429937056417282e70f3e1f84028829104a1324612c825b08c6008c6458c910262010c3cf87e1237e50f46524c9199fe01a464d488786120c445e18225282d014e245805284b350844438c2b04b25084443806b1845221e6918886942f010c93b8398941705648cb488784b2324466282e905ca118c01192a919a2282c635811909c2221c0794a0ba5523344071813509da05648818d0d279a041c43c919700fe04ac24684d524b609ac4eb8a0b0a82285a662ccc51a4701ac67b4ccf847600ca662cc9104b233066678cc50262118c0118cc118d6492c443c7c1110d33060ac88791982038c20b910f232e110c6864c919a4601ac0338c909a57118c01182732742432a691c2591917322c0348cc498f3046463c4d1189ee49fa686cc6b24f63122682c01b03e934062bf81b899eb01e40854ced875e20ba674c6bb223532d633b86870b7132a643c8c310825327e2b88c4f8e522e92618c6cf01860cd25e4c6cd26512f1617382e30046099c2ce944528792f0e231802304fa4e84a124259a842096461847f78fde20921d2c47d23cd09668df87f704b210dc2228487091619343278595074a2f1438887170e862f245e18d0c9793118c0118c4f237e34ac65a8d3304d6476c8fa856503662bca5e2c64d0b2a118c0118bc51a1a)) (q (ReplayFast.packedGroup 6 0x8c23192110522017ca47905ea947107c01b548f98d651542558eef25823c547a054558046118ca47544984720f7443f9455294615f41ee8ad90472008c231921122260a44a58831b077a0c0c0dc810d00861e7c3cd87e110160fec2ca944903f152c61ee857d2226484456c823905720cc4192831d038a30fc18181f90b2a181c3c087030c32441aa51d4550afa08e41ee802308c630d4619921123be0a4415192c1217638ec09a81bca227036c889545584720f7443f9454a44704c4911548fa5ea331640887a11989515611c83dd0046118c16e82911d2e31ac09880430f36202c97a84ab1c5a4b0478a8e3aa5c7168486d880f0f9e1f8497182dd042a076a960c36502320a649b54c9180e638ca317c4330f3a43743cd880b08c218ba32ec0230a4614a4255810d1921023609b84ed258100060469005011a00042318ff328aa3ed42d08281291e105420e841720063fb424385cf081e401c2df84730c2e18dc42587ef259e1972a47c2810b42008ca0b90db200e203c24687e129455156000826f011a3fcca2a8415083a42f48015455811a0004a2a8edb18d63ffca478ccd1996118c01183eb255252a480090070c2e505c8a894b70b2a400c795823f04ea0a2c942548fa91e3fcaa2ad455011a3fcc000948f80d23dbaa42c87902be433aa3ec61922a1515606d9452a57f008c231929fa1b6432e40887a1024a010a24ec0430b2a4a7a046d485011a419213dd437099a19ec24e9454811b52c495494850002118c011827b20c2023495f8eef28fa432c2469197028605648d18f40a1973f0c8659066a8fb33e467e94532952036483390cf0c2e410c8ec8419082a42f483152bf99f233f4a3e91ab082a4afa046d48529624aa48308cf919fa000413d846300460fac2ca85990b42418c7e190bd295251f420a90671dde185c635905f291e465c02884370886023425594b71e8204d466892790a5552de08992e126d5523ea479236a96b1e84a44c12b0085433ea4092a907de4b147d29488811b08fc01193c1101e203491b87e10f5a031c8678009037e0232a59c8110f423e9c02154b1a90a0004a57c0671f1137a622684a91bd152b61b28298a95715e48d254a9a9024a9aa53c61721c552965058f28a9474b8c87754a1826a4392a36c07728d9527e09a84ed19a111de23b83108c37186c83d549d83824c72a4dc3f3038e0072a4cc2eb014d41362d085991f91186e20c904c89bf186c26f8786a92f17cc53652e789da042a41ad2e7014d1ece2398834896303343d984b0a92b0d3419a54938b3a4c3aa48c80b0191522e0e281c70bc152160358000a70b4e148ca4acd89b62b32988c4e126213ebe243840f24e208447d75483891a282a95fc461257e3f0aa2bc07b096d510e2bc84e7107d00060008deea6a30d949a847c380e6045417a80ef0f861efc0639442a87f198c30748358c2e1972286c55f24be20d4286542d8c324762286c4db095a045c28653af85f602aa99dc291285949fe85d91b7006547de21091aaa01f091c2104fefa01a3fbc2e0900ea36707b405547c3822a01cc0db81bd02860f0c07787c30f7e1fe43d5839f011e1c0c255852697f70a5430e81c124392de62e089ae90a3167412e8c42800321440008415083a105c5fc8bf51c0237840b1c487081e21e42e9816302be46dc85d803a800300046e0480586ca280a216c47126750af63b482b484eb05649b9400190a24aa47018001057a2fec13a842d23c246ac5fc8805048e4a9c5bc4805a90610848d99270857b000442892a92902514c06d8bf9057a08fc01b841f100a2fd49534805900a10b2837d2fd24bd10b622b8d651bfe37f4119d48524bd000642880010272036c5fc823305e20bac051423390a2000406d94532356478409c8e03255210b41238233083e45fc02881b5076246dca1b91f7016d0006701845700022de424690ef052241bc6d64b799c0a515c6d6442da75e0fa422b828f04f22b942109271052249fa13ac42d08e209d46d840019c062144a2982bd047e00dc20f800117ea08fc01b92a917f20364a40803d254e523c8cb805108820a2c5bc90bb041a4f2494286bb06052de6221845707d60ec41df83b716f215740d7849319a250fa5bcc1b9292207f4303948b0efe2de46ff5491888610dc4af93450a45523ea40917f03520684a46828b279152364af83030d6e149a15ecbf917ea0af2a1fd43f1049522e55d82cb16d12de62b28e0695371a243a542bd90a2514c06c94811c064aa4a4484d308420af401b8b7904564c348bf805115360efc2a08b82a91300f41f7848724e221e40b1917f041a0844a43d1170825514ea40945300660fbc24392c504563e94951548181be333a5fdc45717be2ffca408bfaa90b157c97e548388ae36cc7058e132903436c2af847125f951fe1d883e0857b4aa46f2846f057930066008bff22fd0af69548c011ad237945ff8e13004e4a9c15e8e14a8fb478406d822b0476514c8bf8878a20f11841fd91070c7551ee03b801c8ff70e7c3fd8810a8f3185c23c8786a8ef42e44c05475876a1d22a2cc6170b425162947c61904da4a3aa39c365287551c62eb8412a8df12b47cb546d80f205eaa35c36304a151a69648692a8cf071c2c954658dba183aa31c6170c71518639d8700a8bf02bc067545d8cc6104aa2dc7230ef5) (q (ReplayFast.packedGroup 6 0x9bc011942d0f4e08e4025859528a6511457dcc87179242ec1509211034e0142446c70728c51e9e02591bf04de012c95484c5048a478441087a71faa421c86d880b1052118c42990668f4f012c95488210046118ca0b85a11fa21e9c429911e8f4f1ca401194170b42185c025846307d6209c41588250f32224440487a710b64b84021946325ea135c32f810d0e0612ac14890ef00a210dc0ac852b1e45214e2b284928ff716842cc8fda8fdf118c903888d2405142e2d085991fb10ffe6408c8306690c4e23e850a81cf1c14a31404b8ff6012c073904d062610548d5826f0046118ca5d804329aa1e7a073d41b0625012e189841d1d620c4c025805f0b9e52e2025c7fb07fe419c1f584630046012c13783ff15f6039c30b826f08c63a2431b94c11095039e30b8e571f9a120414e86371096214c3d190e70fde1e1c3d0930104aa0e94021800706c2039c7e3810d009a3c840a1935495f7414c1ffce5f062609bc31683ff051a2bea1ffc31304de10540118463218e168495c884f10a61f3440587a107fe010c02f81c127de07740438e2ca18f017c72c4091901a1eb404850538c2e09bc18984150096008c2d0904d1f9a4fbc9788ed295f7107431683e929a62bea758c05f1d35397e02f8e9e9c631aec96c47fba96a0c4a319c2392945142e382861708c60fac2b084d922e6142c42583f50c650c4e011846304de0c4c2cc83fb101e15642cc8463218d0c4e13783130ff6012c011863b1d62414c71846358996104a189d413062518ce30b863286271fec025802308c6397c02f831304de53441fd880f102215643d08043025618d477c4c0d82623c0a189c04b0ff6397c02f802308c609bca6883fb10221e84021810d29b204640988c0d187a3d241899070a9b31fec011846304de53441fd880f0ab218d63838634a9af0fec40794d58ab2431aa68c5a10b323f4a72fc7fb0046118c3168e5f07f6203c2ac826f218d53260a180eca97f005c05447fb84de1fea871c12b02623c123fdc7fb21c6012ca5f511f8e0e008c23194c710221e84021812b26063b4a3fdd0e3223e21fc12287faa98f436c7e147fb80be18b4383921907863f0c77790db02560bd43fd517da98a3ae288fd0e30096447c11c94bf0046017c8f090671dde185c978511f8472008c23194c7297e017c3838cfd19f2447c086812b02323bbc1898f40a23f08e467c8cfd22fa3d0409a84ed279a00cc11c91df01be42ec88f9110a98f008c23194bf00be1c1c82f8c6b0262010c3ce90dd23724184777917d0dfe3d02a62c11922f952fe02f9068a7df036c8eb53038b424c0c86d52f18e0e04ac85a517d80861e7c3fc92c106ca0a44978839aa1c709bc43f804b00463a8471690538e0e04ac9f7487f848a4782280c12b026238ba140c28d05b1012e43f804b0a020a04829841d082a43047e15053882a43047e94501809621fca5f863b083a16641ee8415296a533c7e18cf919fa46ac777850120a6036406f90e3269e21ec39b83c120ce06e430b917ca1c716647e185011dde33f467c862d07d20f7416f82dd0bea0a4488f85bd20ce531c355861722fa5322280ceef0046118c1f5857b0afa418482f94c508fe481c09684ad0a01414e01d8241045e0f740118463037a485c9a7810d29a2010c833879f0c2e1564871462fa99e105c82945018c5e1402a69c5a11fa553461e084850e6a103406184cf0d2230c2a67d0630832410a8bec10d22f953360868042a97f21fc0258e9b083a3a22a5ac4152181515636486cb0efd509e8c390ba8c77017c831404b90fe18eca13826f0046118c1f5805f209a0feca2a857b0afa417c40787e10c321404025847f284a3f1aa2ac02308c641341fd88110f42010c08683dd299606f40dc80db28aa417c6358eeea8ab008c231904d07f620443d08043021a18b4a6487150b7a04ac3bf8c5118a60f0443d9218a84f09bc31d802308c618b443f8e5f07f6203c3f087cf28fa52fc72e463b90fe0f740118463046e47d416e825b052252d402f94cd07ba47d411b82dd0522096c01184631a12341c30c92c11e8e509c836857d222604d4a678ef5037a165431d94c8a84f118c01191f504b608dc16e829125823d1c6359455284e3bd2a67c237222604d40de941f01be42eca4691fca99b1664a6654b587ba08dc16e829123ea096c0118463296a53361fd880f10221f843d080430c3209541c19106a96b0f7411b82dd052247d412d887f0046118c2cc92c10c3238fca5a8eaf24463a942be9113026a38c40de812b29921c0c85a54b587ba30ec61c823705ba477c15190bb23b518ee381863b296a214aa65d4cb037948161519204998b33141fd54c9a992149a88fd1df223d532e05d81b8a9934fac3c054c78b42096c011846307d6419c30b8481298a203c28087e11a2d531698494c3a0be12b4777487f90fe0f74122862d2431530687392908a03203c40388110ab21e1c3d0863b0a02010aa5fc6192442076c1488215241121fe43f8415047200daa5ecd11021552e67449449882e3a1243fc23907ba21fca24548f886e154aa24d48f28920f7490882910472528c2be911315b2017c01184632972010ca5dc12b1ddd52e601184630f3e1e5c3cd87e10f46202c98083fb037e410c2ca81f927264b640a19216a96316fc296548f84720f7443f944907ba) (ReplayFast.packedGroup 6 0x47848898143046e09042bc92991d5201bc03c8e3f023213848b250b580d2393a849c87f210f3a240348e48a0ab02dc05482f106693f1e19882b89a3307046454cfb86c250ea3d1c4630046199e0988d190e1246e21dcc46b1f56466c1dc85328b3f05ac19a453d820a04240ad853386d620bc31386488a27113429544fd8a2613f2298c0db23b64d92289c00500be4192280c3af05b913f60028e9c89871c242894499a706447a202c0790266028a1e3d24d0c960ae40cd82110c1d0f1620f840c862713f43c3426f8e1a1a4a0e1c683096d0016002804b08c6008c13781c3237e0c4c843812500861e6c40583fb0b32418a189c06904de008ca3e800500963e6a0e1c26f000a118c01181c306260494021879b10160fec2cc805b1d1d0c4e03481c384de001402584630046070c7c78c93192a16641fd880f10221f843d08043021a3e9c7888d2300f2466c7d5803f06c20ee4189824110f6035c11b9298862700dc21083ef259a00720e1c26f000a012c82a404d8a02010a003cfd705b20b7c1d883d9276d00163d1804d048a012c231802307d6199c8df91db2946031c2998fa70506010c3cf87970f361e743f0880b0f920fec1fc859f0b2e419c821861928620c4ca3c847909323e247778cfb1e82014c83084df0e5a001429e84c3000e14c40cf400787860f1c1e282dd062e0a440e1400588f2186401184630506010c3cd87ab0f2e204c3cf87e1080a001c002825701120df485a453380d20914a51804b237e318c137846300460fac7e38c6b02563e7c7cb80430626185c3cf87970f323c4c85a885b26fe209c27687030926014c2ae8f990cba14cc21b92cf0cbd3f1e02587a31d8d199e3338e8900b63f1a333c0690ccd1e8e026824508c6008c13787a3212645cc01e91db01ba0494021879f0f361e743f0880b21ba0fec2ca944524320c4c5e492d3061211048ea8079003a06fc0e2930123a6487a8eacf4323aa3d1290cc04d048a008c231826f21261e8c8b9812500861e6c40583fb0b2a51141fc84ab17924b4c21b808d1e820c4e011846300861e5c85c879f0fc24b049368312a41b4a2437186ad03f145ce849805b0f463a2288fc3351faa0b74883c3b50cd5424e3d18fc780963e2267fc24529451e8e034804b0cce46fc7cf804d0cce091402591bf186e318c8ed80dd007a09bc231802307d6505c9118595288a32647cb92d3061211047cc8cff1e2601e490694208ccf012c02f8e48809b013413784630046199c034812500861e6c40594c68ccf46fc02580230cce1684a0b8f9e8ccf012c7b1404d809a09bc2318023253e3f1c026d09304de012c231802322e6447c849826f0096118c011910721b6201c40887a310261e84021810d0b9e391c7888d231f0201e42768109020a11ec015852d028601342df8291257a199a88fc26f223e4afc7e3911ea2e7441ca5990daa23f424c137804b08c6441c86d85a1101e156495c8f92a20f424c0258f60a12701a48494fd585463f5285ec2f12931424e122804b0c5a017c720828d26760b62843cf8f1fb63e4a24ec10d0939184636686c90c214156011805f28fa393a7eccc3718453f5e17582ef03e93f5615383349f8f016c0348e569a5b34b48cb4f6582123d6e03f8692984b33046124f099a6a183c84c83f31a6f163c2294d3583361b8c357852a990b31ac7b24c8385d652523fdc80b25191e9e1488c1c8d0b45bc398431386ca4d7c00480ec83531dc4944404b80960c4c0d4850b882a1a1464194ce8627506c0d4c04b0352142c93892db009606a48df802304de0c4c1ee8fd50c324b8c8a88fd8862709bc025850b00a205640a181a9237e4aa4189802308c61fec6428fc707f634d48498f5b100e10c427090b923c249d4784450b8352012c427804b04de46fc0d482910046118c7ea850b07f6203c3f0947d0f4d06a602581a900a23f5c91b81a7242132ee1ee9210990b32eca258d36835309140258c87237e4aa431682a11fae42f491b8c8507ba415492e857d210e06a485d919708823e92843c6750cfe1b2ca2d50558d92181ca2290ba990b012c7eb923706260a8413782910046118c960905505e20bb47d28c85089205640855055848a321c8df90bb15f634dc2ca94169faf0c4c13782450c5a3f5c1ee92189faf008c30c91d90b423f5a0e1c1c326010ffe0ac815f25820ffa829c13102323d0a826d25d269e43dc33b874a9fb7185c8a84fd58c2e008ca6891d89f8f185c3fd91d89e474b0463a4eb19d62282a77ec30f02624daa758c437193531ce9608c729a3b1f6460e47a7a84a3f62189c31300961e9c68e84151a3f533c342cc87237e121c962927118f2103c15086852175347613787a70626012c427802308c64134a6b47a78626012c3168c830f4e09bc8df8d1d084243041f4850b16f5347602591bf0626008c43c815f219e142ca164cff89c2046421a4c83882a1074640c62f1a3e34742438c7901be33fa3d3c31300961e9c427d0c128a6108406c90ce8f4f0c4c30b802304de505c8a894d289ff0d249dc431389fe1e9c025884f0626012c26291bf1905213e26292a9190113fe3d3804b255246fc262824523c220841378c6b1dfa1c14011846307d6185ca3190b51096213c3c3880b09fe4bd272fc5a1220d1e9ea0d87a69907419c20b90549903418420b90508f4f))))) (q (q (q (ReplayFast.packedGroup 6 0x221c0278c67088610dc1488911083e118c01182cf18be1fec03785850066197461280c7031e1c6430785e10d1a12ec292810d00861e7c3cd87e10f562a6c04482f51ec5244623180231982311c021879f0f361f844058c2124be2442633c463004649542ca8c5d07f5317e22184370522118c01182cf0ff6161432e9279021604ec8f584ab07f2317640788110fc21e84021812b1537244476047fb888a110c21b87fb0e2e192429585af0c0e12ec54d877a977f09ac5df8c13977a304a5dfcbbf21de111421b9271110e48ec2104bbfa4e2221c6298c5d177e0a0401980dd21de122c9388fd927fe134c01e8441230e1114221843700a22ef4231802305ba0ecc1f1817b00f2007486581c8977f2ef40028f9d18ba00cc06e90ef091649c47ec93ff09a600f42209187088a110c21b846d00a2221c5de8463004646fc16e83b307c605ec03c801d037e072440788110fc21e84021810d177e042467d8f9283930fec1fc8595095619245e484a90e261c348e981c90d252efe03c810d177e0424324925b0b2a181c1fd877910161574414849298bb49c44438c4318a709142104c47990a3b02622c2f527e9310e6298032984b110c21b84630046165432183fb0cba30923fdc445086e118c011810d0282010c38b879b0ff61922609c005182600147ce4c1380d2419256dc51f027d221e13590c9110e2ef401b8a89237e08548d592a921822ef4231802307d601440ac8adb1826310c2184c1382b2118c01183eb1892311c65c8c69182632ca56dc05102b24aa48df8adb086234a463e8d311826317a621cc49188a32dc6588c1318cd2b6e63d8c5d1a5e304c693488784d63aa45de888715130b345744887910e3aa48648fd900d243045de91bf1f363d8c14884630046032440788110fc21e84021812b1223307476648879d520a4486490c1177a118c01191bf007a221c10a82cd05a2310c4888adb0316064c54480430f3e461c9bc87e1195a30746874887a37e118c5de90c121923aa414880231fb2221c23180231f4e010c3cd94911f853bde7c98f611d8b34740644ea984d63b1403490c921822ef4754821508c63e6c6248f629d8b43248608bbd1d5208547e184631892418a754d0c91fb23496629803a98873d846928c429d4b1c5c32e4c138c3a52da5decc13082a43042318023237e3a942f1841d1d520a44a678fc3177a3e248338c37183a3bbc08f8bc69d533a9420e85e324e2533a752cc13082a43042318023237e506c3179271186e0a4444380691f35221e77a8f8f1f9241ec443811f008642fc60e418f86be16140c7429f8ada0a7a725c56f20d51a2e33f868a9a3f110c21b91eb233a14a2679c28d05a9063e0c786e30d5e148a640cfa700861e7c3f09067183a3f0a629c05105ba314605d8c1586ae0382609c415182610548648c149833105c6794c17821604fa60ac4151901304e2f1841d1a3d260609881251c9521de25a807b014920d602192c106ca1e7c3cb80490fc242e4078c0ed01e2002412bc43304ad2066024920a8f1b04640988f548c7704640928f1a8c430134942461fa632042229ecefb18d6420a114c02b2479013611a8229066900be026802f0c75013674d802f809a38fc01744a1a1ce488224ac05f00b63b12026c02f09fa20d402683c7092a1284635805f20bd128602f8bbc892b017c77743c7850a30e2026c4fd005e0914231802307d64f3c235804d04d6017c09580431f861e7c3cd87e110160fec2ca81c12522419c31185cf0c92410c381802b13023a943c2404d89fa11ac9e7802f048a20d4231802307d6013402f8ed3078e070425080430f3e1e6c3f0880b25220fec77b85950c461924381917d026a1252250c46b00460fac08681191d7213b424a85af0c8614ac25d84a10d1204249d89102892b13b4235918f0a7a01bca5180331dda037c0158d350f1a183c40c94b0878f4f3c7698c5118a6013412284630046090c16c83c70b2a16a42d783fb239e203c40887e10f42010c08681191d724f347ea920f1ded0f1e23582430c960b6416f871707a20f1a026d3cf00be21da017c835005e013217bc2f51459013623180231c5a0bdc40887a104d6013217bd25f1d2d00be41a84fd0046118c609859507f620443d0880f0fc21f3c017826b291100be2d785a90b2a11ac9e78245005e118c01182bb182a305c60c826b1c4e473c021810d03b607040ee837b06760bdc12b82510c3e1884148820105b2089432187d10a561e5424a84ba9827421c9e7826b048a118c0118e2d1d52304c2ae8e8922f604ac23880430f32209c2494c1384d6118c0118e891cb245ec09582f500861e6c40583f90956304c38187190e2e53141838ea11c76159409a8a2e9d5311ac231802309ce15e432e87030e323aa4a628521097638ec03f853c9d53118c01184e70af219742928703026a531471d4ea589da04d4037853c987308e42d88ecb0ce121fe18e8c38906b20d443f863a9cbb017c02d8f8e90ff20d443f8e3f80be016c7c44c3b8c96193492682df05b2189446e90990c1d30e618d82b89303118c01194c51e8120d6135909318723a9423180231d1e01a472780db0262010c3cf87970f361f3c85c880b07f212ac78a8e3f0066085411b8e5d130207040378834987309ac8498e8f216a30ec61c84630046036c09c8531036a) (ReplayFast.packedGroup 6 0x3802044d1bf000a43bc7028291005230743ec87dd0b2a202c00283f909562fd423590ef2192107c1228c3b179246fc01e808923d2192429186250b0a4264a3242b5890e0ad40e083ff08421454299807d230114ce152846b18420dac65a85328a2b0014028816d02d2145410a94931806301443d45158842349215ac3ff088a0914443848b09da11ac00291bf084e0a4402787d90b2a14cc32481070e2e147c15a8def1b2e38146ff8c9f1c0d109e1228c4287ff00141ff8dad232e050c8778291000a1454213842908ae35f46ca8d6322ce1e668e492208a2b46fc00290ef0522465c28a8799189f38040648c47901e1f8460e8e048f33139c8778245000a46fc01e90c9083e0a44235813b0fb2165461d8bc9188e192438b8798988f00a423586150c7e488429592eb0fb914561528291000a46fc0bd80bb189e14525dec47308e2385228ad1bf000a0a4428a8def188e1f64239859d1c3514566c285151779313e1f582450076107c4108d7f0382381430e921d09c237fa623c3eb188e16743ec4c479c2635ac6ce8e1b00e6043c7194c39805235ec6c28d731b12360c6be85672829304ea498e0095f70bfc01d47d980520fec3ec8afa977f04446ce4887854a01441d982dc87ff00142458def08ae46fc23683eb07fe221a5decc1d1b11221e6b28e051afe32446ff43ff910e0ffa57dc1c1183a435417a8d6e910f04446cb453d88ae37ba1ffcd730242355a044c7110e3218fc9954005811200148f08c3718a6221a002cbbd000a0ffc57d826b0a792bee13580891d620ffc5de8005237e422c5de800507fe118c0118f4f02320d9464592c100860024148879700a242e4a6443ff8112221c1ff8c371223314c8f04683886e244492a46518cf645321ffc08907fe221c2108c2b007a321c1f792c524e20a84a1380328a2f145c32843ff84d602241e38245190e510406f80d915b60a84345836b0d060ffc8cb4683848a2b6c15080d9190e2ef42318023007a1104221918721762bec34086830b2a072c1fd801d102202043d094cd19a10ffe06f824515b60f1c1ff4adb80a2069c16e4acb87ba15f40de4a9b823204c475e49118c920b3c0da8adb03750ffe1508291048a321c5de8463004646fc0af8159009e0ffc75d80430f3e1e6c3f0880b07f616545e491e9183a32ba044c089182512769ff92e4812f08dc3fd8c39012e476a044c26b011208dc5df87fb23b6221c1428c39012f0a8424e4089812e02245df8291110e46fc2108c371221025e04b848b232e05bc985824501122efc15282a1177a118c01191bf007a2b2c01980dd188e0b7c9db8a9b027a36044538043230e1e6c19a880b251a2f22623c089177e118c01180690916465c0b782a5052231cc791931295970a444884097848a02245df82a505420a448df8acb188e4ffc01980dd0d160dac04b8fab05be05ec9db91970e2e2f12623d1bf177e0a4448880889597118c01183eb00d2049483380430f3e1f8468b8c1d1dfa3f4204bc03d08d63eac0bd91970882110c8c383350d022f240e58643215e025c295491180d2118c0118c80811309ac44380891856314a2a5c44124aa2f1435985b90d021634a3d8334831f33a4470864a81132efc04482850a96063c3fdc2851fae476c15282a11fb24ffc06e85b117920cd20c7ccc1028212e40c7454b81124f3c8ed8bbf0542221c142849d88424b1443c80bb000d063e24e8a0881130224245919702de2efc1508291110e2ef42318023237e00f40c78fd9122204ec62e846b09ce0fe425585250a96108420983ef1a6e176a0c7c08909164c2c5df82a505222ef48df818f1222325c64c87c6831f221c20f80890916465c0b78bbf054a2ef48df803d0ff600cc54d8c47194646fc15282a109164c2c01e8bbd232e05bc3fd803301ba1a2c54d874509ce2b2c0c78c25a7da1542565c03301ba46fc01e855d184a2b2a623c48b2616324c64a87c6959746fc6318aca984b11ac321851f1e112b2e2359197054a2ef42318023007a4bf41fd859517921924989844b230d2a6e273846b08c615dc75247fb89ce11ac1488463004604ec62e83fb07f216542558bc91876149429585770f3318fc38887191e12114c18c91bc8a2b1f640644089a37e2ef44438bbf01123f645658291122210847cd8515237e2ef41488f9b232e244423582a505421e64276933502f643b406184128f330fbc8cb8bbd08c6008c8df803d08a618942ed84130186445c0bd92cb021a010c3cd880b01923d8a28ac8870842465c23591bf08c62ef45df829115360a94150803d0f32113427684eb02f61d2c18f8327195243b432485150e2e1fea3ccc3ef08d6118c0118453031e189431f855d0bb6104c06192510a560434021879b0f32202c41380c917863da254dcef71f1d02265df808927fe00cc06e82a505421a2c8df836b153601e46108c9719320962610c443009e042a54dc03d02f6465c2209187066a32246538d1918c91276a378ec6811302248cb849d05be3144019449d8112465c8df8bbd177e0a44488846b054a118c01e82cf006602ec0bd80e109da0c8418c835f093a16140c7865d07e6112c321927c893b11ac23180230e2e1dec3a586890cee1a1c31384bb24fa127429547fb9f423e7c6278f98831f11ac23184530c7e1972044d1bf177a2efc14882a50542)) (q (ReplayFast.packedGroup 6 0x365c0cf80051bfd067e30b83eb25d220941888d7e811300b407992d30882476c06e80d7007a4b72016d1bf01120934016819e849b10548608037185609141268fc908323efa126c417083a3f02016c02d01e6476c06c90cf046e321c0028c23021e2fd45fc927e821f08dc8ed82a115b503ce04482b4805b00146f780051aca0014044804f1bee03cc126802d021e122c98580271b5a38048ed82371fb6038412d835705bd043e0138dff1b2e38049d092e8805b0a941488089000a0914a518033005a014c6cb8d7f021e04ec8628365147d00b62f1802708e60fac15d8dff17e62fdc6cb8de125d2209c4158825105a137c404930510b600b49c683fb09ba47743d986a50b2e14fc39585c70f2a1cb43e8831704420cdc9ec8a84849b109c126447788ae1432218c61b082e107482e43ff89164c2a126d27100a210848e54089811208c68df819f800a3812044c089011a03ce02780051c05025e014944a811b00a4a2c4089800a37bc0278005082e378424392710522105420b8de11c06103ca1285bf10ba1eca027c005007a0224643804f012e504c8f08be117be0904117808c81df165492a4097812e013c0448005109e36b204bc54b009f02240278c37122246aa046c431033e4a8a027c1cd0112321c954800507d646fc0278215048208bc61582451f5a025c0468d6f1bf230246038e151c3636240398457086242ec8bf80c909c20b4440381c1036a42e43f29493021a0934079408d811207340278097000a14f40464097848a08bc1208c8702b2465c02882cd08ee49545e282f100fa1acc19a86810b71023602782451856001404492a91f5a14cc40383eb07fe18746bf87e51bfd013e044804f232e05640a190ef0542321c9548005237e023404b82311ade37e46048c071c2a386c6c4807318e2115c5de90bb09c203247078807101642e441480ef10a604345658e208463023404b804f21de0a44002853d0461025e2858088811b00148df8e05000a14f48df808925521314410804f21de0a848cb8c87000a0fac04b841523ae184406f808c812f46fc04492a9098a2084027919702b243bc1508291190e00141f58097011a090c12d861d038248746ff84e11afd02360ac815f25460964600808d17a111de2228443086e321c0ac810b265a32d437a864887ff3eb41f58ddf1bea37cc6be861d08ee201c064425997b22f5c19a404f890e013c611423184ca1452027c0892552001402782a100a2484456d82d9028605640d581a323ae096c20a8d7f1aca00a46388dff1bfa13843e1404f890e02246438005009e10548eb8611217630645f7404f800a46fc04b804f1c09025e5ea8bf1179209940e0845707fd013e0448443000a025c29e804e812f321c0ac944101be036485d868b05e24cb2027c08908da4aa400283eb009e2f445ff8bd7011b01cc08a8e32809f022464390bb011a013c118408d8112111401480510d060a442ca83fb101e1f841328c1c8113023404b8c37011243bc148800507d646fc3fd8237048209146db8be117be36a46d58db304b20c2430e85c108ae35d49888db08ff7023404b808921de00149ff87fb1825221e1f984390896193c5e0864c8a970f1c15a41c9a2ee0322044c08904b6025c0e48fd9046e152a3e4c59d2811152e7ec822f048200f422091870a960a947c380508393025c044825b048a072416c4097811a001404b8dac811b0994044c089011a43bc3e48c37110e3f642108a88910f43bc15282910f92001412293ff0ff6304c61084571872221c2ca8bc917ea1f1a61cd0ef054a46fc6048c070f8d308687782a517e22fbc3e34c13a1de0a945f08bdf0f8d221e01492f71839023604487c9039202323e4cc37000a10548648fac839300f42209187000a0a84152819f17f212720cfc441230e08dc1208245059a152a046c03d011211048c3848b088a110c21b846d186e00148df80511826091491d808d00664ffc44382dd018e0374269946d02f60f0c336801d1c0a06fc3d38143033e07240148dac833f1e9c1f5880d0f92203c3f088070c3a50ec3c3836102120434610819f1bdd30866cd84d91b31067e9cf819e982702247ec8237000a14f46d68215000a0ff60e08c12811b01442458441086e022400291bf007a09149e793ff110e05eca36808d1f560ee400e84ab06c216540df83fd184238121fec3f707fa115c0148daa984350d44074c03883a3802044c089082a300c245930b2301300e0448415237e300c8779197054243243178c79081a103c05d928a9807022420a8487219218ba3ecc2f503b918bea67841d0c5d145668e85328113025c04443ff85ea165486a4089800a02248df83ff21de0a446d68c471aca497c6fe43ff800a02243d3848b07fe14523d3c45708be37c228acd8d1ab636bc8ff8db087ff46fc0028e0501121f64299880f0fc21e9c00280890916121c3ec91bf03823814236851507fe30e23ecd1bf000a122c7028445088610dc2368245110e300c0288291184235fc0a08107105e19242ca87d898430fac0e0861d243a136c2708e08980709140278c4287ff07046ff861d07d6138441187e328e502260448097878e0a148608421012e49c2044c08908ae00146f74089800a02246d642b5800a36b2044c3ff09da00148df82b521de465c148816f02d2022462745338192) (ReplayFast.packedGroup 6 0x1a3433c84b698cb1a6c89c4aafa69e0b72542cabb158a2abc542853b22792b066328abf0bca2b02632c5f30bda2ea2631cc631ece16747bf4c638b32166c7af4c3b8d0e16ea280d0c5076e14022c8c20f0b22072a610d0c506d601e427b8c3a983f05840b3930c983b0ecc1f04b25a32e0a1c92a4113a356478480792a6811701cc013811301164f0202cc2ad00b12bde1a788e095e3082460e4aed85d60d3c19a4a8f876606ac0bf4a8d87260e0459249c5938a4462545ca8b15da2a342a08af695172bc45458537151d2bc629c853b15e12cae1b9838d070a2caa424cc211092307c5ba4c218e4e3082604c46b1811317e22d92b898bb116ca31422d845a4442216c4590859314e0d1945098a3060c9cf4c4d8ada3132566c45f1599313e12e93e4824f16b40934c4b80f24bba5eac6a917a9013e011804e8a7f117429f4c4782ce510a622c4892709310e14286709883117c90140c181824b4261fc2311a1530ee01f92ca8cb711f432d4c3980f24bbc04f4c3782b2500493d4c338b7e130439a92330912486a554cb2300922aa22eac23f294514562d48514824f071c2ea8126985f0a4433548518432117c4284c2b888a19222c7c1230561070e0e1858f261930a61d883bd037530864248c21183f1d5c60f4c218e9e2dca60fc75d177530761de8c3098373f847ff84ad1db51a461938691099d3066168835528fd2be69cd85990b3a36d2572caf915ca17ac57e4c1388be443a604c7172541301e67a9354980332d43244bff881e507401b4bfb82ba4dca5fbc57b24012fce1b282990fe60e625f4c20f0b2217725f0c25d17f52f7e002802e97b702f420592d10bba083c00e4bd986b21ab43bb86e297af06cc9db83e507620b625eac33d010a0be224fc27704fa3ec204fc4b900f247c401f81c30b1e43f424f809f01ae0cd498681c503f2007435c91bc893f12e403c8469a1fa4aac25b849f08d1070e33a81c297a3046451ac12b1c45280653e8a790eaa298a1c5ca01071628d45148373145528d61c2837914692b6e56d8a2e979702ec8cb4bc1978242142af9068978f3fcc6e0805f1cd12f062b0856520bd2b9e84490610ad6420256dc379072228ea093c6250b25048e87783bd232d047e08f8c411b39047e0918e0b023e3c0a091c123024e35aa55bc46b0e2e4d02544c4a5018202023f1c6af0dc51f1655782c3156d05563e287e302a908c65fa805f186600141188a4b864a0c8c7d282b10e5711048774231800a2fd4035872b0462292c0118457091a43bc148826b258231b240cd0b910320a62525ca4b197a01ac5f44a4b800a2fa402f8c28923312248e14911850a08e42d881fc909f0864428482d8c4611ac99e47fb81b612ea3f2c0db21790bbe17782eb0b624bfa3ecc53b0cbd1f36002800084630bb417882308f8f139c295472b8e5601b40358bda8f870bb417587b392821e9e1b889548f33190c2dd473987120ddc594472b8e721cac031805f17b51ce60028cca8e5b1f340eb4683a1aa203c3f086828e57307c0348bca8d070df49af4681882e13f230dc1c1004a1f62308c285046e3f5a2e3c46b2569165e154848d0c4619a22c7c67d0d2212da2a5ca4b06fa28d2004c02308c609ac0218c8b0f2e0024a3b453f88ce118c80f453d88d64a6c38c864a8a2b16bc60d450d8f021df436e87390669142e2c785da89bf41c42b1907689a716bc9ce44c584ca4882245c4430a5511b623187a688d30dac08442f7900e4a3213dc45926f6209c216421f8b3a3112079c1c101e5024604883f8821f0d44a4640e788b64ce442680e681e701cc1b287850fba0932073c46501cd03be1a4821e800b09ec079800519b603bc8ed8c87021e42ea152c5e3084103be077827b800a3372129c4e1234649d4214879881df03bc8df8005205d03be0778005007a094c8c3844121de2fa41488cab0042099c60e87e10f3e0bac1788cd7185e010c034810d21ae323a129c2eb000a00f46558c4b230e0bd44a0423182b2465c221810a81df03bc11880f2848304640cf4231846230dc64391e123c621ec120926b04f508c6245930b06120c6c3e3419f80424aba077c0ef000a3b92077c4d305ee03cc077823108ba067a118c2f7033e03cc9548005046249c4028814302b2406c7998267234508c6079823104a621e421084de84a70a449548005028605641338025054a468c79b40ef800a373c30e80ef24e2405a077d2a9004a0704133812b04a611a464382910542488485d87dd0f9a49a4019831f042a30ac16692a303b603bc825425380861e7c3f08253052249c402890470286056423642f789a608c40798401084213149c080051ba2142c02882f71dc9142e2e08401190e46fc15090bb0bbe00ec166826715cd0bde0798c8702be21ec01d81a105fe04ac17b44df990e30fa26ec61d03825062262c2310989134e0028fbc898b0014815446da3463cfa213c61d27aa307218bc90703a6246215ac0bd09a50a9679d8c1d02262f1a126c1c1287508c60798c8704620a8485d94408463091456d803281e700140798dd0833f00146e840f381e6001480e40f3800a01a47bc4089809e357c0128da6809f008400f8ed0805b04ac17a940500850016118800517ea2fe4079802d23b6037400292d3061211b40448def000a00b40799413039a09340278df71c06))) (q (q (ReplayFast.packedGroup 6 0x2d561f7862f11752d4e2d8861296031c845728a7b15d31c24383903295cb1c8481b90411956377255fcde90cd52aae1fa8a5495470d44860911a94eb01246a74a4f86ca28de0a289d8800f178c9fc80068c3f3604084861f140f110c8f449ab949e28dc1c08a0692b7175c3118485043a19aa491ca79270e27e248fc3b31639234e06d8d80906f44fc491895b06fe234a343c4a90e021a4a10ec6cb076a320a103c351060619d4175866d07b207146444007923e1a1c003820706a20b640f381f3134e26a49dd821d0fa3069c9ec421d800e1a1c103891f05b207cc1a881e7134e26a49dd8303040e0bf433d80070d0e20dc48f82d903e6079c4d385f50dfa26ac0ff81cd0576257c5d481b319222afc1a4821d170e2e4c5518b970fa244544b749ab8d9a081c2f1835119060f440708957812a526c9dd83ef0bb9247e41b868702020b3c49086fd0d7626dc48f85ed16aa2c041bf8a74923f27e4559837f155520de343883712421bf435d89b7123d24861d886cd0422320a48fc837059e04045828a7906fe2d6241bc007040e04041a88ae5135620dc35d8303012a247c4ab8959258d247e1a88101040e001c57289ab106e1aec181809515d2247c49092c6963b187c0bb4afd87660f4456a8d8095d32b94125837f144926ae003820703ce07cc4d389ab14de4eec003810116a645041c18bb091af06b446b483796a62c741258afc8d0f08dc1034007840e08dc003414f906e2ba45be4007829e081c00381e70e4a4eec34347258e4a26d2343c68717530d440704b57969e39140348e76969f016c8ae4aad9b22373c0318d42800f081c2ca81f7038a1a1c55693b7065a001a572c09b21452b060a092e702752ac66c381111b3d2ab62ca82eb07b21b3437e4a9b95362ab46ab811d1acd2ab608a90a6953704ac54d4a9986a20bac1818675217607144444687835a069c1e8814f0b2a081c08083510dfa1b3464181c50d0e1104221898b003a041c494c3030cf60202343c2070b2a1bf41e886cd1906084416c828504b6069c65481c50bea10544af81ad07ba06cc0a785e306a2036c64b83032282043c33d86770cf21d142ec899b081602048fd868713ba280481c9091211e323c78346878d0e24a427e8987826204ac773492981ce38342cc8dd281cf04bc6b78d6301ce35b2343d0e31ae2384470f8c8f1bb9053e2ca820712be0d44009843f089e24a445081f7050a0b3c37e86cd0d0e0c0c8a086770a5625cc0d983d107ba053c6418c970e8a26ec8718e108d0f1b344948451089e10fc22382070bc6257c1a882eb05fa036c4b985250a561dd49db871d06521a1c88f85da840f03ac10348a1919e17cc450420786a2446c33c867505fe026c48293f319d2178c080820719060ecc1d883d115ca096c54c898715822ab45a7837f14d52ab65ab85ed1562092c5564b5796a6092c58e4a9986a2446c33c82ff01364fcc67485e3130e063c0188a9916072dec5d485eb17552a66631883715d229340c28a9895d317c45d94ae586a2446c33c93f319d20bfc2f18b5705a600c4574898715ca20dc2f88b0296af0bfc1a8911b0cf24fcc67485e30dfa261e2ee83ef0b224eea103c2ff06a233a49f9809505d6446c33a8679130e081c4c586fc94ef29dc2f489fa948b28ec520875514892b065608381072e27bc2f98a4095832b041bf89fd0be629fa560cb570bd22ad230fc61f0205283e5388a3d0702283a4c5c20f2775261e194887b0dfa006c1f785e30422325c2ec47258be623fa080c351075e0404651911a8dfb2b0484e8baa8543018c6fa4101854244ec1a883af06d61a2c65383df195a308486280fd0cee0c0c4cd81ff05d619fc02686fd0d0e4af441781010e4a257c9dd8213088210e4295866b19260d441ef844105d6257c33585d9130e0bac02682bb11aa262c4c285091bfa3e5c034905e930f0f7c0268603006d0a861a883af06d61a2c0ff867706060bac65383df0cfe013437e8687257a20bc6568c2102020aec9db87252276257c16782a103ee4eec0bf84410872193c29585b50bc630943bb88d5130e262e4c5890118ca270a4c3ccaf130e248428480411bf932be34b913911fd235645188bf11aa23443509138995b328c4db4cab85061c2c50a4c9d993a2f740948bfc993b04c40928c9c994f069c0d68c21994e0ebc61091c5218930862218449087630824efc3af06d527764ee89df14b6150453449df8a7614e452f49dd93be277429b89e899530a840284ca786a20ebc1818ca38cee0daa64fcc9f274601ac9c84c9f9b763f7c02f8e62992f084c44285d71845324e2f185d89923102c2154c8f8e1604bc2568a5899130d4418186bb11111c960e28724990b4b1c6744c8185d621ea5f9c4d90abe2fca63ec0db242931ee92f880b105210b263cc63f0e412fce096845d003e105c256936895ef1b7c87586ab0c911fd62468055006a00dc0918bcb27d11cb60f68af6840f081c00e46f783820d945f9839905821cb43fa45a98dee1d0a187c3eb08be0c3a15bc023198909be10482b683bf00f424690d8829b10f49984147828e3c4c0a68e3a83b3076494e87130b5e192a0ecc64d0c9e16bc2d4826e8007077c00181d898e74e4c85b825098db0d9479e458d8b1a072a634cb3906e22daa61dc0291cbd2c8633b8c3a954f2c840248aa698cf) (ReplayFast.packedGroup 6 0xa065e08ae68427069c48f420f8e9e29a2077c35101de446c33a874712be33a448293f3012a1bcc0738057095e105400382bb02020bac10983dd07b207fc0028031123e051c3078921041e235414093bb08a219220a3c00508222f7c0a344ff890a51c2109c66d06a203bc88d867b12be24143798057095e1054003821309fe0114454878d100a0f4401888c929464ed445585850f8e161a464d03f17be3872402c8050e8d22ae4ee85551c2e00bc81c48a98e8e0ed4402c0db276d1e3653d874f14f913fe10984af0cda0d44077911b0cf219ec33a8ce9120a4fcc3798057082a001c175878d043a320c1e880050062081c27f94a3286628042c293b50912447c226855a8f1b19b41948ca9276e06cc27f8a630c1b1d6c53d44ff9d0200bc6aa421386a203bc88d867527e61d1c379805711a2233c27f8a2500ae1bcc07793f30cda27942578049020229040738415000e0d9410944ff812a0b3c1d8878c8427001469d8bdf1c6d051e4ed8d9c81df051c0e68747012a1bcc02b80070576257c07580ef03d607c400e88a3117e084c34d892109fe080c46440ef828e07343a386f301ce015c2578007057604044af860d006220141d888a901de28744f6869b069244dc11340ef915603bc503869914a522ae12589ee915327ac50480ef13fd201612c8c831152201463b460d81d6073404a82bb05a60b3c0f3801d042722ac45180ef117d051e3a382fd095e0d4417581470d924fe4303860d0dc6180c1ec81c504b20b3c10941478202015c07386f30e8e036c0a348a984b2320c1358bf8828f290446880eb012a0d44002891f277627940f381c5028e284c1258a2507620ae4622820c8e8f039c1a883030cf6020435d86b10cea12bc379914105fe015c00382bb12be0bac01880e107a22a6485d81e703fe2354075801c8de7039c2c9c1ad1151039e08080e7012a026c56a81a7000a247a073c35101ce0382150c11f1cba0a82103c0051a9e2f7c73e411f9c9e39746ce40e786a20c0c35d86b10cee19ec33a82ff00ae12bc20a810105d606cc1e881a7035a0f74a50804d26aa1d1c223868f04b62774500908f1c2e3c1c635903880af001c080835105d6043402b80e70de6164c17f8303040e13dc08f86750d760f4402684468b271bcc086810115aa3eac0d385928f1b0d44640820d05b11bce00380e7170e06cc31d80db170d18ee086810f153516ae09281191e1913de1a88a36888f2b54081928505fd09660e281f681cf091408684af02020d4407386bb19d207ac30385b1060613dc196867f0d9616ac22387230ef219b49db8ad504b218ec025878c8c7704c466f425986620cb45fe811d04b1111e1a8824501ce33a40f586bb060613dc2d58095088e04344af92c70c3f10e422485248b570cb4223810d12be06cc9db93bb0eea327421c84490a5513de1a8824501ce1aec1818ce90b5607ac02b8447021a257c17584f7239e4eec21c91bd0a4a14ac3878bd68c2718ec55844f786a2091407386bb0606025402b810d02020d4417582d90762036c30f40e780ae0bac5e480e70c1e4fcc0fb9289038a0f62073cb9300af043427b81b300ae036c08740578202001c2578415059e13dc1e881a707ba293c12d810d2942041c56a93550886113487982ff00ae19ac142861301ce04bc6a58e0f1c1238443948aa881cf359c0738d708c2700bc4c344f7821a04041a884f70876184c084809501c1184e6c084f70872111c235835101c24eec0f3828c89ef04344af84f70c263604295844909ee184c1698447021a001c4af835105d6149c27380e1277602545c381e7190a2f249f9858512e6183a309c10d12be48a42c9c35101c20434080835105d6025464e861289ef043408083510d6e23848a08285012a164c7d5810909ee1c8a2c9c10d06a223840f388d3050a07cc8a086b705a6111c003895f05d62e1c6c08bc90a4a053422486f3239e1c742c9897393160f62469d141088e1dd49dd866d276e110422493ed076a156c2c24447821a12bc003810112be0d4401e8011088e00fc21f844f11a645d452c81b3123e25cc5c3852b0d6e23848c6877503e60a149db85850c1e1c741da855b0d12324252cc03f089e10fc4af810d0a4a360406d803f1535234e0868101106e257c257844f087e00fc8a088d30eea00c45eb48d3821a14944694a4f81b62a6a503c20109fd03be10080ef06921a6c89b49db9a9e293c6c2461395aa04240d38a07123d144e21e8512895f001c080895f15461a5435b86b10d76430417f80830136276c27d8fab0a4e06cc3098a79149a29545368a7b07ea12bc8a2886b0da61d343a793b7076a29f251cca0914720e0452c46138a4e06cc5c382450c252aae555839707062b5a555cb0706fe2d6a069c54101a529d657c8dd693b72a8c86082ff013619d4175936514ea430417f809b012a2a8c35d86b10d6e19d4003810112be0bac4ed83d3172d276e9db8aab05a6184c9db83b515fa28044ed903e9557192c57e8b0113562aac5074a75954619d417581b3172e0f4c2c349db800a247c56a8b87172e0ec453a89da972f21ec01b4a75955629b251bc10f0366038250dc0db0605276e0028a1b13b62f7c53a44119e7a3df473e8c6d146d1036208840d090a16da5c9c92105b12e1e5c38bbf1b092e1e08c81251e312df636486cb0ef1)) (q (ReplayFast.packedGroup 6 0xf843a681a703fe040446b8a63041e29e428186c10da621d40a8834913f105462978a3f13c61e4c29c815114ba445c0818f4a841f1c0c46b874d0306140c53c86d3039720ec2b9414f829203bc1a8800701d60ca41ef81ad034e06cc1f0810112be29ec3b48a5514f228fc4f18a6314fa1a6c29d83aa82930d4400380eb06520f7c087c6b1143503be2f193f9021e0d4400380eb06520f7c0d681a70366257c077892100a205240a6c0db2281052622385270396053c4f689fd13aa27c428180491d2d043e1a8800701d60ca41ef86bb143503ae0a485e327f205240a685930822043c00380eb0bc60d44124803103e2078c10782130be22344467801c8427231c4d3801c841f22e445d801c829f17cc5388a2113c2294c2818049029d072e52b8a7f144a184c4fd8503029f0b0473540ef81de29dc53740ef81de27d42f289f681df17b42f98a6a81d705240a68593021e072c1a880eb0d76083c67440eb821e05342c981491246178c1a883a101d6446c33c85dd07de03ba075c10f029a164c0a483a10bea248c2f182130766072c10e835101d60c0c27b86790bb61774242840b0cd611342ad80e103660f54140844681d703ac0a485e3029a1044109832d03960874080895f029d0e8645089a6829f0bf417586872936006c5f485b717b6102455f40eb829205342c9810f0396001c1a886b711c2450434c820f029e111c087814d0b2605241a888e12282072c35b820f029e03ac1d0414f8bc6078c018814f01d6255a1d0c1cb0426043c0a684110b26052435b835111c245040038699041e17d449185e307660874080949b00a2255c06d801b113a2f6c53685550be62a12107c5e303e2248c886858b0bb6256c8974149829a164c087895f06a2052435b83a10916083a283ca510d362992245ca550d3629e21d0c7730dc5083e00381490d3205342c9810f04260ecc19681cb043a0404175820f0742462c1a888e10d6e257c28380510a2608fca518a630d4a122c21e855508561a2434684a3107e14942f087230b62183a283c5071f06175428946a5831a27641d589e88743001c0a483a122811a660d9877507c90e8606d83e4841f043c0a6859314f105260a68593021e084c1d9821d0202257c1a88837260e05241d0820f147a27845398a5314de298429d88d70755083e1d08149029a164c087821307660874080895f0d32225452288051156083c53246998d321a9452b4895874208740a48007112a036c3bc83e4900b20145414895829a164c4af81490a4e20dc12d810f04260d4406382f301c20f5444a4805900a299c1d58a7e912b3d447038eff210a01cc00f92b3240d141e29782b513b90e860a48351106e05342c9810f04260ecc196821d000e04044af82eb0d624fcc18181e703da1b8c8c593f92946141c15a89dd0741141e19688950d0d0e8629383a11f463824033900a87431a1c28388c2829320dc0a68593021e084c1d981cb043a001c08081b307ca1d343bb8a2306a24c1c53683a114f61a7c53c8a3f13c629f40a4891f13f1052617286c104020d2448b886922de1fb43da93490292054414a8f0a923f07b41434837829a164c08781cb000e040441b8595123e24a43258973142218c41358dc892e7290c1258a14925304040e5810f029a164c48f82bf12510eae3aa83aa9253043c0a68593142120de0a68593021e04045078101029a164c41b8213065a08744af83510d760c0c67481eb0d0d247e50c8a27070227fa46bc69b0d4229fa46ac3490402088a469c3492635227652089e50c26063444e48ab8eb61d44540487d9c9239a40368e88900b299c4f3853b1505184e4f280491449053610983b302020d440a6844d0c25053610983b302020d440a6843b0c27235c08345138a26184c03080651f1d184e747806d1c9d05361a888d70299144e7b98e6f00c63fe2245cf8d1ee2019472643ab8da621f41d5444794ca29842f989f2829b040410983b3020e0d4456a83030d761ac44af84ed2282043c10e80070c9203840d983d514020a2c5078a39088e2b941fa80311355043e10983b302020d44086810f0366053456a80e0829f053c581414d86a2257c003821d0396043c0d983e50eea04346c08513029a19ac3099265260e11ac327414d886e122a087c10d04260ecc0e5821d000e04044af810f07ca201456a8d810a4e05348f587170cd6184e145861304da22ac469909b1aee049478548d39b12049478e48ab84da044408c8d8f21363682454cc511f2d1a1e17e809505d64eeca4d844908964fb434348059752043e10983b30396001c08080db021d1d1e3a387c7233e20140328ef0900b467c08a80651e851f1e76e81151e591d1e3a3919f00ca04bc08e8eb48e8f04bc08e8eb8821f0434087863b020e110c94086f3026204bc6b246f39bfa1bcc02e812b1db91bce0958e2e895f3b740958dc2887b10dc21d855684270d4400383df190619d450d41cb86a2001c1d883df034e051e15792c3056103be1a882ff22364eec33c81ca81cf09ac9604057834e0ecc0bd40078e8e12bc077843d087210fc21b83512776001c88d803103ce071410e82d90762248433280050571001e3a382fd02021bcc073841106a203bc21b84af05d619d48f482130d6210fc21c93bb190a015c20a80070062036c2c8860f028d10461a880951251) (q (ReplayFast.packedGroup 6 0x1f261f787c9143a38748348457142628548048c23046e36e40648a190b4e387a3e4ca1d20d2284c50a900907de008c5108c23000a232410a823700be115c7598e870f923982510ca1d20d2284c50a85f5201246fc27e8a1b8882112c9c183f307de308c924912b1435286650a9009143200146aa4a19900e204c1f78ded1822287470e9069142628542fa9009089611042c5852d1c4216fc3348c232492286250ed069143a178c50a9009142600bc7034a1d942a00148044a1b8cd22866166888693eb112433b89f4942b285470346f786ca070437b82cb0586075c14c87ca942b01ac8344a1387de40c420b90568da71a6c36944db822a117c01384da941f1acc2da465d88c61972504d1ed0032036ca099298916f22dc4a5838312e10d2e06b924083cf079c00e40b181620d2c8a186d68ac7314482f856320c1043e6f88d99021e01b40028dc2940f2da41618b188a97152c1b88389148527fe13f8fd293fb04ac0cf49fb807e13b42e349ed93da32d24fbc5792225130e2b584c293eb11ac3448711244d27c617893b293df02aca2b80a293db16c470049eb8e7a4c5a178c2f100fe4f124f3c31d06064f220abc15722c1214e238885293b73c142b28f00825304ac8ad8ee68243276c09281290242359a4f2c95f221a19924d9cb0516121d5457943438b6e49640fc40cb8686032c1e749a7a7e6029a4bcc5b9050a16d22f8c9a712f217c44d9482387d6115c4114817a2e2455a23cc479102d253e1ad894e93c31bbc35587650e39045e09581171b85276e6608d59025e3662391c6f50e4527668f3801723e1275e01f944693ab400c0028e9a938b40140028e9c868f0d5c1d887c7066a02f42ad4223868e088c3f48bd493570d64371499f831a012472340e181c20cac1f1498b86aa0b4c1f04987835a46ea4b9c35505a60f7a3c7c6af1009072e0e586d6819b4d343c780cc92df0d341f040d581aa001a4b1c6cd04220cd24afc665042219aa4adcbe90bba0fcc00e466f8c46199202bc0bb00ad169e014861904d245422d2c5a50cde169a41cc02903b507fe01485c8829f07fc0a788391b69255e28a81de929f08243e3492997422e8c3ae8b6892473024269918e9243057ca05491f84321f22470c31f063605fa28ac4e9089e110c28a48d787be46ec4b148d5869a0d540fc46378c3209a431b48d387122502467d40d0071144638687132379136e03984db095a497c403880d21721eb486e851086d3275c1b48a028b9316740ed454f8a9e4d0a102c2050cb21722463c3b302fd22ee20e9150917313cc08248ab883e00e23a2c76d0e8922868b68e42913b2274540875914c922763ab876114d1128621484a10f9522562ca9264910718f4070483b8c3209b47c24837a6f2465a418c6230b0224642c3481f93f20b2c52444b1816216142bf818309f612c228ec51d268d034e34d80d310621b5a402c3590dc11fb61ac87770fc51f5e1de922e8f8f0ef4a1e47938d5e5032186cbd522520c32379c541075a034c3da881f11051b0635893fa81eb03d41b443058d620d4c18246a58b52451c327424d84ca0932346c47508e6354a343c519096d1a0e30e8479104519e613681c10b42186423090db0d0630ea31dc2671891184e1188cd68c1b105c63d45f5846233e22f9c7cb03ad176e0d591968b9708c46834593846233ba2c5c02b22b115be34b88d50e9e1f5c43a89168a130bac17890d68a0708c466344f78ad615bc7bb44af8cd21d1212ccdfd00d6417a0a4c259029112560318d408917298c3068a7888a311446ac84951c4911462288d3900c6358a228c49500d238aa215c70123790eae21c864f0b750ea674a8d5500d239421d0c3a11b5e09746e143a184c2099c7db425984b232340358c94822f045c6bb42e587660ec402842b59ee63fe40348dc684c73694729805b1eb9096603380691991087622893de842700bc5ab420f80d239120ffc263138905467d68dd6829f09844e2414d845609620a4cbdd17ca01b45f8410f9b3237c40318d4a82032f1c777806b1ac903be6b38ef100d63b72075c06900d6017c721400786a2001c075832907be03bc06d822b05fd03be1a8800701d60ca41ef814d06a2001c075832907be043c1a8800701d60ca41ef81ad0366257c29380ef07c21d340d38183020205240a8820f169a2d7c54a8ab50a0a234c0a7886910e6445441e896f0ae615d429781fe841f04045ac80ef02022acc1a8800701d60ca41ef81b30202083c5a5414f829e038c06d87c6841f0404003835101d60ca41f083df0306069c2848a930e9a234c4348873222a20f44b785750ae614bc7ff8351000e03ac19483df034e04040ffc06516920ad443c8e9682a303bc1c182e502920d4400380eb06520f843a683df034e06cc0ff8151174e2af44d08aa1133e1b0434d83490752083c4c58b9f0bda245c4348871108e1fb43ea80b51722084c88d81cd0445084e33d86bb08562e6c20085ca841f0d241a882ff0606073435d8b9b0be6253c43887d5044505460778149000e0d44075832907be036c080800706a203ac19483df034e06b40d9895f0a4e18ec28281070886465c379414f9e5a2b54257414992be2e24077810112be0e0c5a340ef86a2001c075832907be06b44af8a5506a2001c075832907be06b40d9895f029e1c0c293814901de) (ReplayFast.packedGroup 6 0xc641ab834d237a0be63e4824d089200641f291690356041405189f515362332124c7b7042a04a4124893d0ebd092618588dd02520c2c18e87b7042a190c5e482490c5a112c21c83f3002a11041f7860f093e178498b83b128fe25bc18c833706ae469c4a089a907e2074c35385a5108a20743c8886b05f2020c36c89850d6a12f236cc0850db2226a24fc7b7042a190c5e4830b0252112c21c83f3002a110400c83b50dde25bc1f08a3706320d5c8d39239014e26a44a08899130a074c24f4a3987de308a49ec01b281d0c2e51c8968844f0d9479a4221844e0c2c1104317862e073c0e8893c947b04a47f049c3836600ca4d0c7c90eba0ddc4f692bd12b11b8637089c30ec2268251cc1290f920f2c7f04a37803616c40fc4a258d0e2612504c95906e2250a343c6b50d0d27b64e3875313851fe62258439088219a430086488f6f23fc2a4823f02520a1c22584390c9a16c43afc39f12391d6e3ad89648dc31d743af899c8a930924815431d863a4412257c549099909262f1824902520fcc1f789af2256177418e83290dc21c943db83e112d109265048a250ff2178c4f68a09144a1ecc2df8129135226d44b483550492336c51b42498f92112c21c84410c9e26e40f7874f196a09244df8329041212ba4f6c44b08824e0c4f64a378c86247435991bd18321bd4513c92f049625523d9c7b3136928962f186e106b225a2504c5e3089610e457b8a08943717a447f4a098f6e1fe62f289b48f6f26d41e185e30f920fc4368875706de26a44df86430d961bbc4438cdb278917de36585ed8dde46f224fc0851da10e7e24f8dbb04e2369a1cdc6ad0b7104a609485f70bea0fcc2258439002a11044f6839f0c9a49f432482850bda0e6c4d485e50bd226d43db88fe873727b42fa839a8bdb04a42fb83f307de17644d7439f889610e43e481290bee1fe4327888713da0fc49e2839f0bd927b61f783f30bb233546728b7919d517b609487c90bee1fe444389ed089610e432787110bd927b600d886113cb449c0fa45ed8f9204a42fb87f9123a112c21c864f0dea221c1f783f30bb226d44d789bf12aa1d5c3aa89691332092c49783b105a2341447f934b0bda27b451288cc8ff30fbc1f985d912f2190c356836f0ff20b4c179892f0e7e233e4da89af0f6717b447f473fa07a0a7473e45f782521f24225844107de4e0c3d985f719c6233c50489e5073e0dbc1da873e941304a43d985f719c61104225938308720fcc00a864d24fa49cc1cd8648919f04a43d985f719c6110422593830f9210e41f9801507de0c742ee86690cca1fe41cf91a70c9a49cc1cdc39b1fa51fe622584390c9e0b3c1b747b3889610e457b46e1889610e48a786e10d5a19222fbc4410bee16fc2258665257a479433489b512aa17b447f82cd22a624741b989688bef04a42fb473f94360f8a2fbc3f307de26d44d7912b11fe17dc371c42112f50e7e225843907e6005422091a70dde2392128c05f1ce904a63e4844b089211040948321065a1b24365938319d626fc4da87290eaa1d5c670899912d246540d583e2825304a46e78129089610e491d87c904a20e7c37182cf05a60bcc4978d430092018c4768d91034e00ca371c9b906de25a49f988d289ef17fc01b439f8252094422584392476369c2fa83f3002a11048d3864307371f244d4839b12d20e7c4da8757137e1bbc95e91310f650e7e9f986ab128246f41cec6f50f4d0e6e169890511fe074c4a042518bea112c21c923b07e2193432791550dea24744aa837306f225a448289408253112c21c923b02523eec22584392476017c0028e5482531f240948441087217d41f9844b002a09448d3839b0b0e26621cdc4f7203e15c47bd4251825217d4225843907e219242d7915504a21f24122839b06de181c467439b848a00cc1ab80e084a31f2422483f108820fbc1228251049a16141b78033276a4edc336873f0ab50dbe4dc89b50eba25a2179c441059e43ba128c60723061b8a126c251133104a62fa844b087211241f8801905e619242d79155049a091401980db09760dbc1cc8109025223321ccc4490032068460b436f889210e445e89f484a326e43ad89b4849b09340868131025609445048ee684a328244fa424d86c209f412687f30ff2439c3cf819f08524f8a126c7c9257a289c1b0827d004211041cd83990e120bd4126825113ea3b8c09a845d218a010c64383b70f3e38a498b87e1241e3baa128c1391199093613e80210896110429f804303821e7c3f0824d04a230bc81a42f384fa008422084390bea0fcc2258015234e14fc51280430f3e1fe43f087032476112400c82f306c21bd495e882f06de0e7412683b726ee04cc17a93171dd50bce13e80210a7e2894021879d21ba1e7c3fc85f5146e233438187c9003204fc17989410f4e0e6c1b28f351e72130c25580db014d0bce38187c905e644c49f9839f0dde26fc3ab89b4946f112400c93770216055c0ad81a124d1289e4df8753137128962248019021a04c408c93771e71288e95e91a49443112422093ed0ab5287601980490cda23b250cc20b0bc11f263e48a19075328741d48005201201b40358da2943b017c0318da294331f246fd8f9500ce016c80480050751285617a90d2942724d41be894a9193019472447c98f92377450a90090f920014740805f2051)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33411184490872093419b81b10a5606c400c81b3014a11240d5810515361b0446c88af21520df4459424d819a088c1268323076a0ebc17189610d620df44a3424d849a03341ac83e0849b088c4df83d1019a0d6412693570e890936066844b087211041f7824d059e19a42fe8649019a093416986d90519093612680cd25121c92126c0cd06b2088c224801927e6093495e8381035a068c08587e3089210e400c83828703088c06693f3049a4af41c04383814e148c09f424d924a0e4c4a340cd8fda1f2412680cd0362152485488cd070625521c0c381114e0e0c4854381872e0e0445943e781ca012451a8d3a84471f24393822301990dbe0528a9a85c7112c224832d075e10aa111c0af0f920d4c1b78337130a4a2417189450d5243e45ec85e3135a0fd4111897c85c71f241b78337130a1a841a980af21f22f642f1824912f6088e87f86030f9226e436186eb128226a447f89af05c6074c2c4820304464fb44c884970f2a210438385a284472504111889886df26e43a8899886a725a419ec33d13710cde1f880190f261abc3f1833706a6035219ec9a12512234a19bc3f10a360cf2124c9a907ea2612094c985010e2502057c7c902520cdc086836f015e0f9c2d58249097640b425789cb0e0a3b9c25c881c895f1f2412484af066e0f9c3a98524896312c44b4424984920dbc35585ab0d920cdc08684490872006469a8319237a1bd408485ed8bda04ac08a8d788bdb3adc08c8d5e8b570f9c1b78337021a00642d540af87ce0dbc19b810d003202bc2d5c0a90f26028a057c0af0bda16ac4b8836f066e043409487c909762ba22f6c36f066e0434094844908721aac37785f70e360c6469a45ab8bda16aa25dc44908720fc429586af097517b61c783368b570cdc1f38525870e25121f3d28906df0cdc1f384af0d4e12bc29285ab06de211417586b70bed16ae25787c90eba12bc19b83e712790dbe2d5836e8a4b12bc3e4833707ce17b419b86a707cf0cdc08680af02521f2400c85250c6212bc43586f507ce3ab405488450f2118c631888588a4b02bc3e483f307e244744ac85250dc225b43ad89708a4b0cdc0868129089210e435a85250e41256619b810d0a9242a249ec37512b91526224801902121524082486b93da1d743ab89ca8b5704a41f38337015e1f2439082eb0d6e17dc00c810d0892042443589750eaa259428c80a501b616ac6c881111af121ae17586b70bee17b63ab837512c10dbe19b810d015e1f2400c886b01521ad449e851906de25943aa8cdb19ba17b44ba493d866e043400c80a911371ad41f884b690d712bc422c7c907e21d5c42286b5097521160948721066e04343e484490872149442283cd070e0dd47618947126215e44e44845821a112400c881d2162041485483751262021c4a6481d931a021c4a34791870e250a353c37512b10f9e35b89c086df1d844cc43378f2212bc19b88cd015e1f241f3836f0ec2147c4cc43e78f2212bc19b88cd0f920f9c28f86a713390f9e3c883e68fdb0dbc3e447b787e6508a3c8c4af066e233409487c90f22147c4f084b08f2312bc94488d313711c9600d89e503f51c764cc86a78ec226d2318c631134a1d5c4ce46318ec21d644e344b1937e1d644cc44af815e25a224fc3f107de12ba198c331123a26a4318902c87cf1f24057836e867b1abc25b433187e61ab42dd424982521c8206ac0a3097502be19880af035606c412480190892041406a90a90032112408288cd11da25540728d791c6e0dfc02e8049123a3c94167892e81ab0cc405781b1036604a41f8801907de035439085790a32133405289852282250435488cd11322644043833d0961035619880af02521f241f381b10872112429587ed019b26d44df874f137102be3e480d5015e1a9c19b80cd133226fc290875113710cde094849f0f91033619880d50346112422080af0d4e155c0d681390d8226644768899130a25044df80850a763ba2057c33101aa06b40d18183066e178c09487c9049a1c8409c8521228223b444c89b5130a2504057833f010a0332353c12913c20d6421c87c908921f8c29183e681ab1c9419881290f9200644cc80d5014602a435387930d6a1c74377879081ab1c94198833700320d3406a923725311e464df875f8eaa26d2392c4490e4a04a421c87210a4a1cae35a83f109751c963e4824d0d8223344dc839512811a9e3e48019014602a40d9879304990cc609486a706611b6600d835924191a9e1f282d305e60cdc2f1854c8bb7112c22085a58762441a09bc13707c6455c1d78cf48a9b00dc20a821315590c36057830c8a9315344e443378a92169417982cf05a604a43e485db066e26e43838dd91cfe017c812433788960fcc22083ef066e26bc2ec866b0dde278438e86b305f1176e2a485a5059e24bc17982d3143a39f22d2c12906630cc448e454987de327c3958c191845127e39083e795d226e219bca1b0f6626a43568804866309b49ed430b935218c44dc42f98e4a26a2094c1290a910ac60d68032849311042ed41298616112c21c82490c9216bc4d5844b0872092432485af0b620c2c51e81290f920fc4126833706620be4158915485f31f2412683e5223606cc17c433186161edc10a81290646270c1f342b1889611041968331270633ac1588295125d0cde18581290642) (ReplayFast.packedGroup 6 0x4b5a0eac2630402112c21c801b0c9207e40ea43ab8b122402150c26314710a3e131828f0d5a00dc01986070b790a3e1318201089610e400d864903f20eac0eac28f054207547dc43ab84c6006c0fc844b08721924100828904c6006c0fc844b0872192415081d51f9601ac6da430588960054220801907de257c4ad8664852723fc165896884c7080414982091372169c13183b112820e541be88cd12aa03d40a342cda25616aa131c5a71372098c350838d12d109e62f185eb0dc5098e13182cd137207bc304424d88820932131c5bb0b4e0b3431689b905260824100844b07e6110414782a107560c141f4860b0cea091c01a894f232e098c1d890bb07bd098e1f9844b0c5a0a3c15083ab0cea03343bd8263077e42ea131c62d051e1a8413c827f04c516ee166862d04020fcc33e85bb051e0a82341c05d17dd169e16685a708960fcc15081f10d760eaa2d3c2cd0c5a08040f6828e859b112c21c86830c92193c166834f260d0b3621c844b0d0626e406682cd0c920c142d346838d060b344dc80cd06ba0d3c2d3c77b257a169a350c90f0712241a341c2930412080434b45a78b4e284a166c2cd0526082410083550d2e08042258439050e193a166c293041208042258439059a07bc327868306aa1a5e3508d508d0710e422582cd03de193c4dc80cd0526082410086a31aa208ec34142cd9372033434b86a3089610e4324829304020b32351c6c90d961dea166c209059a006c0fd8d51069e1a0a34bc44b08721924149820904020d5434b942b0d43000467386828d2f0d5422584390c920a4c104820108824e0c8a98683987e11048cb800122fe3fa49f090248c130a84166c1ed059918064da85ab935e17944d4429385261104225866b0b1e112c220866b137e24bc22090ef040226bc32c85aa8bbb39cc7ba805b1b950c16304830487373ca47fe8e671fee054c31888de8527080422583f308820fbc4dc80cd07361dbc3418669041617743fc820b07e60fbc2ee86050d0a180422090ef125e26a434b820b07e60fbc2ee86050d0a0a4c7f946979cee3a442d0823f1cad1a164cc849112f51a0e497844121de08042d58295053a39a2030c06100ba3652340cdbf00b63db2318c29d052a399a2d5c5ab0bfb3ff42f3ce9300ba37e22d5c5ab1ce601ac6a945ab80ca017c6e5458f87e60fbc50c439b873614c649782c312d10e6e22090ef04022f1a1a0c08501610cfe10493be86770cfc3f3888e81870fc41f780c309a90cc622480190216314c08443158d461a5c4a1430b906e43ba171c2e3032e06644b242e39126067444b424d8b1e0aca109d0ef02464682100c24d07de0fcc10082130bc644ac2258439135e0b8c4da83050c9226a42f385990b3a08dc00284fd1b690c16225843907e60e6c35681ef0a610b8e4dc83ef07e6080410985e3225626bc22584390bca26a411b82e2849b0fbc1f982010426178c895844b087208dc4dc89af049a26d42f289a905c70fa42dc864f0d760b4c166c941071225a2126c3ef07e6080410985e3225626bc4dc823700320e6c4d485e712f600c4329824d05a6269c4b4830511a5093622584390c920cc44dc421384020914225843904261924126820105c6084c4dc89a9059a24bc1f783f322561104225866921de1cfc169896929a207b446942e38426112c21c8649049a0a86185891c849b386400283ef20b640ec34090788427080412289b907e6084c169897912d21aec46942139372112c21c864f123a1edc1c98940823f0a8408f8e8f00d2353a100c033137203341a083dd11fe28e42f1874d089211049f6824d0d921ddc3b685510bea0b8c18a8213134a263c47583ad0a821ed444087d3019a1ddc15d8221039a4fcc49d833b0726089448a8201059e24aa109c21311d90c5605d88c68427063401b84150426264429c8d9a849b26e40668a39062a1de415d88ff0bc60fcc1f789b50d2e44e41008203049a24ba18ad3ed068223fc4dc80cd1472178c3a682bb0ede00144da89bf0b560d2434b89170dd602ec4348871151e45bc3ea852f044a0c5439845ab819a1d344c889b5137e23b434b89170dd60eb42a0868510d1169e1c4837712610d064dc80cd14720b7447f85e30e9a0aec1f983ef0b4e1dec8508969136a26bc1a08697122e080c42f45a7857626e4066874d147223fc2d3876b0d9217d41f983f10db61a4c22584490e02178c4b489bf074e00dc30189af04064d6c0c5819311da03d446645a787e626e40668a390db60fc43be911d0b560fcc4dc80cd14721b6c1f8911d129622dc1be85a7126916ae06686db06ee0e241c789311166169e9f989b723b5168e0318d488b1323cc1c488f68a9f4f1c0bf4549a03e017c73d439b87e60e6a298c64f0b6900b6012802c8a131424298434b80ee0d2a292c25f26a1146e20e85a68a1b119441d44bb87da1a0a257c38d151910461ab87d0817302e420842ab855608b224bc4a30a9d0af61da82bc819b1c0c0664173a3c205ca215d4550a1903ce13280f2872f007ca5b438388fa38ca048c027012100b613e802c8703117c9b443538c22292a004c11900110cf61358d18862f09ac64542238c224922066c223137e0d4c06683b507c6088c4df8353069a25041be92bd12a90b8e22083571a59093685089ae83ab0c5c47e88f303aa23c2066c33d12d2)) (q (ReplayFast.packedGroup 6 0xa2c00a81290f92515406680f50a0614440c686b70e46064448e419586ca3ca20c8c37312a9063648e83851281030e061888f0dae1a6c49b4185874e0e8c4b040a5879e0b2c0524129802a04a409bc71d12d104a63a68015019a1aac3dc84b081eb0b2448e40e5802a25a2070c8eb06da0dc44a840a581ea240a02bd4c320390056066844b089210e41f9801b002a110400c80e100ae04a4195832d06460ebc1d98109026e0f5405780a5050e0a2c32191a7040206dc00381f901b600c411f8a9b16a9029609480e1003211241d7810900ae029406680e50d32061428c8984830b226c00c836f117d03960948137075e0ecc22081230656015c07080a5019a0fc40db800701ca1ad43fd413781c200642248129075e04241da83b308820c6c1948323065a0cac02b80cd07e20fbc1f28775026e14442ab869709aa09b448588a7151624540ca8f1681cb00642248109117e239c054894d12260f9c0728041124e35dc8a982c711f104a602b88d7014a261409491ab019a038400c83ef01b6028c0198905047e1082094c72b0199015e06681290eea0f4c1ee87730ed20384052805712e60bcc0198037082a26640c68e49030a2d3c27e8bdf0c860be20c6c0cd02521dd44cc819503190616224844107de26144df88cd1bd606542a889910a6e366a02bc0cd02521dd42fa83dd0ed203840528449088200641f78199118a260c48a86b50082069c0c88185112e015c47541a787e60fc45ee837f0d261bd44a84199819a04a42fa83dd01c2069c466418d814a038445f8129019a1dd43b48449088200641f78199031a222c44f80579bd615449bb8056834f06540d380411239069e5ee85111b3e09b448e412984021f2409481a70ebe2662094c5f5019a04a435a85f7137d084e35585f6840703341f886868403029406681d587e22892061c09d018504de19683230a220a2a094c0a51309030e35a80c281c3033405283f1130a1ad429084b681870fc429084bc814b030c10a80e1019a02949a28032814b033407091410956006405280ef81ae001a070c4ab003204dc05480e10c3e030c06688cd025226640ca85050402359c77880ef1d92316462d805f13b60f5c1848e2e826f030c06681d5026e08044a080cd010a22640d681410e1e10440428899035a00644ef8ac0826f030c10a81370065075606680c301060754100c3f30e9a1dcc4a089b50d520cec0e681cf03a608044d441d5803212ac0538137835a0d5c33683e3076a28841da83b1065211048cb80e107e60fbc49788ed0bb626fc4cc818d0bc20754630899e81c312ac066844900321dd407081b10a3e084c09e91cd026d038625580cd003203848a08203014a0cac00340e1818608542558019015200cc066877506ae06cc07041cf9282073c48e4213819a06c428f814084172f543f48220840745043ba8019269643840d980a484031acc3cc41d987e60fc446782f90d9a053c3599120829f0fcc1f783050bb1030e22583f308820fbc061874d11fe053c0ec82d10cd2091489541d98bb646d20a7c0cd057a163c100833f125e07640a7820108820a44877858f019a080c48e828b0c8616ac143823f202a3abc032907a84070afc7398dcb0bba33b402480410496238c0d188b28403033416982d1123a33b451341d9937e075632c89ae834f2374066414f819a23744da40c383aa030c47f40f581ea14ec46d40c3819a1f243ba8769089611041aa824501861b34105858f0c0a176c335868507be0d542558441055e465c95181a7034642f466b861f18a9030e10080cd0f921dcc3ba84ab0882006411f8905029e465c9548159034e068c06180a70c3e2a6c45788d11116230434e8340829f08fc3e4820107aa03343b484410896199412283550eea080c4178331029e2f8c225826f089210e41f8844103b219341999193179a182c0c086850735080e11f8245050d080606687c90ed211042258665048a080411f820312e60cb419182058a220a22101c0cd02922f8c288814f829e2472100c4410425075606687c90ee61da41f9844107de0c142ec81d507ba0f4c47f897305a243bc08f82370c02221c50741d5819a1f243b9876907de07541ed83d518460fbc1f983050bb21f2422082010c02080c2fa89bf136a26bc4d486d310d2211c102892f04de0824951800119c9080e06682030b961442101ccd31a1201ac6024201819a0fcc35985b50b7208042888203044b2f346138be500be3322101c441234243ba100c35317c507561f783f3019a1da418285d90ee60fc40ea88cf0c020d5435985b50b721c340a493c506460f7a0eac4410a26048c46b41478342465a07ac52f0a6e030c47d40cd81ea08040ea900504c600cc0668351028d075631680f504023f84000820101ea2f1a0a3c44b08721924983864e81eb098c47f80cd04c60a4c1a68201089610e4163891d260e192414540cd84c608042258441019a0a4c4dc8941072a0df446681470582255407a892e828f098c47f40f5875e4af407a9197028e257c15940cd84c60804066890111e607541ca837d0bd5075613183ab019b0a3c4da82a1051e07542d380cd13720c542f1891710e21f541a48263044a13dc10189ae819b178c3a680cd128a25f434e85ff1362080c89c45eb914623d41d78987006516ee0008dba8b4f098c90945898046) (ReplayFast.packedGroup 6 0x72144c73d0e010a0e39a858084f30ae41978007279109be10a863a84c731347d441d99b2e076402f80051c91093614880e684970a7430e847884934cd49bb4239846e24440778032829b08dc00282850b624c9c16c814d218508861b28368840704ac101421384ca483a105d3cb15f5081600a846b03be1454143933484071674100c27d0b1107660358f6e83ab03ac6c780651a79074e0eb852d00e203420aac1551045073e0eb85e90a59002e00594108397009417a86f6835300a448f41a7894e4f120cec4d90abe0e020ccc15509750646311848d0b2e4e0c2e68190832f099430d418b8316310a0c9c4e7265d064600a8623091a00f4235895724f9063633d84f883171234311891105520a1411c866b05ae1bbc3b49130830b0b9c174878282d7001473c414f8f5648c209bc44d112903d635c8a8681cb01946a440e19e823bbc7449061252e37ba06ec34f03e233a206ac015077e0832069c05f1cc90336104866881970c7c8d740c386420cb41f040b5882e3782052c4d917c1006e230946280330eb42a087b4802b00544b480cd014a00644da80b500361f243ab89bf0bea17da05ac5e307e60fbc33e86b3059a076200cc0a50bc6006c00c80cd231a02be9f38034814b00544b480cd0032006c3e480af136a1d5c4df90b111da02944a083390186261424f8991016a452429789c90f4d030e1018018815f02944a0801b015e006400a80cd066e46344c28899018626a4124897b21fe0a4c47f81d30415030e0668019231a226400d8337130a1aac36480a5128200541f983f1224e0a4c47f85f504161a4c0e681cf0c862c82052c01b0f92006400a80cd05d61adc2fb8969137e1d5c0d489b48037033400c87710036034c35b80f5014a039406583450e9a03741d380e1079e030c06a40f58b7e0fcc2f187b30c0207c42dc40e1900221b407280cb068a033400c874d0daa1a6c0ea40a581a6039406680150149037600c80cd0ece26fa069c019019a1d9c4df80cd0032034c00a8293057611042258767003616fc33280dd0a61034e06980e11281035606a895481c303941d380cb068a006c066874d07de255406a83cf100221b413c92fa81ab064c0c588cd06da23b2069c0e506e22502065c019019a1dc44da401b803203343b889b501ca006406687670e9a0fcc1f789af137e053c1d385e30196250497d886922de034c00d82ed064a25542f086ed1219006e066801912821d9c36680e508960fcc1f884410d261acc1c2891d06e225540c692790cd6163c00d40d381ca0e7406640cb819a00643b3814f0bc603944df83a70d9a0d143a6801507e60fc41f782eb0d6e1a4c37486f50e1e2554065886910ea45bc401872f0186195484c853081971b5434d90fd1309030e1e78375032e23349a288988037006c0fc86cd019a005416e850304090296149872d01e9006607280190bea04da00cc0cb019a0fcc1f887c90e2a1c3c0b587c30bee1a4c00c8521014a112422091930d921b3c27d80c301aa0e1c0698d1a81ab234445788d911820d1434e85370395034e4a385371271030e49d8387118902960c9819d11890066065861f0f9205ac06686cf0d921b2c00c893b130626944c7899d0672034c07040198f921b2c36780d502d6032c27d80cd033a00641a280c310e621d441e88030ae615d42488185132a25dc1d38031014906160ce85370a7225fc477803106da240c0c282cb079d0066224844123261b2c364832d0d9e00644e38993141214dc1b684d126e6328206ac19101aa11242209193003205ac053801505c6032c06687170872326462b8d1b1a4233740dd933308c2050c5fc8c770506468a0c8c0cd01961c3c38a83f307e21f0c34940d582d6032c066871507e2006429080d482d70334065870f0e2a00541f983f105d61a4c190898902d60b8c0c88521037a32620c8c61f027232620b5c44908724d148a541298dde1aac92b40dd84120932065c01512d203742fa81370f9200540cc80cd23821bd44aa812901ba0aec2fa81370f9200540cc80cd23821bd4065819d030a1dfc1ba837103222332065c0cd057617d409b87c9002a1dfc4b28951030a05ac1b8893b0d82020c1ba88c5268a032c44b416b802a259406682e3032623149a28371127503764cc816b019a17d42fb86b7026e1f240cc86ef0ffe11242208019034e03742a9820102824fb40534201889211042a9801527da06ea06ec1a7025217d409b87c9019a0054a2a81990dde1ffc06e81bb01b64af41cc40dd819a17d42fb86b7002a112400c814119ea029c9e380dd0776466492d41a7819a17d42fb86b7026e1f2400a81990dde1ffc00c80a90372084a0b5c0e5033a033409485f50bee1adc09b87c9002a51540cc86ef0ffe00641e0816b0e9646fc0d380a90402084e09088cc8403033437783c10e9646fc00a84490032532c9bb8180834f17d400c81a70342029c9b3813e834f153c0a0416b8782033409485f50bee1adc35981370f920054a2a81990dde1ffc3b281a7040204f40b5816f26ba21ec20a82f90a9a13f46cb4201803206840ae8f90834f006405488cd0242057454d4137802a03342588213026d066600a80cd28aa1442094c015025225a20c6c015019a14c493c89548253005409487c928aa03340c687c30a2106464a093450d82226404180ca831b))) (q (q (ReplayFast.packedGroup 6 0x167450a450588c601742e685cb1f663fe4095859d083216221ebc647057a44c2177c2670fdd095e0e0802c8397192c99a932083231d5c53e416984ba072a038c169032205a411f85b117920bbc038825710fa123402a928321de48dc8cb81230f8e05cc1ab84b9024205041dcc81f0673306c52a425782d208fc03882ef0b622f24a5484b708d23a22102c0051a9105a60b4800500e2081473c422186ca095c5704205a192105400285e3005e35220b4c205007e188c110848d2906014c02a9383232e048c0b4839f06720ee40ec806d00d236ec6e18d5d1b8a105c8ff43b9840a00fc11080550c4612349c18123232e05a419c839f00a6520c1dc8f6d1f663f7c6df8ff51db23fdc133920721be304a1dcc2050442520ca578dee873f11ac27681de844301c42828220864f01ac6a4422180e23a22102c20500e20c9c09e8d8110fa12348779197050e0a440a1839f03b201b40348d771b4a0994110439f850e360409e839f1f663ca47ef8dbf005211b4073439f84be2842193c205073e00f42468349064e0c8c8cb82d302f50e7e03888a1073e01b40ec439fa3a20ee208bc3a11dba370c08b8042840b08140388623073e0f5c6a4862307ae0f3e0358bc6873f0f3c09f8a9b0aa20e7c1438a108aa30f3c54d813f050e284425c83a104d617746b243cf840a01c41e785059a9211a60358e6887ef3bc47a191a320d508160388623040a3a241ebc03d091a465c9c182c712424782102c205153604fc1438a1104d61412102c071040a154473b420580e20ee42b9846b0c46118c143826b0c9a1654102858887732fbc1a48d46840b01c420094b919f233f410242a988d604d427685750c91027e06d8f15026648540ad809e80e301c40688191878e08e499340d18bb20642038c5f700be374415486070bee018c02f806508ae105c0ec802b08f601c406d8f1508d248542a684ab0772050c1eb859524220fdc14887a480e336b40ec8457082e08c4015847b0bc60fb401485db1aca07046fe925f100e204c3c1840700e2497c40787cf095a0704014826505ea04bc0eb80d10121176e12291df08d604d427683cd279a005c5fc91ed048a176c93f42a98bee0aa430f439d804a0e7230fc05f1ba10e760e0836504ca0514039839c855317dc303806303b209148f085f700be0aa409f8a9b0972359402f8dfd0bbb12b452a42a98c0e17dc03181d900be08c4311846b0c3e0aa46bf862b1b590aa612291df09120aa49c1801323da00cc06c85dc8c5701cc013802b008a0fb40e087850f7e45ec08a916a8c3f017c6b2460980ca2f1a303c5f70bb301942ec460580ba36aa234c0790266091406d8f1523be11a2113c26b203e3eec29f8f35044e04c40cf88190f2d18065a78dce8bef40740c885f71bdd17fe1d18d7c8bef01142f5c5e3283600ba2eed0bb0bb73f54442406180c21a022ecc045178d1746022805d178d173602e827d1f65155e23185568b97358c02e8ed883233fcc02e8dee831706440c545c9895a38aa2dcc48909e64c5c95e924e8b6b13b40868fa707723eac6258cb506d516ae85d91d687470fb46d58d631a8e00940398365038209941d145a7823a35f22cbc7330ef10ce616383388b1f11ac18386bd0e3214aa250c02904321234877829104ba1724250884e8aeb1c643888f5b26ed15ce09581191d71155e7a092ad1ddd154630983488a9f4a0c1a4454d80f204cc94c434f869e0cc229dc5611bf514e695e931689f301ec03c84f88a6f1bbc3b3871e8a6304f4297c03f00f2007228ec66913460aba0c6c2bd031a1c7a28bcd5d1abe21446ad451584be3fd2289c25d1ab5144612f8e668a0b097c6df450381b64d8227ec005040e105c73e44f782563032277c89d148d134620b8dd082db466c7d5816d06d5064e62383dd28aa064c3fe944d02c21b747ea8c310ba242b225ec2850c46088c11b86750cfe4e0c991871f17890d062358340896f2fd425b44bba7161c4c19944b79a922fe4a5444b19aaa3044a544479880211e224fc45708b2374a23cc41b02a1114e30e9242828f15f4932839b088a051a1e4c1350791112e0028e9688934d3c9914441a2260434284443987820162208c8e91bf9100e3b08b2e87e704e428489f687e339b41698e7287df1c343bd43cf84620d221e6c4ed24550f265fd857902ba4d5406092bd0aa90eee03f810a875b1d0433543ab8c46145c0ef43a78b82092a1d1c02b028a0e763c4843327a1051608a807303820d943c287bf23f104460a28365022203c21cdc71716fa248a1ccc0db236647821b7d3af20310db621d84370e82059c2ad4247a54e091c8f0434f89120d3a1b4c3c1262d0d4e19f8a46869f13c4315828e869312343118191270608121a2c0051cb10d063119262867f0f241e6900881e70094079433b9caa00147d84339a36e127219bc6c50d8e100a199c489057a0cc6244938309de0a3a192c41d24c1092e015824a83cf01bc3c14015802a079a190c01513ad0c5600a851c861300549164305802a1f5a17cc0151ff50bce00a888285db005431e42e9802a4eea173c0151909077e00a81de85c7005495b42d3802a20b2168c015284d0b3600a92c6859700547d242c7802a461a15ec0150de10aa600a933c841b005410642a1802a4342149c01521490a3e00a84528517005484a401d802a) (ReplayFast.packedGroup 6 0x3582069cddf17be405a059c5e31bc22f7c128407580be3a12038c071238e3faa038c0711a8a01946de407180d6034a007c075091a003c0388401000a0b2c0a48421061501d60078071080201d412792db00c101d6127800f00e2047c059826500ea391c6a381250bb239da03ac00f049e01c403a80b304ca180408f84190b3a37bc23185890b6a3c4203ac24f001e01c408f810f010602cc03a8d471cee10641774075801e01d430040b3853236aa03ac00f00e2047c20c846d05de365420c80c9100e204c29685c326e211ec19b802900560fb40c290b9101e1f8413281c10222524c3c1821b093602cc03a829b06c6052c63942ef84fa348c2e6410f88a204840878e571d16351c73b859d05dd043e300846d08320bdc08781d71f890bde92f880f10221f3c3d082f700b636ac2ce819685ef3d844fe8d9480c3018443e42999cae016c7b0424f801e0764110c0690b45085e153873707a62aba007c00f042e093c2469483059652a48778cd918ea2fc41488220849f085c7448299049e174214cc2171bdd09c62b0820389b2080a12bcd7d03bb0d940ee42118af6084210bc00f0462085c022848d000a520ca5490ef052212dc035845d197e038c6374253a2ee214a10bc217049e0f3a10bc253042e003a129cbc7049f003c038840125b50846244862312321cd4337821118520aba10bc065096d080e25680270701077612f811d085e52b43f941d784ce17320e9cf352042094c7714169882e106c23c806b1fcd013e22b8f31040635da007c00f091a43bc148948303ae01c420081dd049e074c8fb8573009e14142ed825702d2085c7dd41d39b9e37d46d581d30941093e7ef8dbf1e520886011821788c6039a0eec1d7001e12348cb814326a6520c8628071080247dc143848d21de0a440ee806b08f2085c1108da71aea115c6388027022a0d9412f8daf14060a6423582f70755089e22b884e844301ac23c8271038208842f6811508ae4be46c2422184e201ac0e081691af2361422b931c842f357c6b58d5b0a26115ca4e41dd83ba013c22e82170256089c4fe82210f3e10cc3f084c4844f039c78f422188ba09f44338f251e62105c2e642179daa3b3c75a8ee104d6105c0f3c1190b9907766d28dc71b7611e41278d5c83af0014007414f82621732007c071029e003a0e9cfad1b9d073e29f826b044e2f7c82980230b9a20d4790414f880247da071c02301cd024606d8509036a0c141b4926880df0bd44fe802d029e1e6a007c00f00e20fc404884fd083601bc0278e5908ba106c2008267039e27f417a81c10f3e1f3c07181d6839f38a431d80e3842a308a048cd471cee3a3c72b8e2b04d604ac2ec406f9a7e34e41278d42804b11740278bd11cb2099c2e680431c5238dc3cf81c10fc20882007c3f1001e01c4200809103a6017c071802b07da073c09781dd1b5a01c402f802b07da100401282f503ce01bc6e941e7804a167422b8325101e1f3c0cb41dd9fa6382c01282f500df09940e0815500de308c3c182150be5074e01583ed03a604bc0958df11b5637d46e78155004a0bd413281c10b3a01bc48481dc83a700ac1f68ef51da63b8c6b1802908c649bc09881c1100e3bc43c1806f02ab11ac1ca409180e210040aa805f08f2038c0e780911b4e06746d78135084229320cec457004e12b492f880d21ba130c6dc8855033a36c2048c2bb00e2055404880e300be073c23c826505ea37442ce845727e9024603880e300be073c23c802b03060fb47e993971bae009417a82650382079c70584ad24be024440788070f9e204c0e9878283cf01c423c84010739073e23c802b07da356c6b58d5f179e2f4c01482650382167422b930f24de085c10d880f100e1f84409878326e2126c0598075053651aa0aacfc304ca176c200815527020bd4012802b07da073c6e781c10b3a435430d845508da1f2c0f38394839f176c200815527020bd40e081cf0a7e0e7609a84ed0b1e108451641cf85ea0094021802d0f3e1e5c3e78813039d0e5609a83cc82ab37d4811862f17bd003e03883f1001e17b41ce805f08ae105c1ca8d851aae05546ba4395822a356c6b5859d04ca0d940e0949321aa08541ca850116b62b5c3218b50873b15cc2ff400f87460fb4038802b00be11e42ee85f7001e35e46ba824f88ae05562ce82f504ca4fd2007c07100be11e42ee8073001e096c1ce8da708ae009c26d83651b5e11ac92693410b2a442c1fd8953100e0b4c85c916b1b61003e039807100be11e41ce8da7004e136c1b28daf001e36c41698c47218a254a007c02b08f60fb427087bd22d60554127800e873b00ac1f6839c8bef3f4c1ce8d848bbb017c6ab8d5b1ad6357c2ce802904ca0d9422b83fb101e201c3f090b9295a012407843a3805601c41f685db0bba095c1d1826b0bed095e6be8f211e6a167423182568bef00ac1f683a30bee106423185890c0f16747e145f7873a3eea2eecfd3073a3d1a2edcef51da63b8c6b1826b0bb310642e6c59d0aeb118c2c445059fa63bd40b48f4687e31954038850507e2352432a80710a0a15441f8cc9f082e115c02f806b1cde394c937881110161e84414859d08ae09f4120819f056e38d40868e6b007e13b41f88c0910a640222a8c0651b8114160388c9f080247dc6f7802308c614147478e671cae38ac10c841904e2)) (q (ReplayFast.packedGroup 6 0xa1432580ad131208d494240cf850a16cc0f8913505bd02b6124864a810b06740a0812127ba121431193830bea00941428127039a08dc0fa81d703fa005c2d98d11020a23840bf84b9015a02ec08b85810dca141c52889cd145e0214067419d807e121431193830bea00941428079133608dc0eb820f05f60672107c485004a0a1411b81d70a5e00fc03c899b0c464e0c2fa820f0401075e15381d6841f009411b81270bea12143119383050a07f42d98d1103b602748ed4201a35a4f1c8d841e787862cac56941db80f230e405441d7a62e0ed416b41d3854e4c5c1da82da839f12140e782a706d1073e6189190830b01e401f82fd1a224ddc166864a83030a7c131414ba57a0c041b541498c4621948bc4117a30a157c454405b9a224ad2027c4c10a8500960a4805b00ce013c08b80248293013c6f74113800a3f7a02dc1490226009401e924b00b505260278fc30226173c0278025022e0524236818104e6052c7c782190382524c20a90e88297173c2469483232e050c83192a904e606141fb814b109d061610c81852356105431d418584e616743f78eb9023607046954181891a37d46ca8df109421674a419197082a35f40a191ab159a358a0a4c025009e373c7bb8021091a520c8778f350a7e093208bc0051fe5044e0278025000a003c7f58ddf19de044c1a48117009e003c7df8025038211ac0ef84d7073e3cfc82480051fd609cc24691970286405c231931d10ce10548d58eec8227013c0078fbf004a00147f58ddf00424114089811780ce3e02089c467091a520c877824d1e7d016e01e92c5000a123402d404f809e009402a806b1b59016e089919680ab00147da404f829201a40a4806b03020524012805b00aa00147b792c50b9e08c4002848d007a465c0899003000a02cc010845d0b3a0324027880f10221f3c3d08185022d044e2e384970225045e00283a1022e20e410a91e0830b008422e811b255d013e22e80c9101e1f3c2ce8021000a099c0ed804f042a478475a418182920154012806b00421174002848d21de0934792414980b600946e885cf028a300c1138e00828b00146e0411388d6188c73891a7050e4d0202dc00f004a016c0a481d880b701541188025000a003c0a2805b08ae0604035848d232e050c95480051fe23c9c66191a302263b5a0c0c00f004a015402d8457255208c40028bed1bca36f46bd81810692091c6f18d61016a11da0c0cde71f5a213a02dc0051b9a01ac7ee4055804a014c0c2805b004a0e7c118818100aa01b42e79483000a0ad202ac02908ae1674192880d21ba01b4002805500d2370a02ac0690ada10749629483000a12346e28c130a2e14bc02a9197024612742c8858d23a616041ae8b9d1731060602d81810049061602d8025000a01b40348dba8303003c0a4c06d000a01a46de405b804a520c0ec402580b64ff40128f8900b7016c2e78025030a27ec0a48181039e01a401184571c82393c789832510221e841204185830a01a40e7c1491a91061602d818108ae05242e78025030906769ff8334830b390469e8e4f00520c9440887a11302067a0c0c149004a083c6a1414980c605220b0cdb10192384a0a7c4f3087a4af46034149804a017c6cb414584ce09746de412587ca16141a940e1801e01c2069c57120ad016e012800f01a63a0c6ef805b1f01034e0ec80d300d23512069c06303b102ce20e9002812340247fa87a31fed011e836907d0f4641ca012c025008e4fdc6f7407580ba3a22023c02500ea02cc4fd85f50122053c0238def08c6008c2b9826b00861e5c85c80e0808f3eec73b8dcf1e6a3b8c044902104d64e3c8d184e103a61094023814481670094744802500ea173c0598def0a7e0494069805d1ff1034e069805d1f65034e2ce827d01a6052c13e859d00ba0adc7fa412580ea173c0128c9f016737bc80e906304d602cc30380d2816702cc8d58415039d034e82f87ef1ddd0096092807501a627ec2e78161004a4e6464f841d00d6052472981e71c6900960b0812500ea034c4fd82310b9e024474d93ab004905866a481258c1201d411880d3029e173c02f861f024a38020a7c4850c460b4c62380110026053c06c81612481053e8f6938310f612647ea8c96824b01d42e78c030462034c04889fb024a36b422b80290b3a0c94407880b0f9e20a40a7885322f504961a0857d0e2e0f740928781063e1ab4372414f832e35c2092c3410afa1c5c1ee82170f02060435685bd242d024624286232706036c09c91e123da08bc94c8011002e01dc0484111825a09c2069c0d300ea049402f811108ba173c74d814f083a396c71e859d023208020a7c1310b9e3a6c20e81d71cb1052e20a91aa8293099c13b8e52824b01d4069811100be11a42e78e9b1d2e02cc20e812504ce3962092cc6b029e389a088c0d3021f017c73c40d381a615446a440d39ba201d42e780d304ca36b2069c49f021e127c06991ab23c2105410a83fd1b59034e0698fd31b5e35d46ad841d09b5043e05980d31fa636bc6ad841d025e0672069ce011aca107410f40b381b647b42a64075801e01c400780750bc6432420a80d3219210540594075801e01d47df8ddf2092405c231859d038200b477685030c5e09ba03ac00f021e003c03a410f9b9a379c6d48457083a16740e08265261e435410a82f50a06) (q (ReplayFast.packedGroup 6 0x87c1c4837d1681087e5938377165907565878b1b06fa2c2a0e5c13d007e492c03c84850c464e0c09390fd0296072a04ec077027a00fc92584850c464e0c0128079133614bc100809d00fa00cc11d91d300c30184075c1d501d601b424a421982624e0ca5e81e386ce052a0e5d4bd19ea1ad49c440158c92192c21f8014830b02ec597817386f22d0a071cf492052038c6fd417181762b441b88ad681770e141b98b28808f37d40239022810b021404ac739167a0dc45ad408596e217945b74077890a188c9c18025024e021417582fd00ee268c09892df02e201e403d80950d261cf433583b1036a360405d803503da102c99a855b0b0227748bd4171804a021417584850c464e0c03b813125be0bf4093824f022e478405dcd810175045e0f181ed003a10fc32640bba7f2061205bc1b7036a1dd429b81ca80ef021401284850c464e0c03b91e1017501de17582fd03c64c340f680d7016e193421f80770612092205dc085004a0bac05d93f905f61214311938327fe0cd408f85d70df902ee012808505d60bec2428623270602ec00b8077066a4b5498691f2817700f4012808505f60bac2428623270600744cd817103c605ca042c4850c4601f405d831b0262086405d8623090a04c403e808500b2018205dc025090a188c9c18117045608ec82a80bb0385045ea2281f9002e071405191f125750216242862300fa021418d8131022e086606d81b5041f0f54a3f83b5262d072ea3f866a822f121404280250396045c32581fb002e52fc051821f0062103208bc485004a01f40428623026201640e581e10a5e360408b80312322086488b820f0e8243dc33586ab07620edc08f8c9f0a961074516421991960072107c4850c46004488b87410cd60ec4107934f075213bc2488a4c841f161c2a3877b0c8e4ad208bc4850c46268c04180ab13de00d45db86950d6a102c324843b03ae160408b8a5b0916299405889cc83af121409887410435072e311813100b200940fc8033297e4fac87e814b15aa36040c2c17f023d04c61e083bd0cd503369c1898b07b6462c85580cc823b04c408e8e10826304c408c8f5682ef152c5158a3306ee28a2042c025046212143119383010a4c3405dc0772786035c17080c4810b08c42428623270600940fc8017038a02ec8f8808481770b848f883348143414c2d38df080fb009425e807d090a188c9c185f5004a0a140938177017604f40a0803f00f2266c0c280a105fa0bec68882e70c96072c0eb8c31250e1a4c38685831bde3e242b1826b15e5061601280bb027a00fc0a08079133605dc2428623270617d4142818505260862067cdf10a7637ca05dc177019e02ea0bbc48501f9033e0bb8025050a083c067864a841f26248a084b2817705dc090807d090a188c9c185f5004a0a1409381850b6608dc4f381f5002e073c1078335049a02ec05e841309720b64331824f218a089c2c089dd20c1093e6888104849b476c012420f804a08dc43141cf804a062611b9324830b0094142823703f905de24280fd004a01f42428623270617d41428127041e05dc0e7818505f63c4486282cd21ea22c44528373116a43843b4818912be02120e7c025050a17d424286232706083c05189d927924aea0bbc025050a17d424286232706083c03e9273015a34cc21f8f11000a05c44cd801d02f205dc05d81cf06de18d41708415262a078c0bf8df517be408a03ec025097a01f2124cca50189091e22e849e8483004c0fa422f8e6a15ec3bf421f8d6a32920e9cba517421d5c5b4411d823a362a0bfc9f9292e29e203ec07d27ba17d40128285024e12143118d81027a03f4862817f03a616cc10f82370972089c94a81f522e238c489a803505ae232c1a782cd08762a24a2e821a844f12143119383002e004c1a7843b0c825184a34421f804a074c2d9817f00fa121407e90c5027a360414282271b0204f4862821e844f44d408b8581148e28ec1b98a0c843f045c2c08adb1419074e0bf81d284371214332840b0ab5074e01282850c9608dc765417f80fa009424293dd01fa431409e8d810c464e0c2fa828502fe083c0e9821b046e27641a58171010a3f5400991f28437009414285f5090a188c9c180fd041e2c7417088cb0599074e0bc81d2841f005c03b804d03ea0bec19a8fd523e5074e2fa89d902e2045c2c088c282ff009424280fd00fa04f431193830bea0a149398d33087e05fc4cd801d02e20cd405d82e103c600ca0bfc0770c4105c64cd808481fb009414281d2810b0cd49e1943680fb009425e808509e60b8c2428623270617d40128171028205fc2d9864113e21cec380820f00fa03f43609135087a1dec2c3420f804a02142428623270605c40a084f30bea05fc4f8873b12be00fc149866b050a0b7c1a3803282ff0a14056817f00f905c6012808502e200fc2428623270617d403c899b03ae0b3401285f5090a188c9c1803f010a05c403c899b03ae0a4c093828509e6083c10cc1f5042f080404e803283cf079c56984af16620de45a2420f80f206144f890fd0151075e03c82851a66075a0b8c2a702e216e20ebc59f0395021601284bd010906760ce81d716720e145b541d787260e34596419d959e2bd41c48adc80fb188c9c18285002e01f403f81f503f64f1411a804d1faa27aa042c025033a050404280cf02ff) (ReplayFast.packedGroup 6 0x1e04141877a80b7121467b803f2496016a05ec4c9018902de0c2838a815b1d3c5d2405b807e016a04ec25f178d01fe085815702b64c3202cc093013900562428cf7004a02dc02c807d0c4600540a0813f0396520401f807f0c964cd405e829e80ff02dc0128059002a0504a4086e7090a33dc0e5813f00fa096c03f81ed131200cc01b81ad035e10540568929050247ec20586fd272901fe01281410972121467b81cb17c604fc01f9481024e188c05f822b03c20a2c128851d064203ec07c807f0d7e42ac1448692817f009412d8141027e00fc2428cf70396188c0198037274a06b40d081af082a078c2798281015a2da425c83cb18362e12056c0930265005602c8025002a192c05680b984ba2622056c015004a01f405b84850c4605fc0fd823b002e02b40c2838b05320f9200ac48519ee009402c807d0c4602fc12e81ed13120c0c01980150c9219ec33b80b9002210ec0a58175020e04c40ae82d10d1e13fa05fc025016e016403e84850c4605fc11d8109041e191c07f8a9b030a02fc45688b106e222d205fc647004a0784242828b256a129c0c6808107fe02fc17681b500c103fe01281e1090a33dc311803f05420c84925828b256a4c3407f81d71a020182107c02503c2121467b86230c9210ec8c4821b019b08ec190930d019a04c4083417f890a33dc01280b700b201f4311803303f24e9400981c502ea364c0e5948105a204c410781b90afe22e40bf425d84760d44019410987ca083c4c540cd82961bec1b3895f0d1502f6311813102ba056499f895f22be19aa05bc07d090a00943119383016e03341158031232243a405e810904ba2f8c8c5425d816e121403e8059004a03341ad80312322042405e840f0c460974389870d131216f4117814b222e133c34884a3215604c460b8623090a1c34012814b024e098c54d826e84bb188c324864b17ee10fc88b828a821343a403040cd804a02dc24286232706016403e944502ea0364066918b000e47f2066c07d00b202dc0128175090a188c9c18109027e06bc0d080cd0e261c3414d4109804a1214311938300fa016405b81750396511409381090e2609742de817f953605fc9ca4109a88a1214311938327162fdc08486c1002a1dec88b873709fe42ea084c6230c9210fc242938303965114084821b953606140bb4175824205040ba881f019630520bac4b9067103369c587810efa1b0439b8733274a4cb205bc4850c464e0c02c807d004a0334389870d006600d411d822b097205d40e5851d08160ad405b821b22be1da498b42b58476262424286232706049c09f803f04a2492c99a81fb0d26005c254421b8e26188c05b81bd22be1d9c98b41758c4612140668025006608ec9c1807d02ea1da415b83de82eb0184115823b090a465c93882cb02ea2bc42c084130cc64d3a066c4850c464e0c02c807d004a4e2c324864b087e00cc01a823b0456492c14581e103da086c0e5851d055e0ad40dd81b707aa0334190813e856b188c012823b0456147415782b5036a04fc07c8095812a09665a18b2f06fa2dca101d17b178e080c12c42b58ede454c33542af826243ea10dc02503c20a2c925822b04761214311821b055e0ad44b9876d056f0ec433542b58c464e0c012877d0e6e018498680bf232d0abe3c087790e6e25ca10dc4850c464e0c4188581060a1cd410d429f931207ec00b81e284a300fc311864704a20a2a14dc127090a188ca228d110d26052c1dd4299841e0f82138c4f71ad604bc705417182e236fa137ca49147e0dc45184263890a00fc925825d8c464e0c389870d1a22052c7b2425181f647ba126c56b0aca382402f8ea283c712144cd810b257a052c3358367055d04262428cf70c464f3408493a5261a04c40f181068213121408281091336457c29c41d7890a04c496f4185a57a0c04862417181223f7a0a7cb3b08062cda099cdfb205241c46358ef8822f06dc60e81bc816327cc5338a6514d2111c2b78a1e813b108c04c8a028137024c834409984be4022049d00900ca01ac6aa407b90f2018203bc14f05410166012862300ee02748f080590132045a02cc09d0c46121404d813101b601f418d820f0376478403b813313460094049840b064601640418127039a327c236807b0afe1d041b681d70cd6113c278829106621a5405880e3165e274ca2f8a9681c70f2c5e340b1a012038c032806b096101ee31184850262268c205832327060094093874d0e6e19ac1db807b21ee194c355809516ea2d8c5b98b670de62a5a03ac0751bdd01ee3a6808302e201ec0e1828b030a27445688b0515de1a7405841c392a6259c1b8893e82e30fbc933877a813b1214311809b0262016403e80608127121431183230262049c8d58035006e04f4049803f04320a2c33b9335029633d204dc02500ee188c04e80990136045c019409d804a01f4311809d02e2068e2429383039647848d5822b0a3a102ca1b930d03861f920b8c025090a188c9c1809d039601dc09990c500fa068c8f0948104560abc28e90fb02e1092612482c9057e2c4a124cac705862b7a0b8c249051609340b8837906e62cba0b8c171168509360b88ade8493254c8668967058624b2113c06500d6353a0e5d277295102760128077090a188c9c1813d007e01e4297924b1336080404e81ca843f087c6348b4c843f))))) (q (q (q (ReplayFast.packedGroup 6 0x191c1eb82bd03f248e410081410242049205ec025002a052c2468623001a003c2c993830a9e0aac33880bd10ca038405f86dd02120cd205ec025002a19c4311814b091a4e0c155800d001e164c2d880bd047e00cc084843921de0cd41af943e817b009400a814b001a003c2c9818b02fa212405e417d82960054246866f0c4600340078593270605e630187f48297003c006814b00e1002e232800a82ef1194a0840cda1d603320bac457064903d636780f482b7120c31a4157859652a20a5c14b002a00944888c43047245020a5c00f001a073c038403b835e00ea09fc3e506aa00c408b4079891a188c9c194a907c900d603c8034827710e499f4015801a003c2c9801481f704f407d4133975a2db43ae8baa826307647c04127a7060f6c9524109a32e00f45e5830903c200ca07bc4212202364c01c40e1891a188c9c194a8802b0054006800f01c203dc5f68cc300d633c207bc4210fe9038600a800d01c103be1e58258819f097c1358dbc8023129400840bda09e37b40359008816f06ec0de80f7027d02662bf828103390056012800d25b5004617c84d4801b173c2fa801501320b4c012800d0e2e12144fd910b0e221c64008803d09ce33dc0938693098e4b242908519096a154c05b9171102e26241c5828500c102de3118485013233dc00a800d0e221c6401281270d26131c27382d300224b2428c80ef0aa613fc85d8c1f0065003600a809905a600f4235802522c6018400a846b004a458c04c82d3007a3c3ca40800d042206843fe400d988e15e4235802522c60b4c01e800d07c205f404d40998bea026405e8485004a188c05b85a5014d02de04c848519ee009400a8127016e0d0455b85b303de473c1588c08816f00942428099017a520414c4099817a042401e8061090a33dc00a80b70e32009409387110d2604244fd910b0e2e113c0098011007a02f423586232902003404c864d019e147c28c83990952262426481f9261a268c20585f1026204cc049907c819f444c4c481c28133005438b8025001a27ec88580130c86042c0f88099019e265a04cc099123504ce46583cb12660dec4a441319dc2371c09588ca816f042401e80bd00c200540988025068216cc2be80b68263042401e80bd01360094006896a821752048f092948213121467b8025002a11ac0938623234e47bc080c4eb09d24f1432440d79afe04546b2405b81ae016c08c81151ae1035e06b85731bdd03f66f7901d1d12155c83040d78aca449205ec48519ee009400a89fb08d6049c3118285000a08dc308822324e6458c08080fd156e0b5c0bc85b30e22469c99f858515ee1a4c0088013097e04247ea929501ae02f2084c01303ea479c1a8813b030e232c78981191b45040623584850c460a1493993830b4a2adc2d983e3046a049c18c834d239e09042e340cf8a3e0e2a066c861220207f2062c2bf183501e603c8261019d01f6066807d018a392c7c640ff81b2001c9e490ba815b2e840568ba2816f02dc3c040f996d22bcc1628aba81df04c43a0855a819b060426f8f94818b15a42b08f8a80fb15c462685651f4501ee5318a790ec2292203cc56b0aca0984704405b9b1604ac75f4035806a15842b58ff6806b402c2b28ff4802b121400a80250b6601e403e862300b644d42d280a729020f8401a81ad036616cc05b80c5090a33dc1688109279100d601280a729020f842428cf7039616cc89a8033006a07bc0f284150bea4c34190813f153601ec89d88a5226622b203dc309036e15742bd8c9f0406040202dc01500f201f402d807a816f16f4878803280b7121467b80250b66049c31181cb29020c0c07c80d9016e04fc0d081af007e016c925843b0c8a03bc0188293261a03fc8c840b781f2036401280b703ca00c42fa80c52322007425280cd010102de07c80250b665204181848519ee049c311810b279217d497690bb043202da085c5b3024e121431186450c86016c10d40f9804a52042428cf70b66049c3118033045607942fa810b027e00fc02d83211a220a4c320833505e203e4144410b836a03140988309261901ee03c8025002a01f4090814100f6042c11d81e5018a0bca085c4b9077101ee0a08025090a188c019823b0bea031414980cd1512104c157807a819b07942428cf70b66049c3118d11019904260f486450c86165c2428cf7249600740d392b481ff20fc88b40ef807e4bb40f140c5807e2a6c4654079804a005403c80c501de07c401940c580f2009400a807d090a16cc31185a5014e036ca4089ef18a6068a053c3df2376333a03cc025002a01f403c81f103d600cc8f082e9007a018203cc025002a031407f93c90b66049c242862300f204f406d81090c82042c47282bd21fa0044053410b804a121467b80c50c46049c00a85b301fe4f2403c813d039601f48f081090a3a16fc32091ab082a43c410a80db0b2a08bc386810b002213e495a410b814e12ac9ca8c9f08da17e2084c0c50c46009409380150b6603fc9e48079090a06140f34079890a33dc01f852f00f2492c0f28219042d03fe0f781e923c214c2062c025002a12142d980c513de036c07f81090c82239415e90fd002202a2084c0250c4634340ed80b681ff188c0f486430a5e061407dcd8102ed031601280150b66049c242862313de16f406d80bf0c86190402d80b6817f) (ReplayFast.packedGroup 6 0xe2029c25f0125003e0388007004a029c023800d228e02e4042851f001e146464f800d00a618fc07180a1165e0204247837b00b201f45a1408196da0fd45b14053810a147c040933700a502765a58379166d01c60038025014e011c00691470c8601c40569141013a147c0588a1115a20dec56b40b181620e441bf8b28816328fc1bc8a30813b190c04e89b2815b190c00682b304922f1a012c007014e011c00682b3228e02b4058823b050215fc012865107c20cac1d984cf174a2c6454f8b8f0092150475582951cd902ee4e789e314aa0c3451840b1814e00348a380b10c1e528c0129141291607e2058c0a7001a451c140857f004a45040fc80330b6e06b437e827114c502b600380a7008e003415991470c860a042bf84b9163226cc0628b8480ef001c03b80a7a902066a050c08512ce0c5204cca6316960dec59b409384d6370203ec07d0812519a042c1d3010a1d843ac8bb8810b074c5ba875516e1020699a81fb0716005c082910a80fb442c417832d055101ee1358b0880ef00348a38024808f0a14006818907a208dc0238fc705b1014e1c5851f00a626ca038c711221620bc09a84ed065a27c202ccb6116fe1d5c5c14053829e02ec0b9404d84d63852023c3d100b100e653c875514f90096140857f03a5003e53c81911491001e00680070b6200e423586490b52189422680251886026c11f800f008e183c424831d0bc1011ea4080330fc622f469a4039800e003462182b3047e0a042bf8bc716320b0455d401d8a7e11b41238dce801f107c1e2823f00722d4c06f94290d1d001e00e800f08d6011c0618053009a1e3c0068007013651d42108c9f0c5e01ea029c46b089a0402003c01d008e00340078053063a11aca4083e1065601c401981ad0366001c293852906864424221841280e307bc0f080250c920874285948680a70c74006846b178a192c686864f0b5a4964313804d01ea104a026c523036214aa023d2db050a00745e283d123b633dc07f401d8312026c007846b001a011c424896b0e92496c2d483c10e861a94195864929421a240f781e9003a4784040404781ee0034026400f801e014c03e8077063a0034a1585df00e2026c042809304b6011a049c31d001a50aca3a948107c20ebc1d98aab012626cc0d88a108127144428a8709154d0216006805300fa003c03b809b00e251d40b4842100f501fe3c68a7880ef0c74006942b0bbe0f0c41086d1100a16cc325825b00e2327c236809b1846085403b804782e2011c2f386310b822c7a03bc169049a01fc113807680ff124c415878b103617ec3b185c10e123fbc0328ea680fb003c96d407b96fe2e0c3a78b8080b308dc00a4053801e014c07b8285001a0acc12d848f193e026c424896b0e92496c2d4874306521be42ef828f0c8a01640f686fd00ee0f2c3e282c11625016664f805901de01de808900d0f46371a02cc0850265014e007800d0c96014c92d8c2301ba079a029d1f5019a2124804800d05660922007c00d001e51d487c8053050a0acc02c9481050215fc1f0832b075e0ecc03b81ed03aa02b4049863120fd01de0e6803323c206b400380b1274a040c3a34059801e014c14285ad0b6607bc0f982810afe520401991e107c206b4336832d075e2ae43a38d11020d014e006800f21f22f143258d0d19ee16cc5ff94810afe014c11b941d01ba00c409f83e108260ebc88b8ca500fe3e42029c64b0b6616b40069475021600cc00b81ad0cda03fc12783af07a2014c08e805880a728040508f530aca02b2007c00f0d921b2c4248c3c801f0034007804d050a0acc140857f1252281c804404da1d60094880886103f216dc36f86e7082619ec18f84ce804b10dc615400f8c9616cc007802501ba0262012c6df050215fc49480f92011003e32585ad178a003487a82df01ba003c0f383b705b5005607f8032801f079484b804d05f2104a006c623004a003400a800f0b6218a42c9814b007a1234155938300f201f402980770e260ccc32383ff066a08f412e81fc80ef003c0068015004a16c43148593029601e4029807703161234311807d2706029c39a82ab0f760ffc19a40778e6a00f4311857b02ca210c21e84ba80a701e400a814b001a003c2c98623091a4e0c2a78025031600f431480cf017a04c41f2833f0b0e014c03b813d1b0201ec52380d3209d01de0b7807680f7188c09e8d81140a01ec32386ab069d014e00a8025001a003c2c9814b031602f41f2862300f201f424693830a9e0aac1ff833500a6097486280fa817b052c954807880fb123415683ac80f300540a5800d001e164c311848d2706153c012818b0c5216c403e85a500f202fc3b487130e1a1dd434980bd07be032c1aa834d03fa191c0ef84f5094604f46c0817b13ba414205fc015004a003400785930296062c2d880790c46123403e85a52706153c33880bd07be25cc1ac8581017e052205ec62300f20034007859302961234093807c80f300540a5807d004a00340078593031601e203ec0150296003400785930c4612349c1854f004a16c405e823f00fa04a405fd43f21dd01f600a814b001a003c2c98623091a4e0c2a7802500fa055c2c0866f02f21dfa03ec0bd002a052c006800f0b26188c24693830a9e00940c582ab007a16c411f815700fa04c42c1813b262e0ab4067833f15ba)) (q (ReplayFast.packedGroup 6 0xbd41ab803900fe02ec28c8a6280a337cc7a2800d20ea3fdc231802304ee0464021879f0fc21492027c02d1bfe003c01d804f00a200b4035900080a311ac64d404f805a37fc016800f00d611740278023000a3cbc026c11904d60d94073804305221e7c3cb80510fc242e40a180f0807700b4830800f009a00b400680550076382470a80710fe230dc6b4407182b2105c43c8de48077003c016804d00aa00ec0028070807701ac0ac803b10f200147f88a0b082e110c3f8927b1dbd01c6035900a80ab3754035804e809b00b402690211e8a37cc835800d001241d2026c02d001e003402680551c12013470a829503ba3d3202ac00d001e00b402680051b890136035804f009a0154002900a80ab00240028f2e809b42347ac856b0e120134287404f800a3f9201dc00d000a404a016c02d00761ca43a6800d07960aec14a80710fd62dd418e82bb052a4efc591403b807601646df8059007600343a6800f005a1ca40278fdf00aa008c23183eb1fd611f401e861d04d601dc09a827502b220cca4f801700223b64979812b0086297c4f490590f2d01de135861d1e520654270811903310156231848708d60fac23e803d0c3a09ac02a87970f0e0c4426b8f29051e527c313836b076e49c202ac02308c6010c08c94a4809f00ec007804f000a36fa027c03b009e003c3a6800504d60242027c03b0226003a01dc05508ae00ec0168729001e0034027806b016a214c415885b08fa114a027c2bb0aca11f424390ef0522013c24984151f5d013e243856508fa1ca441588250cb6216c3d885bf074a104c219804e80ab00ec023c06b1ba100ee016800f0e9a003401d805901261ca40e6828704ca2c22020c4171fd900ee01d8145001d00ee007804700760154006800f005a1ca42b2874d00ee520403e804104b6024c3948b7500f602041ba8387071e2d7459f8bbb22161bd40b68988810329f409c8eda80f71ca41f5845d025629f430e8135072e3caa020c46b0d4a2e945848b7500820e3453e851f177501de01687290e9a0034142826b00ee2c22023c00d001e00b4394845d008a1d34023846b0676020403d825b0c3a021c049c7490fd631fa043c0871daa20cc09c8f25023229f2043c9bd02560e5c53e81351e4901ee235807a81030a1403dc6a500f5011e006874d001e00b43948565000a011c7f14077a8ea1fac16d403b805a1594394874d001a15fc01d8ba50786451c9ac8928805b021c016800d00ed01f617283e080ef01ac702402d805a0166002800e805b0034803400f801e00b402c8e8d1fee01746f94071964651d45894059805a003c038872908fa01dc03e86310c3a0164627407d8e9a01f461680071cad01f63028683000d01de0388729005a003c3a685f51b7e001c7d9807708d6099c0068287056618c43528ac880ef003c016874d0bea001c7d98dbf1fbe118c1f5807108fa3fd426c863109b901c6016800f001a17f2016c05b005900ee5d2947516d100b60078bc6804301cc1c1400f801e00846f7402588fe070430e829d04ca00d429a92248043003c0108dd1004a37fc006874d0bea001c7028729048a01c4562802d00763522016c41527de00b201dc02908ae214c41387db10120fec0e8920e805b1054105807d1ac900966e88dff0052115c0298e008043003c3a685f5000e36b2007c03b0bd60094830874d0bea001c0078025001a00ec040808708d60084231872900ee3a3c2ce8baf196a070419e802d1c7238ac09a84ed1f56312c1b54077804a0204043847d0e5201da043c00d20cd021617a89fd2166000a040c74d0bea001c0128fc280774074012c025021e45ec2f1802f082a1d342fa80070aca431c02f824527de082c71682f502562cdc01d8a3080fb0bd459f40258e9a17d4003810f004a017c74c40258046117415d90c700a6017c4ea40218b521d0c8a38c00801f003c0108dcf07d637cc0068df91be213646a3874d0bea001c6d5801d006900860079061001e0084012905e80ef187414e929100b3217432f402584d61e8a010c00f003a1d342fa8007203e00847dd400fa2f6009400e874d0bea001c00685651c0a1ca400780591b5e00a40298e0b0afe2e94038d4750fd6484202cc00d004a381439485650e9a011e384857f1746451c5d2400f801a1d3415d85f5000e00740128e050e52003c6e98d4309b21c2402387490782451c3f58aa6808f26f401a4025a2f6017c3a682bb0bea001c02380250895014e20e825302e900960128344808f007400785490043008413e8666806b12040e0861d053a099490e402584fa1e8a007c33b00be369a003c0470136011c003800f01b600943888719027221dc1128693278a071c29e83990a32444c46a8116804b003c0038047001a451c03b8ced00a6194401282fb0afe0f841d9832b0502133c8bd8ba5153e15045c7402581b6029c20292370afe00348a389bb006a26cc63c8647004a123c14091ab174210245ce9394806b00d404e40538afe003402380070c86029c8a38053136500960c6828e801f01c40038025008e003415981cd001e33b402c91410306146428f81ab0366439405d807d161a2a441f38b2880fb0dec5a38a931622021c0248e2c80b300348a380a7228233b42358053136601644c583b329422f1c07e805b80d6039202cd3a500660e540d6809900b6) (ReplayFast.packedGroup 6 0x378c268804d280e10442ae803d100d010e0018579008e36b40218193219210546e8827f26061c1c703404388b629d46eb81510085011e2f183e91b5a146c00185e31b5a166c27384890af2464c1f98dcd1abe106c02340a583b202946d680a70152432400140a99bae054470d89ff012d029e6d68269082a374404b8e04814b07642f191f70bc60fa40ec92a9014a4eb41528ac316f502966d38db71a7e36a46ad8027275248fc2c540a3851a0f7439a857b089101ce947884d10a5006612585c5053a01cc30b83ed08e60454136843506ca52b427184e504aa212c3ee87df0fb6317c62e88150f82215c34f937101da00648ee40a184264fc40cb409d9bfa157c6ff409b9aca12b46fe403b8c3a0a7401d40999c02146c6d6409589c24db2021c04321b5024e1328ec4805b00b46f2409182ee35fa047cd650dfe35fa043c1350af205749aa8f0f19da06e203ec71700f902062bb83d9085501fe0ae94a080fb0f742be877d0f02496c9f9821e80f7162c20d931e80f321fc106407588b22f0a005c26d00150196385845f0b424c24032880f0866448a032c45f26de4c2202ec0270c3209b445d404785ea10841058b3280770e943fb88528047008c92f40198ce60062011c80f0ab21432004c0db1155001e425801a8007001c02380030076003a003c047001a000c3a6800f2552001c02e806b00ca00246a983cb1a760acc14a8365004501760238003001e4aa474480030e9a011c00780070012003495485e70796017414b8d7d06ca0acc011cb11225a2c4a004c579026a0574a5081b915c60d9c4ef4007800e01940358003008e003c9548d48800f011c001800f2552003464f85e7000e002403a82b30c62008a004d2a91d16011c6a3800d0bce1bfc0048e38800f000c023800d001e4aa42f38c9f00ba0a5c6f880790b9612b40034079808e000c00786ff04ad01de23c8de080b7364c057405988ea11c46a6405188ea3512026c45b08de105c97e94068087203c2ac8636808311849de8c40807b204c2968c3326e1004620e8e9a80070044001803ba5522f1a008c00300224aa402d40338efa1e0485493f9012900467f980111bdd008e25c8b14804315ec0ae8bfb026a008406081b90ed21552010c4e702ba2feca1780c1291d0046001805d25523a22001c0031b82008c001804700f200440198dd11bfe115c118803d1c0a0fac6b2803b021a04d40108d7e807b08c409c803b97f2248c7034033800637440018dff003a000c023807900222ef411880230076039401980b51bfa08cc6b2403b87d62ef406d92371bfa38140528dac8047000c6e080031ba20044001804700f2008c01d8dff08ae11ac1f58e071c0a15f438b807f285e35946bf807301ae0e0a01dcdff1806381c6fe803b085a00e69be8d648047000c0728011800637ba003c4b900a1000e02380030022008c00390091fc208c40198041007215f41cd810d04d601da01cd001046200cc6668fff1fda2fcc0218eda8067107c96281628047004400180470066001c8048fe108ba008c2be846b0e2e50bc0268f2a80670044001804700f201ac804803b1fc240040118c1b00b24d8c405882908ba3ffc803802d8abe2f0a008cbc7000f01ac001cff320c2011c9fb8007002200cc03c803d0c2640a48138cd9124615f438b810d026a3cd403d8ee300e6138413b801f08fa3364309846b1f7600b417a85950b5e134c1838523095600e404784290f5e1ea43e7885b2172000c93a82c10fb22cda01ec047007a41a203dc5b1028e48da01ec57d08d61c5ca17802308c601347a04033807a036c8d58033027221dc163841f0c1613348c78d15124206d4a1b82e5236d004600890608087036c8d58033246e182c4908b248023407400393f7008e00741f5807920be419c26c847d00863d0403d8eef04ee13641f591a3072e050c30a9197086e004203dc0db246e2f847e1404382b231f45058eef086e111413b8011895a04b401180430fde1e742ca90dd24a5001e83093f700f64074023801108fa01e41f58463004601f40408087000e3d24a4284e117c23f32043c57d00fe15cc13b8076810310547d7862e80ff15f406d91ab006604e42108c09231e06dc2438497283a104a03eca0b09da04d42438c09000d01ee80e804727ee004403c807b00f900ee01e80db235600cc1638421258a121c9388879024608240af8aed231641340d280ab0076319c84b841280fb417c7a09063023601f47e19485184610843179043213e50e203ec2730b3a17343f7841523563bba03dc15918fa21e425c84210c5e417c77784ad16ed004603c9066800f344c68a90772052413c03c907f20fa10642e081a91f9a001c01e80932902308c10a909f045621bc5da917f0b2a2a948cb92550a820a2c0f08011172901de38b846b0cba04dc2ba40758b923a2a038c06300e101660598fe0808301047f04047808e01647f04071800239a202cc04700022f1a023c07100b2011a038d01d00b301c402c8001064d01c6032805880df00040304059800201d202ac0651d3901461598b14809f159c6cb403ba22e02a488480a2807304ac037402d850e192a007c74d001a060c007802d0076013c681902100b23fdc028813509da0564419949f279a37cc779836125e6118c01183cb04ee04ac5248a17063a0ebc1f08c8306b2))) (q (q (ReplayFast.packedGroup 6 0x3c20f91d727de36b425c809b05fe2cd417a8d64801f11d40058dd10046027400e8c030926209c412880902c214cc1878dae801700240008003008a08c4006800b083e475c00780d901be381c38b83dd197615f43be83bf0e960ae44b1868923524ac2005c001001a006c6ed8db71c2a386c22b802900a6002c710401b9ba2115c23a8c031bfe002c703872910a620ac30e829d27ad002e000846b00061c5c1ee857d285e00ca004c003001200740058dad013a091423a8dd1016a00a4249882710120fe48f0809a80170004004801d001a002c6ed8db71c1e385470d8431039210b2005c009003a00947d6800b0036379c6f180c922ee00b200dc02907d6007423a802b247a384c705827b0abe1364216801b104e20946b5880910261ec41fc84070956195c78a854502a63612005c01d08ea3f4c6d48daf001636c2012c01d08ea37346e98dd51bae002e2af807a801300040068e0500060004006800f1ba2115c6d683eb1bfe3784703802b004a01f2003c475000e00246cb8483083e103c2e985bf19ee08c400182450b560f4416e82df0522096c6d68427004500260038d9708ea000c0048dd10046300c00e848319ee08c46d6800b01b647849ba834b10f60f440dd855d0926209c4048532801700a4001801d08ea12e404d83f9101e202c3f088290926157420883dd16ee002c991825b241d002e01880b7001500260008003090633dc00683f31c0a000423580870012300c22b8dad004e35ac14e8092804f38042ce80a0801311d4000800d1bb6369c6eb8d5f011235e42f68265053a109c0e082f5014252b42f485f2800f07640038dd1016a00240118003048a478404d802704b635949c6880f0fc2483c6d64027800612e4000824526460b7c1218aeb0822063c5c28b3503620e4452a40098006001c12291e1004600246f04023800200347024009805600042358dd108ae0fac04380091ab6355c01481c104ca084c01a829d06ca31cc3ee80e90f09002601583eb1b5a03cc6bf40078002003400384571b5a378470082291c09001e0008077001a376c6e683a71bad000600080070f9a0154000800900be271200dc45720dd00260008e02800f40b4000c00100d20004004801b0f9a001c724401b8096000a004c00900d60002004c00100d2001c0048f6b000a3912004c00702d6000a003c05f000337443e680191ba21f346a480631b2e000400d8dd10f9a37fc02c8027000e17541f58dfd1bc218346b2809f0121001e000809d1bfa374400d8dad048a00043e68059004635940048006804f00046ff801b008200046e887cd00b209148f085d5016a2fe4023826d0c3217d412283eb08b6359401391d90b2a381c65d83dd0afa2b6414880951afe04d4a0f8acb21764b648fe404788b601ca003c0b5000e36b2020c01b1ba236b413f80411c0a173c05a86788083025c67f80b4804709fc256812f00c9006e6e887cd00323744601801b0f9a000402c845b0082013c24988271122008c08f40419a9a018c6cd401b9c023744601801b0b3208dc22d91e11aca009c1fd93a7101d008e9948dd0800f116ca274001800e008c000803d00da01c201ec02100062322011c0071b7601b40018f788043000c7b7401980060182005c48319ee17d49ba81bb0aa60f44265887a800f00646e885f5000e002c24480210b9e33dc0118041046e00f4a0982a707a2059c3a0809b09724824390870b00b62c5c5b28a9d171a2e2c0248757096101060038dd1001600842e78023051a028c57c83e90e421c2c1368afe8047382c30c826d0a3622ec6d780272826359a010c005004611bc028400b9ba20014003868d008e008431994131806002c705805d1acd00866fe8021082a300c9f78e051b5a1c2c6b286170b420102023c0050d1a008e6e880b5008e002e01180830016023a011c0231ac9011e0038dfc804338140468dac800f001c010806f1b2203ac03685ba80870cbc0ad85b724b207da010c0070033076400285a2800f000c003848319ee00646238021007b17d411b92052489008600c80070b9e006e04c8dd08033000c003848319ee17d42bc8019083e0914319840f0ba616ac1e88167234a0efc67940198006001c2418cf707e615e49548dd104da00640ae8a2300fd006600c8d6b1ade34e46ab8617294e0d9414e884b21ce095200cc0271c02186445d4015838a222471893c8800f000c2fa857909ce001c2448c47232600f402380430792005412d801b0032381a00dc015046e17d4167822d2489006638380030bea08dc22d82dd05220a8c85d81bd021a186431c884b295a35fa00ac2370bea00548fa4007800600f402385792552139c00383c900320fcc09c867f1a3e464a00cce051ba209b46b280b508b600644468d491afe212c14e80d72959006622d8ded1aaa302c60780191b15001e001857925520f7465d8ad913ee21fc18180811c0a000c11b80212646140412d8cbb05220f744fb874d2552013405a801b000d02061959402800f185c6ab836504aa2d0c8738739000d006e30b8003046e4c8c12d8cbb052215e41ee94550bea009ca0b859503f206fc0e280810e0648d400d404d88b637345f58be71a86357c6bc84d10031011e00192db007b060c27d803c808709148ef83dd197615eca2a9246807b07642fa80a500863f3c9548dd31a96) (ReplayFast.packedGroup 4 0x1a401e80090016000467f80010bc60764001802f000e5122005c00b002601b40a2400b801e004a000c00b00220054002806900060004006806b1ee9005600580070002003474f401180220054036800f800a003a00ac011000a002c000800d1b9500460058007000200346a9400b80160aec036800f80060762005c00b00d2370400282210017008400380050016003c7248001000e00140088015046e0a148f093231d2e38b43f88ea0802b001c0028011040e115c1f584731a920d1474b80c9100e202c4148bc304ce187418985cc8027001c6a4400f800e00147248005000e00046a4800f046e478414291ed252a005c0df8155062e38ea007c007000a00441038457001e0d1461a80c91022202c3d08829178615744fe819f088238b2007c0070409002e00280099cf2001e02f802300c6017c0228019000e00246e88d97000200340a68c03050a08dc27d932323c2104401c80748013011400c80091ba237f400780070016175460184571c0e00ec6ff400f800e08dc2ea8001001a0a142418cf70086365c8ed8001050a08dc118941329024a5400a8017002642ec1e8816705aa0354a55400b800e476c0008285046e011400682d905be0f4c13c4009800e0004022800d003208dc0a68c22800f018c02f80071b2e002c00480031ba2)) (q (ReplayFast.packedGroup 3 0x2400b81c521760f4416a83bd26e6039c0144009a90200b2000c0370012020c0008285078e009c006801f008a1054210811124be008440691db00861eb40639293011600a401f8030802b118c2ce827d0109002e0068018800b002c00280070046000c0338014801b00340688007004a00740258e3e80630b6416f83b100f100b614292948057118c4fe93d30f3d00060008056805300047a04027800233f2012c00120c9008e0008ff280430004830401d8002407200dc0011ddd00660009066802b00047c44013800241a2008c00120c5003e0008fc28017000474440098002417a003cdef0003002c034800f0016) (q (ReplayFast.packedGroup 2 0x2c00e804501a2000c2f1802f082a0004004801a80070a74068800100360044001800f282638fa004d3ef1c7d000e240929127e2099c2318ec503fe17bc33040019c7e0074001800b000208541228237002200540074001800200ac0074001804e012c01285f508c6007c04182852646004c00091db053a) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31555 : (runProg 6 (evenMask 217) (s31555,get4 s31555 0) p31555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h56 h66 h67 h68 h70 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R (R Z7668 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R Z6084 u70 70),Z1765,Z1765⟩,⟨Z2677,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z455,Z3883,(R (R Z7818 u44 44) u108 108),Z455⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z6286,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2936 121),(R Z7136 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨(R Z1355 u94 94),(R (R Z5499 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2339,(R Z6609 u104 104),Z2339,Z2339⟩,⟨Z3155,Z7278,Z3155,Z3155⟩⟩,⟨⟨Z776,Z4594,Z776,Z776⟩,⟨(R u30 Z1509 30),(R (R Z5784 u56 56) u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6926 u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3316 u120 120),(R Z7453 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z7743 u98 98) u104 104),(R u1 Z41 1)⟩,⟨(R Z1012 u4 4),Z5109,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6113,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7036 u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,⟨Z1180,Z5296,Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z6332,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4360,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1382 91),(R (R Z5582 u56 56) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R (R Z6644 u44 44) u108 108),Z2374,Z2374⟩,⟨(R Z3208 u94 94),(R Z7312 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z804,Z4668,Z804,Z804⟩,⟨Z1553,(R (R Z5847 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2560,(R Z6944 u70 70),Z2560,Z2560⟩,⟨Z3380,(R (R Z7473 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3775,(R Z7767 u98 98),(R u8 Z261 8)⟩,⟨(R u68 Z1032 68),Z5135,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1894 101),Z6169,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2796,Z7068,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z4160,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1207 8),(R (R Z5408 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2170,Z6457,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7188,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4456 u56 56) u120 120),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1399 27),Z5656,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z6889 u70 70),Z2401,Z2401⟩,⟨Z3257,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4722,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1598 91),Z5894,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,(R (R (R Z6975 u44 44) u70 70) u108 108),Z2600,Z2600⟩,⟨Z3446,Z7535,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3833,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u8 Z361 8)⟩,⟨(R u21 Z1098 21),Z5172,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1911 37),Z6225,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2831 u56 56),Z7094,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z614 u108 108),Z4206,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1254,Z5462,Z1254,Z1254⟩,⟨(R u37 Z2291 37),(R Z6552 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z7234,Z3100,Z3100⟩⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨Z1447,(R (R Z5713 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2438,(R Z6908 u70 70),Z2438,Z2438⟩,⟨Z3283,(R Z7403 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z910,Z5067,Z910,Z910⟩,⟨(R Z1654 u94 94),(R Z6048 u70 70),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,(R (R (R Z7002 u44 44) u70 70) u108 108),Z2646,Z2646⟩,⟨Z3524,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7672 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z5093,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1797,(R Z6096 u70 70),Z1797,Z1797⟩,⟨Z2688,(R Z7022 u70 70),Z2688,Z2688⟩⟩,⟨⟨Z480,Z4050,(R (R Z7826 u44 44) u108 108),Z480⟩,⟨(R (R Z1143 u85 85) u94 94),Z5212,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u101 Z1998 101),Z6296,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z4322,Z669,Z669⟩,⟨(R u27 Z1362 27),(R (R Z5505 u56 56) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,(R Z6616 u104 104),Z2348,Z2348⟩,⟨(R u30 Z3174 30),Z7292,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z784,Z4614,Z784,Z784⟩,⟨(R u30 Z1513 30),(R (R Z5812 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u57 Z2490 57),(R Z6930 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3325,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7747 u98 98) u104 104),(R u1 Z45 1)⟩,⟨Z1016,Z5115,Z1016,Z1016⟩,⟨(R u37 Z1876 37),(R Z6130 u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2738 101),(R Z7043 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z510 u66 66),Z4134,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1184,(R (R Z5309 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2112,Z6345,Z2112,Z2112⟩,⟨(R u57 Z2956 57),Z7163,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4394,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1387 91),(R (R Z5594 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,Z6676,Z2379,Z2379⟩,⟨Z3219,(R Z7335 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z810,(R (R Z4680 u56 56) u120 120),Z810,Z810⟩,⟨(R u27 Z1565 27),(R (R Z5853 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,(R Z6950 u70 70),Z2568,Z2568⟩,⟨Z3412,Z7478,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3799,(R Z7772 u104 104),(R u8 Z308 8)⟩,⟨Z1037,(R (R Z5144 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u101 Z1898 101),Z6185,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2800 u120 120),(R (R Z7075 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z566,Z4172,Z566,Z566⟩,⟨(R u8 Z1215 8),Z5430,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2211,(R Z6464 u104 104),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7196,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z731,Z4470,Z731,Z731⟩,⟨(R u27 Z1403 27),(R (R Z5683 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2414,Z2414⟩,⟨Z3262,(R Z7376 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u65 Z872 65),Z4730,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u30 Z1620 30),Z5946,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2616,(R Z6979 u70 70),Z2616,Z2616⟩,⟨Z3472,(R Z7542 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3858,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u8 Z368 8)⟩,⟨(R u21 Z1102 21),Z5177,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1915 37),Z6240,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2855 u120 120),(R (R Z7111 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z631,Z4226,Z631,Z631⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5469 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6561 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7252 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z761,(R (R Z4540 u56 56) u120 120),Z761,Z761⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5734 u56 56) u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2445,(R Z6912 u70 70),Z2445,Z2445⟩,⟨Z3294,Z7409,Z3294,Z3294⟩⟩,⟨⟨Z916,Z5072,Z916,Z916⟩,⟨(R Z1658 u94 94),(R (R Z6062 u70 70) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2651,(R Z7006 u70 70),Z2651,Z2651⟩,⟨Z3568,(R Z7649 u98 98),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7678,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R (R Z5098 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1815 u67 67),(R Z6100 u70 70),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2698 u120 120),(R Z7026 u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z485,Z4078,Z7847,Z485⟩,⟨Z1148,(R (R Z5243 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u8 Z2029 8),(R Z6317 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2944 121),(R Z7149 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4332,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1368 27),(R (R Z5528 u56 56) u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2354,(R Z6625 u104 104),Z2354,Z2354⟩,⟨Z3192,(R Z7299 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z788 8),(R (R Z4636 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1517 30),Z5821,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2529 121),(R (R Z6936 u70 70) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3339,(R Z7465 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3716,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u68 Z187 68)⟩,⟨Z1022,(R (R Z5123 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u37 Z1883 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2771,Z7049,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z522 27),Z4142,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1196 u85 85),Z5357,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2140 u44 44),Z6382,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),Z7169,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4424,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1391 91),Z5606,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2383,Z6696,Z2383,Z2383⟩,⟨Z3234,Z7339,Z3234,Z3234⟩⟩,⟨⟨Z819,Z4704,Z819,Z819⟩,⟨(R u91 Z1584 91),Z5860,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,(R Z6954 u70 70),Z2580,Z2580⟩,⟨Z3430,(R Z7502 u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z3816,(R (R Z7777 u44 44) u108 108),(R (R Z347 u67 67) u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5158,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R Z6202 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z7081,Z2804,Z2804⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4180,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1232,(R (R Z5439 u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z2220 u108 108),Z6473,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,(R Z7205 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z737,Z4488,Z737,Z737⟩,⟨(R u91 Z1423 91),(R (R Z5694 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z6898 u70 70),Z2429,Z2429⟩,⟨Z3267,(R (R Z7382 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z896,(R (R Z4962 u56 56) u120 120),Z896,Z896⟩,⟨Z1640,(R Z6034 u70 70),Z1640,Z1640⟩,⟨Z2627,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),Z2627,Z2627⟩,⟨Z3508,(R (R Z7547 u44 44) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3862,(R Z7807 u104 104),(R u1 Z408 1)⟩,⟨(R u30 Z1106 30),Z5181,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1960 37),(R Z6261 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),Z7115,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4256,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5487,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6572 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),(R Z7266 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,Z4548,Z766,Z766⟩,⟨(R u30 Z1501 30),(R (R Z5747 u56 56) u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2455,(R Z6916 u70 70),Z2455,Z2455⟩,⟨Z3302,Z7429,Z3302,Z3302⟩⟩,⟨⟨Z924,Z5079,Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6072 u70 70) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2661,(R (R Z7010 u70 70) u104 104),Z2661,Z2661⟩,⟨Z3579,Z7655,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u65 Z32 65)⟩,⟨Z1002,Z5103,Z1002,Z1002⟩,⟨Z1821,Z6104,Z1821,Z1821⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7031 u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z491,(R (R Z4108 u56 56) u120 120),Z491,Z491⟩,⟨(R u21 Z1160 21),Z5272,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2070 57),(R (R Z6324 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4348,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1378 91),(R (R Z5568 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,(R (R Z6630 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3201,Z7303,Z3201,Z3201⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4660 u56 56) u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1521 30),Z5840,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2553,(R Z6940 u70 70),Z2553,Z2553⟩,⟨Z3373,(R (R Z7469 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3756,(R Z7762 u98 98),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1028,Z5129,Z1028,Z1028⟩,⟨(R u101 Z1890 101),Z6154,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2777 u56 56),(R Z7060 u104 104),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4150,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1200 u85 85),(R (R Z5378 u56 56) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6396,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7180 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z710,Z4440,Z710,Z710⟩,⟨(R u27 Z1395 27),Z5636,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z6884 u70 70),Z2389,Z2389⟩,⟨Z3247,(R Z7356 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4716 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),(R (R Z5870 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),(R Z6958 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3437,Z7509,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3823,Z7789,(R Z352 u67 67)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5163,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z6210,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2824,(R (R Z7088 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u68 Z596 68),Z4188,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5452,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3076 u44 44),(R Z7230 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z752,Z4504,Z752,Z752⟩,⟨(R u91 Z1427 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z6902 u70 70),Z2433,Z2433⟩,⟨Z3274,Z7390,Z3274,Z3274⟩⟩,⟨⟨Z905,Z5061,Z905,Z905⟩,⟨Z1650,(R Z6040 u70 70),Z1650,Z1650⟩,⟨Z2641,(R (R Z6998 u70 70) u98 98),Z2641,Z2641⟩,⟨Z3517,Z7562,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3868,(R Z7812 u104 104),(R u65 Z437 65)⟩,⟨(R u30 Z1110 30),(R (R Z5187 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1970 37),Z6269,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z650,Z4280,Z650,Z650⟩,⟨Z1331,Z5494,Z1331,Z1331⟩,⟨Z2325,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R Z7271 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z772,(R (R Z4574 u56 56) u120 120),Z772,Z772⟩,⟨(R u30 Z1505 30),(R (R Z5764 u56 56) u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2465,(R (R Z6922 u70 70) u98 98),Z2465,Z2465⟩,⟨(R Z3311 u120 120),(R (R (R Z7446 u44 44) u98 98) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z933 u66 66),(R (R Z5084 u56 56) u120 120),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1734,(R (R (R Z6076 u44 44) u70 70) u108 108),Z1734,Z1734⟩,⟨(R Z2670 u56 56),(R (R Z7014 u70 70) u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3603,(R Z7663 u104 104),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R (R Z7669 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),Z5090,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1786,(R Z6086 u70 70),Z1786,Z1786⟩,⟨Z2681,(R (R (R Z7019 u44 44) u70 70) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3885,(R (R Z7820 u44 44) u108 108),Z459⟩,⟨(R u30 Z1115 30),Z5192,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1995 101),Z6288,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2937 121),(R Z7137 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z665,Z4312,Z665,Z665⟩,⟨(R Z1356 u94 94),Z5500,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2341,(R Z6612 u104 104),Z2341,Z2341⟩,⟨Z3158,Z7279,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨(R u30 Z1510 30),(R (R Z5785 u56 56) u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2485 u104 104),(R Z6927 u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3317,Z7456,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R (R Z7744 u98 98) u104 104),(R u1 Z42 1)⟩,⟨(R Z1013 u4 4),(R (R Z5111 u56 56) u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1873 37),Z6121,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 Z2729 101),Z7037,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z506 u66 66),Z4128,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1181,(R (R Z5299 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z6333,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z7158,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z684,Z4362,Z684,Z684⟩,⟨(R u91 Z1383 91),(R (R Z5583 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R (R Z6645 u44 44) u108 108),Z2376,Z2376⟩,⟨(R Z3209 u94 94),Z7314,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z806,Z4670,Z806,Z806⟩,⟨(R u27 Z1554 27),(R (R Z5848 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2563,(R Z6945 u70 70),Z2563,Z2563⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3776,(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z272 u5 5)⟩,⟨Z1033,Z5136,Z1033,Z1033⟩,⟨(R u101 Z1895 101),Z6173,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,Z7070,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z4162,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u8 Z1209 8),(R (R Z5412 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2188,Z6460,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7192 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4460,Z724,Z724⟩,⟨(R u27 Z1400 27),(R (R Z5659 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,(R (R Z6891 u70 70) u98 98),Z2403,Z2403⟩,⟨Z3258,(R Z7371 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4724,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,(R Z5922 u104 104),Z1606,Z1606⟩,⟨Z2604,(R Z6976 u70 70),Z2604,Z2604⟩,⟨Z3447,(R (R (R Z7539 u44 44) u104 104) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3835,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u8 Z362 8)⟩,⟨(R u21 Z1099 21),(R (R Z5174 u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1912 37),Z6233,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2850,(R Z7108 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z618,Z4208,Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5463,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2294 37),(R Z6554 u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3101 u108 108),(R (R Z7249 u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,Z4526,Z758,Z758⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z5721 u56 56) u120 120),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2439,(R (R Z6909 u70 70) u104 104),Z2439,Z2439⟩,⟨(R Z3290 u56 56),(R (R Z7404 u44 44) u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z911,(R (R Z5069 u56 56) u120 120),Z911,Z911⟩,⟨(R Z1655 u94 94),(R Z6054 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,(R Z7003 u70 70),Z2647,Z2647⟩,⟨Z3525,(R Z7646 u98 98),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7673,(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z5094,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,(R Z6097 u70 70),Z1799,Z1799⟩,⟨Z2689,(R Z7023 u70 70),Z2689,Z2689⟩⟩,⟨⟨Z481,Z4052,(R (R Z7830 u44 44) u108 108),Z481⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z5214,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u101 Z1999 101),Z6301,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),(R Z7146 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z4324,Z670,Z670⟩,⟨(R u27 Z1364 27),Z5514,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2350,(R Z6618 u104 104),Z2350,Z2350⟩,⟨(R u30 Z3178 30),Z7295,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u8 Z785 8),Z4616,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1514 30),Z5814,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2516 121),(R Z6931 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3326,(R Z7462 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u1 Z101 1)⟩,⟨(R u68 Z1018 68),Z5116,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1879 37),(R Z6137 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R Z7045 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z511 u66 66),Z4136,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1193,(R (R Z5323 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2117,(R Z6362 u98 98),Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z7165,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4396,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1388 91),Z5596,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,Z6681,Z2380,Z2380⟩,⟨Z3231,(R (R Z7336 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨(R u27 Z1566 27),(R (R Z5857 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,(R (R Z6951 u70 70) u104 104),Z2571,Z2571⟩,⟨Z3415,Z7481,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3810,(R Z7773 u104 104),(R u8 Z310 8)⟩,⟨(R u21 Z1044 21),Z5146,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),(R Z6194 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2801 u120 120),Z7076,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4174 u56 56) u120 120),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u8 Z1218 8),Z5431,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2214,(R (R Z6466 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7198,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨(R u27 Z1404 27),(R (R Z5689 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R Z6895 u70 70),Z2415,Z2415⟩,⟨Z3263,(R (R Z7377 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z878 u85 85),Z4732,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u30 Z1621 30),(R Z6030 u70 70),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2618,(R Z6980 u70 70),Z2618,Z2618⟩,⟨Z3488,(R Z7543 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3859,(R Z7803 u104 104),(R u8 Z369 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5178,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u101 Z1939 101),Z6245,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2856 u120 120),Z7112,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z634,Z4228,Z634,Z634⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5477 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6564 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R Z7255 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z763,Z4542,Z763,Z763⟩,⟨(R (R Z1495 u85 85) u94 94),Z5736,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2449,(R Z6913 u70 70),Z2449,Z2449⟩,⟨Z3296,(R Z7424 u98 98),Z3296,Z3296⟩⟩,⟨⟨Z918,Z5073,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6063 u70 70) u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2655,(R Z7007 u70 70),Z2655,Z2655⟩,⟨Z3570,(R Z7652 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z7680,(R u65 Z29 65)⟩,⟨(R Z985 u67 67),Z5099,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R Z1817 u67 67),Z6101,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2699 u120 120),(R Z7027 u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z486,Z4080,Z7848,Z486⟩,⟨(R u21 Z1151 21),(R (R Z5254 u56 56) u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2032 u56 56),(R Z6318 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2945 121),(R Z7150 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z676,Z4336,Z676,Z676⟩,⟨(R u27 Z1369 27),(R (R Z5538 u56 56) u120 120),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2355,(R Z6626 u104 104),Z2355,Z2355⟩,⟨Z3195,(R (R Z7300 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u8 Z791 8),Z4640,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1518 30),(R (R Z5824 u56 56) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2537,(R Z6937 u70 70),Z2537,Z2537⟩,⟨Z3340,(R Z7466 u104 104),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z3722,(R Z7756 u98 98),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1025 68),Z5125,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1885 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u56 56),Z7053,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u27 Z528 27),Z4144,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1197 u85 85),(R (R Z5359 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2143 u44 44),Z6384,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2977 121),Z7172,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z698,Z4426,Z698,Z698⟩,⟨(R u91 Z1392 91),Z5611,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2385,Z6709,Z2385,Z2385⟩,⟨Z3239,(R Z7353 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z822,(R (R Z4710 u56 56) u120 120),Z822,Z822⟩,⟨(R u91 Z1585 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R Z6955 u70 70),Z2585,Z2585⟩,⟨Z3433,(R Z7504 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),Z3817,(R (R Z7778 u44 44) u108 108),(R (R Z348 u67 67) u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5159,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1904 101),(R Z6204 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2805 u120 120),Z7083,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4182,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1238,Z5441,Z1238,Z1238⟩,⟨(R Z2221 u108 108),Z6480,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3073 u44 44),(R Z7207 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z739,(R (R Z4498 u56 56) u120 120),Z739,Z739⟩,⟨(R u91 Z1424 91),Z5695,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R Z6899 u70 70),Z2430,Z2430⟩,⟨Z3268,Z7383,Z3268,Z3268⟩⟩,⟨⟨Z898,(R (R Z5008 u56 56) u120 120),Z898,Z898⟩,⟨Z1641,(R Z6035 u70 70),Z1641,Z1641⟩,⟨Z2630,(R (R Z6995 u70 70) u98 98),Z2630,Z2630⟩,⟨Z3510,(R (R Z7548 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3863,(R Z7808 u104 104),(R u1 Z411 1)⟩,⟨Z1107,Z5182,Z1107,Z1107⟩,⟨(R u37 Z1961 37),(R Z6262 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),Z7116,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4264,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1307,(R (R Z5490 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u101 Z2317 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R Z7267 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4550,Z768,Z768⟩,⟨(R u30 Z1502 30),(R (R Z5748 u56 56) u120 120),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2458 u44 44),(R Z6917 u70 70),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3303,Z7430,Z3303,Z3303⟩⟩,⟨⟨Z927,Z5081,Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,(R (R Z7011 u70 70) u104 104),Z2662,Z2662⟩,⟨Z3598,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7736 u98 98),(R u65 Z33 65)⟩,⟨Z1004,Z5105,Z1004,Z1004⟩,⟨Z1824,Z6105,Z1824,Z1824⟩,⟨(R u37 Z2714 37),(R Z7032 u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,⟨(R u21 Z1162 21),(R (R Z5273 u56 56) u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2080 57),Z6325,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2949 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z680,(R (R Z4354 u56 56) u120 120),Z680,Z680⟩,⟨(R u91 Z1379 91),Z5570,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z6636 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3205,Z7304,Z3205,Z3205⟩⟩,⟨⟨Z796,Z4662,Z796,Z796⟩,⟨(R u30 Z1524 30),Z5841,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2554,(R Z6941 u70 70),Z2554,Z2554⟩,⟨Z3375,(R (R Z7470 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3760,(R Z7763 u98 98),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1029 68),Z5131,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1891 101),Z6156,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2778,(R (R Z7061 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,(R (R Z5399 u56 56) u120 120),Z1201,Z1201⟩,⟨(R (R Z2167 u98 98) u108 108),Z6400,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4444,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1396 27),(R (R Z5647 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R Z6885 u70 70),Z2392,Z2392⟩,⟨Z3251,(R Z7357 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4718 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z5871 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),(R (R Z6972 u70 70) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3441,(R (R Z7523 u98 98) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3824,Z7791,(R u8 Z355 8)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨(R u37 Z1908 37),Z6212,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2827 u56 56),Z7089,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u68 Z602 68),Z4192,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5454,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3089,(R (R Z7231 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z753,Z4506,Z753,Z753⟩,⟨(R u91 Z1428 91),(R (R Z5703 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z6903 u70 70),Z2434,Z2434⟩,⟨Z3276,Z7397,Z3276,Z3276⟩⟩,⟨⟨Z906,Z5063,Z906,Z906⟩,⟨Z1651,(R Z6042 u70 70),Z1651,Z1651⟩,⟨Z2642,(R (R Z6999 u70 70) u98 98),Z2642,Z2642⟩,⟨Z3519,Z7563,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3875,(R Z7813 u104 104),(R u65 Z441 65)⟩,⟨Z1111,(R (R Z5188 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z6278,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2933 121),(R Z7131 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z651,Z4284,Z651,Z651⟩,⟨Z1347,(R (R Z5495 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2329,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R Z7275 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z773,(R (R Z4576 u56 56) u120 120),Z773,Z773⟩,⟨(R u30 Z1506 30),(R (R Z5775 u56 56) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2471,(R Z6923 u70 70),Z2471,Z2471⟩,⟨(R Z3312 u120 120),(R Z7447 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z934 u66 66),Z5085,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1735,(R Z6078 u70 70),Z1735,Z1735⟩,⟨(R Z2672 u56 56),(R (R Z7015 u70 70) u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3604,(R Z7664 u104 104),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7670 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z5091,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1787,(R Z6088 u70 70),Z1787,Z1787⟩,⟨Z2683,(R (R (R Z7020 u44 44) u70 70) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z475,Z3891,(R (R Z7822 u44 44) u108 108),Z475⟩,⟨Z1134,(R (R Z5204 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u101 Z1996 101),Z6290,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2938 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z666,Z4314,Z666,Z666⟩,⟨Z1357,(R (R Z5503 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2342,(R Z6613 u104 104),Z2342,Z2342⟩,⟨Z3172,Z7282,Z3172,Z3172⟩⟩,⟨⟨(R u8 Z779 8),(R (R Z4608 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1511 30),(R (R Z5798 u56 56) u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6928 u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3321,Z7458,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7745 u98 98) u104 104),(R u1 Z43 1)⟩,⟨(R Z1014 u4 4),Z5112,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1874 37),Z6122,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u101 Z2732 101),Z7038,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z507 u66 66),Z4130,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1182,(R (R Z5303 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z6341,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),Z7159,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4368,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1384 91),Z5587,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,Z6665,Z2377,Z2377⟩,⟨(R Z3210 u94 94),(R Z7333 u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z807,Z4672,Z807,Z807⟩,⟨(R u27 Z1558 27),(R (R Z5849 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2564,(R Z6947 u70 70),Z2564,Z2564⟩,⟨Z3384,Z7475,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z300,Z3783,(R Z7770 u104 104),Z300⟩,⟨(R u68 Z1034 68),Z5137,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1896 101),Z6178,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2798,(R Z7072 u98 98),Z2798,Z2798⟩⟩,⟨⟨(R Z560 u67 67),Z4164,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1212,(R (R Z5414 u56 56) u120 120),Z1212,Z1212⟩,⟨(R Z2193 u44 44),(R Z6461 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z726,Z4464,Z726,Z726⟩,⟨(R u27 Z1401 27),Z5661,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R Z6892 u70 70),Z2406,Z2406⟩,⟨Z3259,(R Z7372 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z859 65),Z4726,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1609 30),Z5930,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2606,(R Z6977 u70 70),Z2606,Z2606⟩,⟨Z3449,(R Z7540 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3837,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u8 Z363 8)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5175,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1913 37),Z6236,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2853 u120 120),Z7109,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5467,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2296 37),(R Z6556 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3102 u108 108),(R (R (R Z7250 u44 44) u98 98) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z759,Z4528,Z759,Z759⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5723,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2443,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2443,Z2443⟩,⟨Z3291,Z7405,Z3291,Z3291⟩⟩,⟨⟨Z913,Z5070,Z913,Z913⟩,⟨(R Z1656 u94 94),(R Z6056 u70 70),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2649,(R Z7004 u70 70),Z2649,Z2649⟩,⟨Z3536,(R Z7647 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,Z7674,(R u1 Z17 1)⟩,⟨(R u91 Z973 91),Z5095,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1813 u67 67),(R Z6098 u70 70),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2693,(R Z7024 u70 70),Z2693,Z2693⟩⟩,⟨⟨Z483,Z4054,Z7835,Z483⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z5215,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨(R u101 Z2000 101),Z6304,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2942 121),(R Z7147 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨(R u27 Z1365 27),(R (R Z5517 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2351,(R Z6621 u104 104),Z2351,Z2351⟩,⟨Z3186,(R Z7297 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u8 Z786 8),Z4620,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1515 30),Z5816,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2523 121),(R Z6932 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3327,(R Z7463 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3696,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u1 Z103 1)⟩,⟨Z1019,Z5117,Z1019,Z1019⟩,⟨(R u37 Z1880 37),(R Z6138 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z7046 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1194,Z5334,Z1194,Z1194⟩,⟨Z2135,(R Z6372 u104 104),Z2135,Z2135⟩,⟨(R u121 Z2974 121),Z7167,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z689,(R (R Z4406 u56 56) u120 120),Z689,Z689⟩,⟨(R u91 Z1389 91),Z5601,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,Z6693,Z2381,Z2381⟩,⟨Z3232,Z7337,Z3232,Z3232⟩⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨(R u27 Z1572 27),(R (R Z5858 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R (R (R Z6952 u44 44) u70 70) u108 108),Z2574,Z2574⟩,⟨Z3417,Z7482,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3811,(R Z7774 u104 104),(R Z326 u5 5)⟩,⟨(R u21 Z1051 21),(R (R Z5153 u56 56) u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1901 101),Z6197,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2802 u120 120),Z7077,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4176 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1228,Z5432,Z1228,Z1228⟩,⟨(R Z2217 u108 108),(R (R Z6468 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7200,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,Z4480,Z733,Z733⟩,⟨(R u91 Z1421 91),Z5691,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R Z6896 u70 70),Z2418,Z2418⟩,⟨Z3264,(R (R Z7378 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z883,Z4914,Z883,Z883⟩,⟨(R u30 Z1622 30),(R Z6032 u70 70),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2621,(R (R Z6992 u70 70) u98 98),Z2621,Z2621⟩,⟨Z3491,(R Z7545 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3860,(R Z7804 u104 104),(R u8 Z373 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R (R Z5179 u56 56) u120 120),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z1958,Z6246,Z1958,Z1958⟩,⟨(R Z2857 u120 120),Z7113,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4240 u56 56) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5481,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6569 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),(R Z7257 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z764,Z4544,Z764,Z764⟩,⟨(R Z1496 u94 94),(R (R Z5739 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2450,(R Z6914 u70 70),Z2450,Z2450⟩,⟨Z3297,(R Z7426 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z920,Z5074,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6068 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,(R Z7008 u70 70),Z2656,Z2656⟩,⟨Z3572,(R (R Z7653 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,Z7683,(R u65 Z30 65)⟩,⟨Z989,Z5100,Z989,Z989⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨Z2700,(R Z7029 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z488,Z4094,Z488,Z488⟩,⟨(R u21 Z1152 21),Z5256,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2064,(R Z6320 u104 104),Z2064,Z2064⟩,⟨Z2946,(R Z7151 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u30 Z677 30),Z4344,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1371 27),(R (R Z5555 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2358,(R Z6628 u104 104),Z2358,Z2358⟩,⟨Z3196,Z7301,Z3196,Z3196⟩⟩,⟨⟨(R u8 Z792 8),Z4648,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1519 30),(R (R Z5828 u56 56) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2541,(R (R Z6938 u70 70) u104 104),Z2541,Z2541⟩,⟨Z3341,(R Z7467 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z3746,(R Z7757 u98 98),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1026,Z5127,Z1026,Z1026⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6144 u44 44) u108 108),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2775 u56 56),Z7056,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4146,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1198 u85 85),Z5361,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,Z6393,Z2150,Z2150⟩,⟨(R u121 Z2978 121),Z7176,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z701,Z4428,Z701,Z701⟩,⟨(R u91 Z1393 91),(R (R Z5621 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2386,Z6710,Z2386,Z2386⟩,⟨Z3245,(R (R Z7354 u98 98) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4712 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),(R (R Z5865 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),(R Z6956 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3434,(R (R Z7505 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z3818,(R (R Z7780 u44 44) u108 108),(R (R Z349 u67 67) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5161 u56 56) u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1905,(R (R Z6206 u44 44) u108 108),Z1905,Z1905⟩,⟨Z2806,(R Z7085 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z592,Z4184,Z592,Z592⟩,⟨(R Z1248 u72 72),Z5443,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2222,(R Z6536 u98 98),Z2222,Z2222⟩,⟨Z3074,(R Z7228 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z750,(R (R Z4500 u56 56) u120 120),Z750,Z750⟩,⟨(R u91 Z1425 91),(R (R Z5698 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R Z6900 u70 70),Z2431,Z2431⟩,⟨Z3270,Z7385,Z3270,Z3270⟩⟩,⟨⟨Z901,Z5057,Z901,Z901⟩,⟨Z1642,(R Z6036 u70 70),Z1642,Z1642⟩,⟨Z2632,(R (R Z6996 u70 70) u98 98),Z2632,Z2632⟩,⟨Z3512,(R (R Z7550 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z429,Z3864,(R Z7810 u104 104),Z429⟩,⟨Z1108,(R (R Z5183 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u37 Z1962 37),(R Z6264 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2930 121),(R Z7128 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,Z4268,Z647,Z647⟩,⟨(R u30 Z1324 30),Z5492,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2320 101),Z6585,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z7268 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R u30 Z1503 30),(R (R Z5749 u56 56) u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2461 u44 44),(R Z6918 u70 70),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3306,Z7432,Z3306,Z3306⟩⟩,⟨⟨(R Z930 u66 66),Z5082,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1726,(R (R (R Z6074 u44 44) u70 70) u108 108),Z1726,Z1726⟩,⟨Z2663,(R (R Z7012 u70 70) u104 104),Z2663,Z2663⟩,⟨Z3601,(R Z7661 u104 104),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3663,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1010 u4 4),Z5106,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1830,Z6109,Z1830,Z1830⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7033 u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,⟨(R u21 Z1164 21),Z5283,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6328,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4356 u56 56) u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1380 91),Z5574,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R (R Z6638 u44 44) u108 108),Z2369,Z2369⟩,⟨(R Z3206 u94 94),Z7305,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u8 Z797 8),Z4664,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1525 30),(R (R Z5843 u56 56) u120 120),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2557,(R Z6942 u70 70),Z2557,Z2557⟩,⟨Z3376,(R (R Z7471 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3762,(R Z7764 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1030,Z5132,Z1030,Z1030⟩,⟨(R u101 Z1892 101),Z6166,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2779 u56 56),Z7062,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4154,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,Z5401,Z1202,Z1202⟩,⟨(R Z2168 u98 98),(R Z6454 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),Z7182,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4448,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1397 27),(R (R Z5648 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2395,(R Z6886 u70 70),Z2395,Z2395⟩,⟨Z3252,(R Z7358 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4719 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),Z5882,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R Z6973 u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3443,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3825,Z7792,(R u8 Z356 8)⟩,⟨(R u21 Z1096 21),(R (R Z5168 u56 56) u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1909 37),Z6218,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2829 u56 56),Z7091,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u68 Z605 68),Z4194,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5457,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2287 37),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3096,Z7232,Z3096,Z3096⟩⟩,⟨⟨Z754,Z4508,Z754,Z754⟩,⟨(R u91 Z1429 91),(R (R Z5704 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z6905 u70 70),Z2435,Z2435⟩,⟨Z3277,Z7399,Z3277,Z3277⟩⟩,⟨⟨Z908,Z5065,Z908,Z908⟩,⟨Z1652,(R Z6044 u70 70),Z1652,Z1652⟩,⟨Z2644,(R (R Z7000 u70 70) u98 98),Z2644,Z2644⟩,⟨Z3521,(R Z7643 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3880,(R Z7814 u104 104),(R u65 Z443 65)⟩,⟨(R u30 Z1112 30),(R (R Z5189 u56 56) u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1972 37),Z6280,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),(R Z7133 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z656,Z4292,Z656,Z656⟩,⟨Z1353,Z5496,Z1353,Z1353⟩,⟨Z2333,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2333,Z2333⟩,⟨(R u121 Z3149 121),(R (R Z7276 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z774,Z4584,Z774,Z774⟩,⟨(R u30 Z1507 30),(R (R Z5779 u56 56) u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,(R (R Z6924 u70 70) u104 104),Z2477,Z2477⟩,⟨(R Z3314 u120 120),(R Z7449 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z935 u66 66),Z5086,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1736,(R Z6080 u70 70),Z1736,Z1736⟩,⟨Z2675,(R (R (R Z7016 u44 44) u70 70) u108 108),Z2675,Z2675⟩,⟨Z3613,(R Z7665 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R (R Z7671 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z5092,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1788,(R Z6094 u70 70),Z1788,Z1788⟩,⟨Z2687,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z478,Z3947,(R (R Z7825 u44 44) u108 108),Z478⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),Z5211,(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R u101 Z1997 101),Z6293,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),Z7144,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z4320,Z668,Z668⟩,⟨(R Z1358 u94 94),(R (R Z5504 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2345,(R Z6614 u104 104),Z2345,Z2345⟩,⟨(R u30 Z3173 30),Z7286,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z783,Z4612,Z783,Z783⟩,⟨(R u30 Z1512 30),(R (R Z5803 u56 56) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6929 u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3323,Z7459,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R (R Z7746 u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R Z1015 u4 4),Z5113,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1875 37),Z6124,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2734 101),Z7039,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z509 u66 66),Z4132,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1183,(R (R Z5308 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z6344,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),Z7161,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z686,Z4388,Z686,Z686⟩,⟨(R u91 Z1385 91),Z5591,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,Z6674,Z2378,Z2378⟩,⟨Z3211,Z7334,Z3211,Z3211⟩⟩,⟨⟨Z809,(R (R Z4678 u56 56) u120 120),Z809,Z809⟩,⟨(R u27 Z1560 27),Z5850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2567,(R (R Z6949 u70 70) u98 98),Z2567,Z2567⟩,⟨Z3403,Z7477,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3784,(R Z7771 u104 104),(R u8 Z306 8)⟩,⟨(R u68 Z1035 68),Z5141,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1897 101),Z6180,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2799,(R Z7074 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R u8 Z1213 8),(R (R Z5427 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2207,(R Z6462 u104 104),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7195 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z728,Z4468,Z728,Z728⟩,⟨(R u27 Z1402 27),(R (R Z5676 u56 56) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2409,(R (R Z6893 u70 70) u104 104),Z2409,Z2409⟩,⟨Z3260,(R Z7373 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1618 30),Z5934,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2613,(R Z6978 u70 70),Z2613,Z2613⟩,⟨Z3465,(R Z7541 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3854,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u8 Z367 8)⟩,⟨(R u21 Z1101 21),Z5176,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1914 37),Z6238,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2854 u120 120),(R Z7110 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z628,Z4220,Z628,Z628⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5468,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6560 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),(R Z7251 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z760,(R (R Z4538 u56 56) u120 120),Z760,Z760⟩,⟨Z1489,(R (R Z5728 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2444,(R Z6911 u70 70),Z2444,Z2444⟩,⟨Z3293,Z7408,Z3293,Z3293⟩⟩,⟨⟨Z914,Z5071,Z914,Z914⟩,⟨Z1657,(R (R Z6061 u70 70) u98 98),Z1657,Z1657⟩,⟨Z2650,(R Z7005 u70 70),Z2650,Z2650⟩,⟨Z3564,(R Z7648 u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,Z7676,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),Z5096,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1814 u67 67),(R Z6099 u70 70),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2695 u120 120),(R Z7025 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z484,Z4062,Z7836,Z484⟩,⟨(R (R Z1147 u70 70) u94 94),Z5221,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2009 u104 104),(R Z6310 u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2943 121),(R Z7148 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z672,Z4328,Z672,Z672⟩,⟨(R u27 Z1367 27),Z5525,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2353,(R Z6624 u104 104),Z2353,Z2353⟩,⟨Z3187,Z7298,Z3187,Z3187⟩⟩,⟨⟨Z787,Z4624,Z787,Z787⟩,⟨(R u30 Z1516 30),(R (R Z5819 u56 56) u120 120),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2525 121),(R Z6934 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3337,(R Z7464 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3708,(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z113 u4 4)⟩,⟨(R u68 Z1021 68),Z5120,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1882 37),(R Z6140 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2758,Z7047,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z4140,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1195 u85 85),(R (R Z5336 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2139 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2975 121),Z7168,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4408 u56 56) u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1390 91),(R (R Z5604 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6694,Z2382,Z2382⟩,⟨Z3233,Z7338,Z3233,Z3233⟩⟩,⟨⟨Z816,(R (R Z4696 u56 56) u120 120),Z816,Z816⟩,⟨(R u91 Z1580 91),(R (R Z5859 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2578,(R Z6953 u70 70),Z2578,Z2578⟩,⟨Z3418,Z7488,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z346,Z3813,(R Z7775 u104 104),Z346⟩,⟨(R u21 Z1055 21),Z5155,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1902 101),(R Z6201 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2803 u120 120),Z7078,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4178,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1229,Z5436,Z1229,Z1229⟩,⟨(R Z2219 u108 108),Z6469,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7203,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z735,Z4486,Z735,Z735⟩,⟨(R u91 Z1422 91),Z5693,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,(R Z6897 u70 70),Z2421,Z2421⟩,⟨Z3265,(R (R Z7380 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z894,(R (R Z4917 u56 56) u120 120),Z894,Z894⟩,⟨Z1631,(R Z6033 u70 70),Z1631,Z1631⟩,⟨Z2626,(R (R (R Z6993 u70 70) u98 98) u104 104),Z2626,Z2626⟩,⟨Z3495,(R (R Z7546 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z406,Z3861,(R Z7806 u104 104),Z406⟩,⟨(R u21 Z1105 21),Z5180,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1959 37),Z6248,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),Z7114,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4252,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5484 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6570 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4546,Z765,Z765⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5743 u56 56) u120 120),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2451,(R Z6915 u70 70),Z2451,Z2451⟩,⟨Z3300,(R (R Z7427 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z922,Z5076,Z922,Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6070 u70 70) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2657,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z2657,Z2657⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R (R Z7733 u98 98) u104 104),(R u65 Z31 65)⟩,⟨Z993,Z5101,Z993,Z993⟩,⟨Z1819,Z6103,Z1819,Z1819⟩,⟨(R u37 Z2703 37),(R Z7030 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,⟨Z1158,(R (R Z5264 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z6322 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z678,Z4346,Z678,Z678⟩,⟨(R u27 Z1377 27),Z5557,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,(R (R Z6629 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3198,Z7302,Z3198,Z3198⟩⟩,⟨⟨(R u8 Z794 8),(R (R Z4658 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1520 30),(R (R Z5839 u56 56) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2547,(R (R (R Z6939 u44 44) u70 70) u108 108),Z2547,Z2547⟩,⟨Z3372,(R (R Z7468 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z3750,(R Z7758 u98 98),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z5128,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1889 101),Z6145,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2776 u56 56),(R Z7058 u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,⟨Z1199,(R (R Z5369 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z2164 u98 98) u108 108),Z6394,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R Z7178 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z704,Z4436,Z704,Z704⟩,⟨Z1394,(R (R Z5634 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2388,Z6712,Z2388,Z2388⟩,⟨Z3246,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4714 u56 56) u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),(R (R Z5869 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),(R Z6957 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3436,Z7506,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3820,(R (R Z7781 u44 44) u108 108),(R Z350 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5162,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1906 37),(R (R Z6208 u44 44) u108 108),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2817,(R Z7087 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u68 Z593 68),Z4186,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1249 u120 120),(R (R Z5450 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,(R (R Z6538 u98 98) u104 104),Z2276,Z2276⟩,⟨(R Z3075 u44 44),Z7229,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z751,Z4502,Z751,Z751⟩,⟨(R u91 Z1426 91),Z5700,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z6901 u70 70),Z2432,Z2432⟩,⟨Z3271,Z7387,Z3271,Z3271⟩⟩,⟨⟨Z904,Z5058,Z904,Z904⟩,⟨Z1649,(R Z6038 u70 70),Z1649,Z1649⟩,⟨Z2639,(R (R Z6997 u70 70) u98 98),Z2639,Z2639⟩,⟨Z3515,(R (R Z7551 u44 44) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3866,(R Z7811 u104 104),(R u65 Z434 65)⟩,⟨(R u30 Z1109 30),Z5184,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1969 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z648,Z4272,Z648,Z648⟩,⟨(R u30 Z1325 30),Z5493,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u101 Z2322 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R Z7270 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z771,Z4560,Z771,Z771⟩,⟨(R u30 Z1504 30),(R (R Z5757 u56 56) u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2464,(R Z6920 u70 70),Z2464,Z2464⟩,⟨Z3309,(R (R Z7445 u98 98) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R Z932 u66 66),Z5083,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1733,(R (R (R Z6075 u44 44) u70 70) u108 108),Z1733,Z1733⟩,⟨Z2667,(R (R Z7013 u70 70) u104 104),Z2667,Z2667⟩,⟨Z3602,(R Z7662 u104 104),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3666,(R (R Z7742 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z1011,Z5108,Z1011,Z1011⟩,⟨(R u68 Z1854 68),Z6110,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7035 u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,⟨Z1173,(R (R Z5294 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u121 Z2096 121),Z6329,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z682,Z4358,Z682,Z682⟩,⟨(R u91 Z1381 91),(R (R Z5577 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R (R Z6640 u44 44) u108 108),Z2371,Z2371⟩,⟨(R Z3207 u94 94),Z7308,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R u30 Z1526 30),Z5845,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2558,(R Z6943 u70 70),Z2558,Z2558⟩,⟨Z3378,(R (R Z7472 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3763,(R Z7765 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1031 68),(R (R Z5134 u56 56) u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1893 101),Z6168,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2788,Z7064,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1204 8),(R (R Z5404 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6456 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2998,Z7187,Z2998,Z2998⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4454 u56 56) u120 120),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u27 Z1398 27),(R (R Z5649 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,(R Z6887 u70 70),Z2398,Z2398⟩,⟨Z3253,(R Z7362 u104 104),Z3253,Z3253⟩⟩,⟨⟨Z830,(R (R Z4720 u56 56) u120 120),Z830,Z830⟩,⟨(R u91 Z1597 91),Z5890,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R (R Z6974 u70 70) u104 104),Z2594,Z2594⟩,⟨Z3445,(R Z7531 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3830,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u8 Z357 8)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5171,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1910 37),Z6220,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2830 u56 56),Z7092,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u68 Z608 68),Z4200,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5460 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2290 37),(R Z6548 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3099 u108 108),Z7233,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z755,Z4510,Z755,Z755⟩,⟨(R u91 Z1430 91),Z5705,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R (R Z6907 u70 70) u98 98),Z2437,Z2437⟩,⟨Z3280,(R Z7401 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z909,Z5066,Z909,Z909⟩,⟨(R Z1653 u94 94),(R Z6046 u70 70),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2645,(R (R Z7001 u70 70) u104 104),Z2645,Z2645⟩,⟨Z3522,(R (R Z7644 u98 98) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3881,(R Z7817 u104 104),(R u65 Z450 65)⟩,⟨(R u30 Z1113 30),Z5190,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1973 37),Z6285,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),(R Z7134 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,(R (R Z4300 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1354 u94 94),Z5497,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2336,(R Z6605 u104 104),Z2336,Z2336⟩,⟨(R u121 Z3150 121),(R (R Z7277 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z775,Z4588,Z775,Z775⟩,⟨(R u30 Z1508 30),(R (R Z5783 u56 56) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6925 u44 44) u70 70) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3315 u120 120),(R Z7450 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z936,Z5088,Z936,Z936⟩,⟨Z1737,(R Z6082 u70 70),Z1737,Z1737⟩,⟨Z2676,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2676,Z2676⟩,⟨Z3614,(R (R Z7667 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31555 ok31555)
