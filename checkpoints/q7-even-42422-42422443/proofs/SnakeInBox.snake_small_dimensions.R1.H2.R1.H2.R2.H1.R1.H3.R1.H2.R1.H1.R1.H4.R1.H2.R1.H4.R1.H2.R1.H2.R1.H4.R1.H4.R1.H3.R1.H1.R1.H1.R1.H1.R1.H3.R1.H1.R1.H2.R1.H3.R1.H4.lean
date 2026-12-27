import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s32649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 7084387488397454164012) (lf 101716705222821) (lf 101716705222821)) (node (lf 15302557828) (lf 1153035865829670992) (lf 15302557828) (lf 15302557828)) (node (lf 132507057660081) (lf 122057602613296) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 147337511141389) (lf 102265185058846) (lf 147337511141389) (lf 147337511141389)) (node (lf 105015240155279) (lf 1144024269400817728) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272597) (lf 8781388844198808289288) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 8191147090228696973344) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 15436677222) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 9372081032898448162936) (lf 1564839) (lf 1564839)) (node (lf 53332555735073) (lf 6936714439023520940044) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358904001) (lf 8781713125362212110384) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88521357631641) (lf 1035937875927810076) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 12617441340) (lf 139100905971869) (lf 139100905971869)) (node (lf 876643) (lf 8117306060842591354894) (lf 876643) (lf 876643)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 8190984947447971807240) (lf 876635) (lf 876635)) (node (lf 2023635) (lf 140750776959046) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255152219) (lf 8707800026287440527368) (lf 8255152219) (lf 8255152219)) (node (lf 141304224719085) (lf 8707854082677108604960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 138553498501216) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 12013633548) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564843680) (lf 8117459182130410602508) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195139) (lf 8191345275000580702288) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 8486276985408123666472) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 806241100657721370) (lf 8523341855) (lf 8523341855)) (node (lf 138554573168812) (lf 8117504219226196017166) (lf 138554573168812) (lf 138554573168812)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 8855446057362144362542) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549495889) (lf 9445372551661757775880) (lf 22549495889) (lf 22549495889)) (node (lf 16712114405) (lf 6936714446720102334490) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880044) (lf 1080990367828803686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218653) (lf 8117206980551277395980) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634616894) (lf 8707709969688055742500) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52229017165839) (lf 8264916047727113371672) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004372998078618) (lf 1062947927746248716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 8781713105571002810380) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 125905692565667) (lf 7822284270745919422504) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862469153) (lf 891811143516471332) (lf 70922862469153) (lf 70922862469153)) (node (lf 17114718439) (lf 90170288537626) (lf 17114718439) (lf 17114718439)) (lf 3342667))) (node (node (node (lf 1188972293469052932) (lf 138548666662936) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877965025444) (lf 9298167918430513791028) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241820755) (lf 8191047997842755108872) (lf 6241820755) (lf 6241820755)) (node (lf 2023639) (lf 8191291202118238208026) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716799950966136882) (lf 9372026971011221946454) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862815) (lf 140746884644876) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808577) (lf 8781650068370359042084) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104918) (lf 8855473066865280729112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 1112492471583473678) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040425) (lf 7305604285601620901902) (lf 6913040425) (lf 6913040425)) (lf 3211553)) (node (node (lf 11745419427) (lf 8855464068462118993960) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 999897535378866224) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584194609) (lf 122056528871456) (lf 7584194609) (lf 7584194609)) (lf 3293533)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 8855301941074556616748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468229558381068294) (lf 1112518865231642718) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1085498367919390896) (lf 108864268189756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11543879812) (lf 94569274638376) (lf 11543879812) (lf 11543879812)) (node (lf 1071953480082833550) (lf 8486466149786613104704) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510272537) (lf 8191147077034557440008) (lf 6510272537) (lf 6510272537)) (node (lf 70926889492541) (lf 8781496943784004911136) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569883) (lf 17047289982) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023591) (lf 806229004821676040) (lf 2023591) (lf 2023591)) (node (lf 8657838113) (lf 8707601870102859120652) (lf 8657838113) (lf 8657838113)) (node (lf 141304224686273) (lf 8191291226307494019142) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 123708011454623) (lf 8486529180390187106332) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 16577593424) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 7674638246268285353998) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 7315267629) (lf 9372080991117006307372) (lf 7315267629) (lf 7315267629)) (node (lf 1958097) (lf 78074452492296) (lf 1958097) (lf 1958097)) (node (lf 2056371) (lf 130855843250256) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 1035945575461994582) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087579) (lf 8781641045777941495816) (lf 6376087579) (lf 6376087579)) (node (lf 141304224522429) (lf 8781650066171335786528) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 846764701413228684) (lf 136354743648356) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622825) (lf 806241099718197260) (lf 16711622825) (lf 16711622825)) (node (lf 106993846205060452603936802) (lf 9445624755439914237964) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3383707) (lf 8707863116264642429008) (lf 3383707) (lf 3383707))) (node (node (lf 1017911383462019235) (lf 6641611585233067819048) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 990890334647713818) (lf 17114341567) (lf 17114341567)) (node (lf 69826572574827) (lf 9445669792535699652622) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 1117015860944044099) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 9371981913024715604014) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206729) (lf 96766150443016) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 8781388854094412939290) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797321) (lf 136351119769646) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 1144046260170244208) (lf 434227) (lf 434227)) (node (lf 1135030266232471708) (lf 9445372553860781031436) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358887615) (lf 8191246171619522560036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615255) (lf 963880281621315608) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 1153057303689166860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455)) (lf 3293455)) (node (node (lf 125906229469349) (lf 8855301938875533361192) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 999897534573559844) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584211053) (lf 114359544709146) (lf 7584211053) (lf 7584211053)) (lf 3260753))) (node (node (node (lf 92919001325701) (lf 95667980976156) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 8265006138411358617658) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134155184283858) (lf 6936696422425988169736) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153058410315284664) (lf 8781641055673546145818) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501156891) (lf 13423345728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1098981675520925874) (lf 9372026976508780085344) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 70925010329693) (lf 8191048000041778364428) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590897) (lf 8117459201921619902512) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1318945) (lf 8855193845887406506012) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 1112510063769780238) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098341) (lf 6936696425724523053070) (lf 8121098341) (lf 8121098341)) (lf 3195173)) (node (node (lf 1384489) (lf 9298194933431208296488) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 936857586157355078) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8657969233) (lf 103365099356196) (lf 8657969233) (lf 8657969233)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 828759099802173576) (lf 1035937877001551916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789254) (lf 5239505895649074839560) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 111830139851395718072385586) (lf 129754989428796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 148436083138566) (lf 105564391079976) (lf 148436083138566) (lf 148436083138566)) (node (lf 1450033) (lf 8855446067257749012544) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 7674737322161552801800) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419804) (lf 8707755003485306273824) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 136353669906516) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 846775145363636232) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490593) (lf 8117360102938608271372) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303419248833) (lf 8191345269503022563398) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123708011454617) (lf 6862963501421172195358) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 16577708126) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314358828) (lf 8117414147233648443406) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408183))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 4094009357) (lf 9297996778346138517550) (lf 4094009357) (lf 4094009357)) (node (lf 1630351) (lf 6493893499862860808200) (lf 1630351) (lf 1630351)) (node (lf 9224480056518695862450) (lf 130856648556636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 125355869110316) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 1035951073020133472) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725718605853) (lf 9445804897225986129928) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 7305703376888051138596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282853224588) (lf 136355548954736) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094124059) (lf 846753703746043916) (lf 4094124059) (lf 4094124059)) (node (lf 126459139874978) (lf 8781587004781436207116) (lf 126459139874978) (lf 126459139874978)) (node (lf 3260681) (lf 9445795929609149972560) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 9150368779262130241576) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 846764694902824992) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324327) (lf 9445723835731228196878) (lf 69826438324327) (lf 69826438324327)) (lf 3260743))) (node (node (node (lf 13355835527) (lf 95667712540696) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 8264979113515059462196) (lf 103915728511117) (lf 103915728511117)) (node (lf 131956429430984) (lf 120955406614536) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443416757) (lf 8707655920994969059354) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 8265105231896812109908) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 96766418878476) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 8117504231320823922724) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357582479) (lf 1117002668952191000) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 806232303759261710) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 114358739402766) (lf 6912794663) (lf 6912794663)) (lf 3195163)) (node (node (lf 8412526040113757855906) (lf 1035937876733116456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 1153019921904435236) (lf 106115557171361) (lf 106115557171361)) (node (lf 8657969263) (lf 130852219371546) (lf 8657969263) (lf 8657969263)) (lf 3424599))) (node (node (node (lf 900803497552822404) (lf 123155772080156) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719375) (lf 9298167921729048674362) (lf 3288719375) (lf 3288719375)) (node (lf 5839052823) (lf 8781370829800298774536) (lf 5839052823) (lf 5839052823)) (node (lf 8523849851) (lf 7674584212968361459744) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 8855473108646722584676) (lf 1515699) (lf 1515699)) (node (lf 6510338081) (lf 6936696424625011425292) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525313) (lf 8117504237917893689392) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 53328528793625) (lf 900814493943431196) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665309) (lf 1153019920428040206) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621361844068073572) (lf 8191075022739054264334) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3162411)) (node (node (lf 3288670245) (lf 900815594528817196) (lf 3288670245) (lf 3288670245)) (node (lf 811075) (lf 1112511167039520838) (lf 811075) (lf 811075)) (node (lf 141303419363565) (lf 122056797306916) (lf 141303419363565) (lf 141303419363565)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 1342130966160048162) (lf 8855446056262632734764) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399305) (lf 6936606350433440595976) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 120959567364166) (lf 2007251) (lf 2007251))) (node (node (lf 95668115988614) (lf 125355600674856) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416622121) (lf 8855464081656258527296) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 8781541966586139164680) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792886373586534460) (lf 8707800039481580060704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682651) (lf 136353804124246) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 1062947927477813256) (lf 12953526453) (lf 12953526453)) (node (lf 141302345375905) (lf 7305757406889440149516) (lf 141302345375905) (lf 141302345375905)) (node (lf 9482770506746634698944) (lf 8707863110767084290118) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1008911880453079196) (lf 8855473070163815612446) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 15973376110) (lf 4228341791) (lf 4228341791)) (node (lf 139104127590573) (lf 8191246159524894654478) (lf 139104127590573) (lf 139104127590573)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3309953) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9298023799943902789678) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 8117206978352254140424) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566565) (lf 140752387571806) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 98967723868206) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607913) (lf 1144037464077221984) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492372788973043740) (lf 6493893502061884063756) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 8707655926492527198244) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 34636831121435) (lf 139654620758136) (lf 34636831121435) (lf 34636831121435)) (node (lf 855787295844221082) (lf 1112497969007476748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852630117) (lf 8781641047976964751372) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 8781713149551467921500) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 7084360464600666636328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222010401) (lf 1112497970349654048) (lf 35738222010401) (lf 35738222010401)) (node (lf 13503584177088541573166) (lf 8781713106670514438158) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3195211))) (node (node (node (lf 1188963496369373188) (lf 117657945423896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 8265006135112823734324) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 140746616209416) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 8191246166121964421146) (lf 974935) (lf 974935))) (node (node (lf 101165338640520) (lf 136351522422836) (lf 101165338640520) (lf 101165338640520)) (node (lf 1482805) (lf 9150593984532266614870) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 120955675049996) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841393) (lf 9445669804630327558180) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 105014032031887) (lf 8265105198911463276568) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 806241099852414990) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108016365720617126) (lf 130851414065166) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375389)) (node (node (lf 8412526040113757855876) (lf 8855401018067335692328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 936845484885434416) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202545) (lf 103364830920736) (lf 70926084202545) (lf 70926084202545)) (lf 3178845))) (node (node (node (lf 900812294652502148) (lf 138548935098396) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228243471) (lf 1008916280579457088) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951382) (lf 7674584199774221926408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833451) (lf 8781388857392947822624) (lf 8523833451) (lf 8523833451))) (node (node (lf 102265051635858) (lf 139650862661696) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023609) (lf 9372026979807314968678) (lf 2023609) (lf 2023609)) (node (lf 6510321745) (lf 8707583855704349605900) (lf 6510321745) (lf 6510321745)) (node (lf 70926084087873) (lf 8191345257408394657840) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53330676293661) (lf 7084333436405832597532) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 12013830180) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449976939) (lf 6493992582353198022670) (lf 7449976939) (lf 7449976939)) (lf 3326251)) (node (node (lf 3825541129) (lf 6862999537914772619308) (lf 3825541129) (lf 3825541129)) (node (lf 15302557896) (lf 999913478498795600) (lf 15302557896) (lf 15302557896)) (node (lf 141303419363505) (lf 103365904662576) (lf 141303419363505) (lf 141303419363505)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 8855274919476792344620) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 1071977665580089436) (lf 1630279) (lf 1630279)) (node (lf 141303419117745) (lf 129754184122416) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1206988891270258692) (lf 105563719991326) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131404458762415) (lf 7896161332227578953792) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 7305703361494888349704) (lf 8120885333) (lf 8120885333)) (node (lf 17114816699) (lf 8707655924293503942688) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129505521691) (lf 16107765872) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564823) (lf 806221308240166920) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 7305649320498383061004) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358772929) (lf 8781541995173441486908) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863954589) (lf 1117002669220626460) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905906333) (lf 13289021510) (lf 139100905906333) (lf 139100905906333)) (node (lf 1007723) (lf 8191093037137563779086) (lf 1007723) (lf 1007723)) (lf 3309873))) (node (node (node (lf 89070240841860) (lf 3375485) (lf 89070240841860) (lf 89070240841860)) (node (lf 3288703013) (lf 9372026947921477763116) (lf 3288703013) (lf 3288703013)) (node (lf 181426532859970) (lf 8707493781512778776584) (lf 181426532859970) (lf 181426532859970)) (node (lf 2023603) (lf 120960238452816) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126824) (lf 9298276011418640646208) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6241869851) (lf 8781587002582412951560) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719069) (lf 8781641058972081029152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 139653010145376) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 806232303625043980) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214430625952) (lf 8191246158425383026700) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3293443) (lf 8707854109065387671632) (lf 3293443) (lf 3293443))) (node (node (lf 811043) (lf 8855211866882985787432) (lf 811043) (lf 811043)) (node (lf 12953575611) (lf 846775146571595802) (lf 12953575611) (lf 12953575611)) (node (lf 138554371768492) (lf 8191291195521168441358) (lf 138554371768492) (lf 138554371768492)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 1080969471201927232) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 8486529190285791756334) (lf 33538124849165) (lf 33538124849165)) (node (lf 184725470445649) (lf 84671522357256) (lf 184725470445649) (lf 184725470445649)) (node (lf 16712114389) (lf 7305649328194964455450) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143619768329) (lf 125356003328046) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080969475564880040) (lf 1117019164847833190) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103053717661) (lf 8190993956846249820172) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985967) (lf 8781496945983028166692) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52228882915343) (lf 8855211858086892765208) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 1071933684510515212) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 9445804899425009385484) (lf 15906676901) (lf 15906676901)) (lf 3211535)) (node (node (lf 99517413531813) (lf 7896071247040891846696) (lf 99517413531813) (lf 99517413531813)) (node (lf 96716463925156082222497824) (lf 1112497970618089508) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17114718383) (lf 96767358402586) (lf 17114718383) (lf 17114718383)) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062946280693858444) (lf 9298239976024551850036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287651155091538) (lf 8707556831907562078216) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 991349) (lf 8707800036183045177370) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 9150621011627589025888) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 9445732855025110859812) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8191210140627843104910) (lf 900812294920142876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 891811142040076302) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098343) (lf 7674539167076483022862) (lf 8121098343) (lf 8121098343)) (lf 3277089)) (node (node (lf 15503515811) (lf 9150611973642008690728) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 1062947930162167856) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084186193) (lf 129753110380576) (lf 70926084186193) (lf 70926084186193)) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (node (lf 828759099802173604) (lf 9150449846254446313516) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15503794375) (lf 1071978769118249054) (lf 15503794375) (lf 15503794375)) (node (lf 1153054011731607728) (lf 114361826410556) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11544002701) (lf 95668786282536) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176731410574) (lf 8855401031261475225664) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 7305757404690416893960) (lf 8120885273) (lf 8120885273)) (node (lf 70926889361469) (lf 7674737335355692335136) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537319477261) (lf 117661971955796) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 806232303356608520) (lf 2023575) (lf 2023575)) (node (lf 70925010214945) (lf 8781388846397831544844) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956250849) (lf 8707800060372300988486) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677893785) (lf 9150611967044938924060) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 14764703795) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429734148749317144620) (lf 8117360104038119899150) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 4094009381) (lf 7084360467899201519662) (lf 4094009381) (lf 4094009381)) (node (lf 1712271) (lf 5682236760618164142088) (lf 1712271) (lf 1712271)) (node (lf 1859795) (lf 140751448047696) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 13423181868) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 1080981571735781462) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357961242) (lf 8781650052977196253192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 9445732852826087604256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 138553766936676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622809) (lf 792710508217499660) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 8117504218126684389388) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 8781650092559614853200) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 900815594260381736) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1062947928685772826) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574823) (lf 8191345238716696985614) (lf 69826572574823) (lf 69826572574823)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 9372026949020989390894) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948553) (lf 103363220307976) (lf 16174948553) (lf 16174948553)) (node (lf 16980549813) (lf 7305703371390492999706) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 138550143057966) (lf 3825410057) (lf 3825410057)) (node (lf 483379) (lf 1135043458961997944) (lf 483379) (lf 483379)) (node (lf 138553499295900) (lf 84671790792716) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445881521099734106334) (lf 8707755005684329529380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357615247) (lf 1008916277895102488) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 12013649934) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927779) (lf 96766553096206) (lf 7449927779) (lf 7449927779)) (lf 3326223)) (node (node (lf 125905424130181) (lf 9150449844055423057960) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 1112511164757819428) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202605) (lf 120956614574106) (lf 70926084202605) (lf 70926084202605)) (lf 3293521))) (node (node (node (lf 110511187370117) (lf 102265050841116) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 8855301948771138011194) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7305631303900850290696) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 6493992592248802672672) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426366930962) (lf 116561118134336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098979476296319140) (lf 9298276029010826690656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690051105) (lf 8781343810401557757964) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590881) (lf 8191246178216592326704) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 18144022470681) (lf 9150341751067296202780) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570745373) (lf 999897533097164814) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584129065) (lf 7305631307199385174030) (lf 7584129065) (lf 7584129065)) (lf 3227941)) (node (node (lf 22542605918217) (lf 9150666016837537234984) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602263833815416992) (lf 1112503470458011718) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657969201) (lf 108862657576996) (lf 8657969201) (lf 8657969201)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 828759099802157192) (lf 1080973873275338796) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399367) (lf 76974940848136) (lf 14027399367) (lf 14027399367)) (node (lf 2023669) (lf 130854501072956) (lf 2023669) (lf 2023669))) (node (node (lf 148437156880390) (lf 13423149096) (lf 148437156880390) (lf 148437156880390)) (node (lf 26941189365801) (lf 9150593972437638709312) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 8117459179931387346952) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419772) (lf 8781541979780278698016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020239958042) (lf 123159664394326) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543145) (lf 891811141637423112) (lf 4362543145) (lf 4362543145)) (node (lf 141302345474257) (lf 8191147079233580695564) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506747171700960) (lf 8707854103567829532742) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 864779649745649816) (lf 8486285987109820284958) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 15839158380) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091621) (lf 8781496933888400261134) (lf 139104396091621) (lf 139104396091621)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 8265006131814288850990) (lf 7315365933) (lf 7315365933)) (node (lf 1958111) (lf 6936615357632695353352) (lf 1958111) (lf 1958111)) (node (lf 8389599349) (lf 140752253354076) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 126455380754476) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 1080987069293920352) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861204) (lf 78074720927756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345000124) (lf 7674638258362913259556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 891789696731340812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 9445669791436188024844) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 9445804936808404729936) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 9297942731852075089960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 846764698862321696) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 8707863079980758712334) (lf 69826438291503) (lf 69826438291503)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 8855274923874838855732) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 122054918258696) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 8781442897289941483546) (lf 991351) (lf 991351))) (node (node (lf 828750302635278472) (lf 123157382692916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 8855401042256591503444) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 103363488743436) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 8191291207615796346916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014166282383) (lf 7896161310237346398232) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 738668407637180430) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720846534) (lf 120955809267726) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277083)) (node (node (lf 8412490009117514285188) (lf 1080973873006903336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 846775148047990832) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584211025) (lf 140747824168986) (lf 7584211025) (lf 7584211025)) (lf 3227993))) (node (node (node (lf 900812293645844612) (lf 126454307012636) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485359) (lf 9298239979323086733370) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615723) (lf 8117306070738196004896) (lf 8389615723) (lf 8389615723))) (node (node (lf 837756402579759250) (lf 131954281152576) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 9150621013826612281444) (lf 1564857) (lf 1564857)) (node (lf 70925010329681) (lf 7305631306099873546252) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926621089889) (lf 8191291214212866113584) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 53330676293663) (lf 8264916049926136627228) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 12013748250) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621357445350457384) (lf 8707583856803861233678) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3195179)) (node (node (lf 31338833158153) (lf 8486285994806401679404) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674953) (lf 1062958375723958342) (lf 15369674953) (lf 15369674953)) (node (lf 132507192107217) (lf 129753378816036) (lf 132507192107217) (lf 132507192107217)) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370924) (lf 9150593961442522431532) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114362699792520) (lf 7305541231908302716936) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007219) (lf 122059079008326) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 8855473088855513284672) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248956256280) (lf 9445624753240890982408) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 141304224768221) (lf 8781587015776552484896) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914386186381) (lf 126458870415456) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 1071955126732570632) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564942032) (lf 8117414146134136815628) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482770504547611443392) (lf 8781650087062056714310) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1008911880453079192) (lf 9372026940224896368670) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 16577839214) (lf 8523341883) (lf 8523341883)) (node (lf 138554573168868) (lf 8707754993589701623822) (lf 138554573168868) (lf 138554573168868)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1026930677881012270) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8190993954647226564616) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 130857722298476) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 102266258800686) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 1035953272043389028) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 6936615359831718608908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165851) (lf 139654889193596) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004373065261234) (lf 936847138179645452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693605) (lf 8707863078881247084556) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8781713150650979549278) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 9297969753449839362088) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 1062947929088426016) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192058031) (lf 9445795893325266255886) (lf 132507192058031) (lf 132507192058031)) (lf 3244363))) (node (node (node (lf 1188972292462395396) (lf 123155503644696) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 8855301945472603127860) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 6493947543058389352456) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 8707755000186771390490) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278472) (lf 138550545711156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538930286629) (lf 8855464093750886432854) (lf 33538930286629) (lf 33538930286629)) (node (lf 12913288357932669026390) (lf 122055186694156) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70927023841345) (lf 8191345250811324891172) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 9150548914451132366872) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 846754799298174990) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870067985174806694) (lf 140747018862606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440927)) (node (node (lf 3154452519) (lf 8855446054063609479208) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 936847140595564592) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856716849) (lf 108862389141536) (lf 62129856716849) (lf 62129856716849)) (lf 3195229))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 1035937878343729216) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 8117306057544056471560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833435) (lf 7305703374689027883040) (lf 8523833435) (lf 8523833435))) (node (node (lf 102265185853586) (lf 14362935382) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564851) (lf 9298276037806919712880) (lf 1564851) (lf 1564851)) (node (lf 8657838173) (lf 8781370831999322030092) (lf 8657838173) (lf 8657838173)) (node (lf 116061638501487749844697152) (lf 8707854091473201627184) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 10625756950164884652056) (lf 8855247889082935050268) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 12013928496) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 6936714440123032567822) (lf 8255283307) (lf 8255283307)) (lf 3178801)) (node (node (lf 97318121824421) (lf 7084360466799689891884) (lf 97318121824421) (lf 97318121824421)) (node (lf 14228717700) (lf 1112511167710609488) (lf 14228717700) (lf 14228717700)) (node (lf 132507191877809) (lf 108863462883376) (lf 132507191877809) (lf 132507191877809)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 101716168319113) (lf 9297996777246626889772) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387742274) (lf 1153042462899437660) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1153054011731837136) (lf 130853695766576) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 94568470126724) (lf 123155906297886) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 8855392024062220468288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167513) (lf 7674638242969750470664) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 8781442900588476366880) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 16644636792) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023615) (lf 806222407751811080) (lf 2023615) (lf 2023615)) (node (lf 8657838161) (lf 7674584201973245181964) (lf 8657838161) (lf 8657838161)) (node (lf 141304224751809) (lf 8781641074365243818044) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 106113677910169) (lf 9298167905236374257692) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 16577511494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613)) (lf 3326257))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 4094042157) (lf 9298276000423524368428) (lf 4094042157) (lf 4094042157)) (node (lf 1712327) (lf 8781280757807751200776) (lf 1712327) (lf 1712327)) (node (lf 2056419) (lf 122059750096976) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 95669054717996) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 9372062987713613070400) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087635) (lf 8191345235418162102280) (lf 6376087635) (lf 6376087635)) (node (lf 141304224653533) (lf 9445723845626832846880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719763613) (lf 126459138850916) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711688377) (lf 806234502648332300) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 8707754992490189996044) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 8781641085360360095824) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 9150359772062875484200) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 891811142845382682) (lf 12953575599) (lf 12953575599)) (node (lf 1957999) (lf 8707800029585975410702) (lf 1957999) (lf 1957999)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 1026943867054456899) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 9150611976940543574062) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470445649) (lf 87970057289736) (lf 184725470445649) (lf 184725470445649)) (node (lf 16712114357) (lf 7674584209669826576410) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910025) (lf 126455514972206) (lf 1677910025) (lf 1677910025)) (node (lf 1080969475564863656) (lf 1117024662405972080) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 138553499295956) (lf 8707502790911056789516) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304358985951) (lf 7674737337554715590692) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 52228882882575) (lf 9297933715856727310360) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 84671925010446) (lf 16443547813) (lf 16443547813)) (lf 3244303)) (node (node (lf 95119098552453) (lf 8265006128515753967656) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 936847139790258212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1144046262788341934) (lf 103364428267546) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3211601))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 9298276004821570879540) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832804051) (lf 6051252706886319079432) (lf 14832804051) (lf 14832804051)) (node (lf 1056889) (lf 8781587012478017601562) (lf 1056889) (lf 1056889))) (node (node (lf 10404224882845128286226) (lf 136351925076026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 9150666047623862812768) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510338141) (lf 7305604284502109274124) (lf 6510338141) (lf 6510338141)) (node (lf 70927023743041) (lf 9445804912619148918820) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140627843072142) (lf 8412471988117571960860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33538661785629) (lf 1112497969141694478) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584145449) (lf 6051252710184853962766) (lf 7584145449) (lf 7584145449)) (lf 3326241)) (node (node (lf 15503581351) (lf 8855473075661373751336) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 1071955129416925232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084186161) (lf 130852622024736) (lf 70926084186161) (lf 70926084186161)) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 792726454291169416) (lf 9298023798844391161900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512007) (lf 1153051258992459884) (lf 13490512007) (lf 13490512007)) (node (lf 1153054011597390000) (lf 120958896275516) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 94568470126724) (lf 98967321215016) (lf 94568470126724) (lf 94568470126724)) (node (lf 8781505959783715618958) (lf 9150548936441364922432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967253) (lf 8117414143935113560072) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366109) (lf 8117459193125526880288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 123159530176596) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 806234502379896840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490653) (lf 7305703363693911605260) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 8781587036667273412678) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863938201) (lf 9150620974244193681436) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298010295745849426076) (lf 14765416540) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788193594314407980) (lf 8191147080333092323342) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 9297969756748374245422) (lf 3020201997) (lf 3020201997)) (node (lf 1827015) (lf 5903597689503081414664) (lf 1827015) (lf 1827015)) (node (lf 1859763) (lf 122060555403356) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 117659287601196) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1117010368754810966) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 9445732839631948070920) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8781713116566119088160) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853224602) (lf 131956831289446) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9150449853405299277976) (lf 846753699786547212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789603) (lf 8191291194421656813580) (lf 15369789603) (lf 15369789603)) (node (lf 3211529) (lf 9445732879214366670928) (lf 3211529) (lf 3211529))) (node (node (lf 55528357437477) (lf 8264925063722461151272) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 1071955127940530202) (lf 12819325087) (lf 12819325087)) (node (lf 62129856897071) (lf 8707854072781503954958) (lf 62129856897071) (lf 62129856897071)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 9298276001523035996206) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 108860778528776) (lf 16175079633) (lf 16175079633)) (node (lf 16443547861) (lf 7674638252865355120666) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598984) (lf 139649654702126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417827) (lf 1144050658216755320) (lf 417827) (lf 417827)) (node (lf 138553297895580) (lf 87970325725196) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 8781541981979301953572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282395) (lf 1035937875659374616) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 16577052686) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913024071) (lf 103363622961166) (lf 6913024071) (lf 6913024071)) (lf 3424537)) (node (node (lf 125906229502117) (lf 1008916278968844328) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 1062947929356861476) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856946257) (lf 122056126218266) (lf 62129856946257) (lf 62129856946257)) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 9298023806540972556346) (lf 3288719399) (lf 3288719399)) (node (lf 5839151175) (lf 8191075019440519381000) (lf 5839151175) (lf 5839151175)) (node (lf 136905708437688) (lf 6936714450018637217824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10404369013426501148690) (lf 117660629778496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098981675319574692) (lf 9372063005305799114848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338129) (lf 6051252709085342334988) (lf 6510338129) (lf 6510338129)) (node (lf 70926889590849) (lf 8707755012281399296048) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342749213) (lf 6641602571436743295004) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 1062947927880466446) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8120999977) (lf 7674566188674247294990) (lf 8120999977) (lf 8120999977)) (lf 3309861)) (node (node (lf 2751782921) (lf 9372026945722454507560) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 990900781685899334) (lf 581699) (lf 581699)) (node (lf 7583965233) (lf 114360215797796) (lf 7583965233) (lf 7583965233)) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959808045) (lf 8855392013067104190508) (lf 3959808045) (lf 3959808045)) (node (lf 13490512009) (lf 6051162634893771505672) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 140750105870396) (lf 2056437) (lf 2056437))) (node (node (lf 148437157003279) (lf 117659019165736) (lf 148437157003279) (lf 148437157003279)) (node (lf 35737416622125) (lf 9298167925027583557696) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272724) (lf 8191246156226359771144) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658288700) (lf 8117504229121800667168) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223397517) (lf 126458199326806) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543129) (lf 936847137911209992) (lf 4362543129) (lf 4362543129)) (node (lf 123709890896033) (lf 8707655913298387664908) (lf 123709890896033) (lf 123709890896033)) (node (lf 9482770506747171700928) (lf 8781641079862801956934) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1008894837821505688) (lf 8855220868584682405918) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 16577822828) (lf 4362592287) (lf 4362592287)) (node (lf 132507057823917) (lf 7674737325460087685134) (lf 132507057823917) (lf 132507057823917)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 7315234829) (lf 8486367060699206123566) (lf 7315234829) (lf 7315234829)) (node (lf 1826959) (lf 7305550239107557474312) (lf 1826959) (lf 1826959)) (node (lf 8121131093) (lf 129757271130206) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429659287) (lf 131952938975276) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 1117015866312949856) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839366271999406669852) (lf 5903597691702104670220) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513899808129212) (lf 8117360116132747804708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18144022454295) (lf 139654083887216) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 891811141905858572) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693667) (lf 8191345237617185357836) (lf 7315693667) (lf 7315693667)) (node (lf 3326217) (lf 8707863122861712195676) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608610) (lf 9371729708147047514152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 891800691847618592) (lf 17114325151) (lf 17114325151)) (node (lf 13503584177088541573222) (lf 8781650056275731136526) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342663))) (node (node (node (lf 1122313) (lf 13423018008) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 129751499767816) (lf 6107586579) (lf 6107586579)) (node (lf 1040503) (lf 8781496940485470027802) (lf 1040503) (lf 1040503))) (node (node (lf 87971199107208) (lf 125356405981236) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466531) (lf 9150548947436481200212) (lf 1466531) (lf 1466531)) (node (lf 69825364451415) (lf 108861046964236) (lf 69825364451415) (lf 69825364451415)) (node (lf 2105473) (lf 8707800041680603316260) (lf 2105473) (lf 2105473))) (node (node (lf 122608365609119) (lf 8265096191712208519192) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 806234502782550030) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720846502) (lf 122055320911886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293467)) (node (node (lf 8412526037914533249156) (lf 1117002670025932840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 891811144321777712) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584210993) (lf 90170691190816) (lf 7584210993) (lf 7584210993)) (lf 3277145))) (node (node (node (lf 7379454317793297612932) (lf 131951865233436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 9298276008120105762874) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038389123694614) (lf 6936714436824497684488) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615707) (lf 8191093047033168429088) (lf 8389615707) (lf 8389615707))) (node (node (lf 86871888846994) (lf 136352327729216) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515687) (lf 9150666049822886068324) (lf 1515687) (lf 1515687)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926621089857) (lf 8707800048277673082928) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 35736342732825) (lf 8855211860285916020764) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021037) (lf 12013797408) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621361844068073512) (lf 8781370833098833657870) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3244331)) (node (node (lf 2751766537) (lf 9150368781461153497132) (lf 2751766537) (lf 2751766537)) (node (lf 14295834757) (lf 1153030368271532102) (lf 14295834757) (lf 14295834757)) (node (lf 132507192107185) (lf 130852890460196) (lf 132507192107185) (lf 132507192107185)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 9371954890327439704108) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 7674476113383164837896) (lf 745539) (lf 745539)) (node (lf 2056439) (lf 129755660517446) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 9150666030031676768320) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376104027) (lf 8117504215927661133832) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 9445669802431304302624) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 1153019920025387016) (lf 12416622745) (lf 12416622745)) (node (lf 1013431976714698912) (lf 8781496932788888633356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9482761497348356702400) (lf 9445732873716808532038) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1008911880453062808) (lf 6420241649148895789096) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228243487) (lf 17181335680) (lf 4228243487) (lf 4228243487)) (node (lf 1135039063399366828) (lf 8781541969884674048014) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195197))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 1035937877135769646) (lf 33538393350157) (lf 33538393350157)) (node (lf 184725470445649) (lf 8707502788712033533960) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566517) (lf 140753327095916) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 1080989268317175908) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218709) (lf 7305550241306580729868) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023726687) (lf 7305757420083579682852) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022421519) (lf 6346382606463792283672) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 990890333708189708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676963) (lf 8781650055176219508748) (lf 15906676963) (lf 15906676963)) (lf 3293453)) (node (node (lf 95119098552483) (lf 7084387486198430908456) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 806241101328810020) (lf 70922862567473) (lf 70922862567473)) (node (lf 17114734831) (lf 9445804900524521013262) (lf 17114734831) (lf 17114734831)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 131951596797976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 9298023803242437673012) (lf 130304812884109) (lf 130304812884109)) (node (lf 117661972979858) (lf 7305604282303086018568) (lf 117661972979858) (lf 117661972979858)) (node (lf 2089207) (lf 8781541976481743814682) (lf 2089207) (lf 2089207))) (node (node (lf 101165808427144) (lf 105565599039546) (lf 101165808427144) (lf 101165808427144)) (node (lf 64325524299813) (lf 9150666042126304673878) (lf 64325524299813) (lf 64325524299813)) (node (lf 12913153249393756520478) (lf 129751768203276) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023808625) (lf 8707854084876131860516) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7010483411371519295630) (lf 9150593950447406153752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 846775145766289422) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584145509) (lf 6051225688587089690638) (lf 7584145509) (lf 7584145509)) (lf 3490079)) (node (node (lf 11745435815) (lf 9371954888128416448552) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 936845487502917680) (lf 141300197695649) (lf 141300197695649)) (node (lf 8657969261) (lf 114359947362336) (lf 8657969261) (lf 8657969261)) (lf 3244381))) (node (node (node (lf 147336437276676) (lf 94568603549726) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524477583) (lf 1080973874617516096) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553853078) (lf 8191093033839028895752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523833403) (lf 7674638256163890004000) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 15034024032) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 9372063014101892137072) (lf 1466535) (lf 1466535)) (node (lf 6510321697) (lf 9445453618654073847820) (lf 6510321697) (lf 6510321697)) (node (lf 141304359002361) (lf 8781641067768174051376) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10625756967207516225564) (lf 8855274910680699322396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 12616958003) (lf 139101174472877) (lf 139101174472877)) (node (lf 893035) (lf 7305649321597894688782) (lf 893035) (lf 893035)) (lf 3211569)) (node (node (lf 92919941079177) (lf 8855247897879028072492) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302459524) (lf 1062963873282097232) (lf 15302459524) (lf 15302459524)) (node (lf 141303419347153) (lf 114361021104176) (lf 141303419347153) (lf 141303419347153)) (lf 3195245))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 101716705222793) (lf 8265006130714777223212) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468220762288046086) (lf 1062971569863491678) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1153054011731837104) (lf 140749300564016) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10470137988) (lf 131951999451166) (lf 10470137988) (lf 10470137988)) (node (lf 1071961176731410598) (lf 8265105220901695832128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 8117360100739585015816) (lf 8120967255) (lf 8120967255)) (node (lf 70926889492573) (lf 7305757417884556427296) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237069837) (lf 16913072252) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 12013600776) (lf 1368215) (lf 1368215)) (node (lf 6510223393) (lf 8191093036038052151308) (lf 6510223393) (lf 6510223393)) (node (lf 141304224686305) (lf 8117504250012521594950) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 123705863954585) (lf 9371954881531346681884) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 13960110160) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68727060930667) (lf 7305703364793423233038) (lf 68727060930667) (lf 68727060930667)) (lf 3375413))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 3288702989) (lf 9372062976718496792620) (lf 3288702989) (lf 3288702989)) (node (lf 1827025) (lf 9445363544462503018504) (lf 1827025) (lf 1827025)) (node (lf 2056403) (lf 129756331606096) (lf 2056403) (lf 2056403))) (node (node (lf 945853788618670227) (lf 102266124582956) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11216124835161333661736) (lf 1008923977697722454) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8255168603) (lf 8707854069482969071624) (lf 8255168603) (lf 8255168603)) (node (lf 141304224653501) (lf 8707863089876363362336) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 131956697071716) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 792710503654096908) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 8781541968785162420236) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 9445723872015111913552) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 9371720700947792756776) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 936847139119169562) (lf 12953575583) (lf 12953575583)) (node (lf 62129856929895) (lf 8781587005880947834894) (lf 62129856929895) (lf 62129856929895)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 1080987063388209219) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 9150620984139798331438) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470445649) (lf 90169080578056) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980549861) (lf 8707601877799440515098) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188937) (lf 131953073193006) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466419) (lf 1135039060915486832) (lf 1466419) (lf 1466419)) (node (lf 123160135106716) (lf 8781289767206029213708) (lf 123160135106716) (lf 123160135106716)) (node (lf 141304358887647) (lf 8117459195324550135844) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86441664369572614550798358) (lf 7896071238244798824472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 1153019920293822476) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 87970459942926) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260687)) (node (node (lf 125905692598437) (lf 8412580081105698816040) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 990890335318802468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 108861986488346) (lf 1974385) (lf 1974385)) (lf 3244369))) (node (node (node (lf 110512261111943) (lf 94568469331996) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 7896071256936496496698) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482325) (lf 6493974564656153624584) (lf 16443482325) (lf 16443482325)) (node (lf 140754200477940) (lf 8191345245313766752282) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10404368998033204142098) (lf 138550948364346) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9002857885867424759972) (lf 9298240000213807661152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690051153) (lf 7674539165976971395084) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023611969) (lf 7674737344151785357360) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140077751713934) (lf 8486258964412544385052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 936847138313863182) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121016361) (lf 6493974567954688507918) (lf 8121016361) (lf 8121016361)) (lf 3178789)) (node (node (lf 8486285992611741450374) (lf 9150620980841263448104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 891816092325429308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722499121) (lf 96768029491236) (lf 62129722499121) (lf 62129722499121)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 9371810775139363586092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 1153052358504087662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007733) (lf 122058407919676) (lf 1007733) (lf 1007733))) (node (node (lf 1171471) (lf 102265856147496) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9298122889031309770816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256153) (lf 8781496930589865377800) (lf 6510256153) (lf 6510256153)) (node (lf 68726792364093) (lf 8191246169420499304480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384602653) (lf 131955623329876) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 806241099449761800) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212065) (lf 7674638245168773726220) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303956119745) (lf 9445669823322025230406) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123708011454621) (lf 6420223629252828135454) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 14764925020) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788191944845590572) (lf 7305757407988951777294) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 7084387489496965791790) (lf 7315234853) (lf 7315234853)) (node (lf 1958087) (lf 6051171642093026263048) (lf 1958087) (lf 1958087)) (node (lf 1728691) (lf 129757136912476) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 123156845821996) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 1144031966519083094) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057755) (lf 8781713103371979554824) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 9445804910420125663264) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651873420) (lf 136354877866086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1531963) (lf 846775145632071692) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 8707800028486463782924) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 8781713142954398154832) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 8412499016312405999656) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 806234503990509600) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 8781641049076476379150) (lf 69826572574767) (lf 69826572574767)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 92369177608216) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 7084387492795500675124) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 114358336749576) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 102266661453876) (lf 88520954929289) (lf 88520954929289)) (node (lf 417811) (lf 1144052857240010876) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 9445624768634053771300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326811) (lf 1080973871933161496) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 806229005224329230) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927751) (lf 108861181181966) (lf 7449927751) (lf 7449927751)) (lf 3162395)) (node (node (lf 6641602578041397330052) (lf 1026930677478359080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 1071955128611618852) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946225) (lf 129752707727386) (lf 62129856946225) (lf 62129856946225)) (lf 3375445))) (node (node (node (lf 756688309476966532) (lf 13423050780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228259887) (lf 1035937877941076026) (lf 4228259887) (lf 4228259887)) (node (lf 6376054855) (lf 8707583853505326350344) (lf 6376054855) (lf 6376054855)) (node (lf 140754200477880) (lf 7305649331493499338784) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838175) (lf 6493974566855176880140) (lf 8657838175) (lf 8657838175)) (node (lf 70926889525345) (lf 8781541988576371720240) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 53328528793629) (lf 7084324429206577840156) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 1071955127135223822) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121098281) (lf 8117288046444081840142) (lf 8121098281) (lf 8121098281)) (lf 3326245)) (node (node (lf 26940786647049) (lf 7084333445201925619756) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 999907980940656710) (lf 680003) (lf 680003)) (node (lf 70926083956785) (lf 120957285662756) (lf 70926083956785) (lf 70926083956785)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 1342104577880981538) (lf 8855401020266358947884) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455614601) (lf 6493884492663606050824) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 114362497499206) (lf 2007267) (lf 2007267))) (node (node (lf 1215997190170861574) (lf 123156577386536) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688749) (lf 9371954901322555981888) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549291054145634328) (lf 8707754990291166740488) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672121417788) (lf 8191291205416773091360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638235) (lf 131955757547606) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 990890333439754248) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 8781442889593360089100) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770506747171569856) (lf 9445723866517553774662) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8265006124671624773784) (lf 9371729702649489375262) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 15972810803) (lf 8523358271) (lf 8523358271)) (node (lf 139104396091565) (lf 8117459183229922230286) (lf 139104396091565) (lf 139104396091565)) (lf 3391803))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 8855301942174068244526) (lf 33538393350181) (lf 33538393350181)) (node (lf 1958031) (lf 7674485120582419595272) (lf 1958031) (lf 1958031)) (node (lf 8121131061) (lf 130856782774366) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546515) (lf 136350985551916) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 1135030264822464608) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492374438441861148) (lf 6051171644292049518604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 8191147092427720228900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022454287) (lf 138555109113976) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 891789700019830796) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 8707854071681992327180) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178765) (lf 9445732885811436437596) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 6862999535715749363752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 891811143248035872) (lf 1581121) (lf 1581121)) (node (lf 13503521126143666995246) (lf 9445732842930482954254) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3162443))) (node (node (node (lf 9740061028098481635332) (lf 116558433779736) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 7896071253637961613364) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 130851011411976) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 7674737332057157451802) (lf 974951) (lf 974951))) (node (node (lf 101165808427158) (lf 131953475846196) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466515) (lf 9150593983432754987092) (lf 1466515) (lf 1466515)) (node (lf 52232909938719) (lf 114358605185036) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841401) (lf 8781587017975575740452) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 9150539907251877609496) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 738668412200583182) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108012517094375590) (lf 129751902421006) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326235)) (node (node (lf 8412526040113556504708) (lf 8486466136592473571368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 1112497971423395888) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084202577) (lf 96767761055776) (lf 70926084202577) (lf 70926084202577)) (lf 3490139))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154436111) (lf 963880284305670208) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 7305649318299359805448) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 8707601881097975398432) (lf 8389615675) (lf 8389615675))) (node (node (lf 102265185861787) (lf 138551351017536) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515671) (lf 9150666050922397696102) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 8191075021639542636556) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926620958785) (lf 8781587024572645507120) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53328528777241) (lf 9297933718055750565916) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 11006271524) (lf 106115557138605) (lf 106115557138605)) (node (lf 1621361844068057128) (lf 9445453619753585475598) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3309867)) (node (node (lf 3288670217) (lf 9371729710346070769708) (lf 3288670217) (lf 3288670217)) (node (lf 15369576581) (lf 990906279244038224) (lf 15369576581) (lf 15369576581)) (node (lf 141303419363537) (lf 140748495257636) (lf 141303419363537) (lf 141303419363537)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 8855473077860397006892) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876611) (lf 8117197971152999383048) (lf 876611) (lf 876611)) (node (lf 2023651) (lf 130855172161606) (lf 2023651) (lf 2023651))) (node (node (lf 5570256915) (lf 136350717116456) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 9298239982621621616704) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869907) (lf 8191291192222633558024) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180221) (lf 8191345248612301635616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 806222408020246540) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 7674737324360576057356) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 8781713137456840015942) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 7084324435803647606824) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 806234503587856410) (lf 8523341871) (lf 8523341871)) (node (lf 131957302001836) (lf 9445624756539425865742) (lf 131957302001836) (lf 131957302001836)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (node (lf 59927477755949) (lf 1117002670428586030) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549364817) (lf 8781289765007005958152) (lf 22549364817) (lf 22549364817)) (node (lf 16980582645) (lf 140753461313646) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 13423198254) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 1117018065336205412) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890928797) (lf 7674485122781442850828) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711704186634747966) (lf 8117414159328276348964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 34636831121423) (lf 8855193843688383250456) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126003273486450842) (lf 1112511163147206668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789605) (lf 9445732841830971326476) (lf 15369789605) (lf 15369789605)) (lf 3326221)) (node (node (lf 125905424130211) (lf 9297996775047603634216) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 846775147242684452) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175194287) (lf 87971265249306) (lf 16175194287) (lf 16175194287)) (lf 3293515))) (node (node (node (lf 1188972293469052934) (lf 136349643374616) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 846773498580074636) (lf 1035937877538422836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 7674539163777948139528) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 8117504225823265783834) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 9298239994716249522262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12913288357932669026334) (lf 130851279847436) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023808609) (lf 8781641061171104284708) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191075032088930599054) (lf 8855464059666025971736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221912093) (lf 846754803257671694) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121016421) (lf 6493947546356924235790) (lf 8121016421) (lf 8121016421)) (lf 3178785)) (node (node (lf 15503532199) (lf 8486529186987256873000) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 990890336124108848) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584194641) (lf 120957017227296) (lf 7584194641) (lf 7584194641)) (lf 3277149))) (node (node (node (lf 147337511018500) (lf 95668115193886) (lf 147337511018500) (lf 147337511018500)) (node (lf 131403519221927) (lf 1117002671636545600) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 8707601867903835865096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 8117360113933724549152) (lf 17114833147) (lf 17114833147))) (node (node (lf 18143888236557) (lf 15302459492) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 9372081028500401651824) (lf 1466519) (lf 1466519)) (node (lf 70925010313297) (lf 6493992581253686394892) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358904033) (lf 8707863098672456384560) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10625756967207516209176) (lf 8265006121918684200988) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 12617932860) (lf 103915996946589) (lf 103915996946589)) (node (lf 909419) (lf 7674584203072756809742) (lf 909419) (lf 909419)) (lf 3244337)) (node (node (lf 97318121824393) (lf 9297969755648862617644) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554284164) (lf 1071971072536854608) (lf 125358554284164) (lf 125358554284164)) (node (lf 141303419347121) (lf 120958090969136) (lf 141303419347121) (lf 141303419347121)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p32649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4206025830ca0ff15e42dc507d8a9e15c283dc123137d1cfe013873e8e6b1e7c39a50798cca2ad239fc07d00f31cfc3cf87cd088101de03b801700f141de34784b6a0eb00f48075073819213f40bf4f65807a41720ecc2ef0c223d943c841d183b2006c0e8507182ae0c32837c0050016015a3b1c7770ea91d4641087508e631cc43b147618ec205fa836c1f700bd41ae396873990421ce2834c1c70419419e064906581aa2172831c3c11c29399e01b83fc867b0b4c19e4ce99cce34d40848ce89ccf04140888e66a0c31a3c2c64f79804e07dc03f8f79054d417e0fb8890a0bb032402c505b91f223bc36f88f48a07140c25b5059800a086282bc3bb05491e163cf8784a0ab07dc7b54815902a1842829c0eb001e0872828c01f03a5413e00f81ce8ebb1fc43ae504d8192214a825c5330b151cc64068730a093032402f5047827613c4064817aa08b12d43fec7db0f8901863fe88210f89017e030800100bd410e060819aa0830c0c1f0472f8e5e206c3bf47d1903a1f4219dc2d306751d3e3a7881f0ebd40fe3e687658f3e1d927e9c6611fa540f61dd817ca07700bc068820500f140e6148828904e222927f3c681067526fe01680868f3b20843ce49bb937e0d144dd47719fce1dc281bc32307c140d67bb87faa067099445a50318f3e1cfa817c80d0ec540b63be82a4a0571dc440f877a8fb720843ed447b8cc211ea814c33111cd409e2838446a04b142c22350238c921ac2810c10f096d407e0858080a03b1cfc3cf87cd088d406e0918086a033009c03f5017888e0a9c80ac7830f95404e17e862d0aa94046092819c85b30b640ea500f804e016a806c5071d191d4e4068752a01707c47bf5009a00601fa803c24b05751f8640187e0a00b0b5c16a8022a0073d2c2c6500183ee224a7ffc4f90a0e3a7a7fec4f91a693df601381f71ef91e0e3f687829e4f3ff479384ed09f23cda793cffd1e4e13947964ffd89de141427d8f209ff700640464ff982a2054c1864ff780620ff27fac501088d3fce7a5858a90071fb44014ff1817211e27dac65d075e3ed2367c65d0d9d3fbe33886550db216bc35f4fed85a20c74174433985a60ce27f5c12508d13fa602c87418e823f9e40f872a9fcb0bdc17981669fc7143c265482f807601fc39c88210e5a01623e0c7c108451e5603f843f0eb31cfc3cf87cc86730eb419c41138f2a20bc3ac81129fc3206c3974f8b8cb63e2a337c65b0cdd3f7e190806e9fbb1d0c7edc8210ff91c061d4870107d120b605880d686670b2c1994669905e20b2194c65b065219a27ecc4a90286039a7ebc18f07cd3f563d587fa9fa7115c23d4fd18f5e206c3a24fcf8fca207c3e147a78f4e1ea4415478b903a1e2a7e6c82f0f293f2e0ee828505e6082a335c65b065219aa7e4c65b0cd117662f785e50bb23cba7c3c65b0cd51e3631386b282c7191c0b1475b828e0bbc7c3875a8e4f1c9c3c642e185920b827e3c65d0cfe1b2a7e2c2d106f20c6432582e89f87050c6df4fc18b2e1ad2176c2d105d93efe168831905d13ef62ca81d49f7703fc6e241638b261ac20afc15f0606058a7dccdc5020e38327dbc64b0d65204e32d8645063e19a2394c729102618423d1c52b0aad1e263d188270f113ed634186ce8f1f1ca43c782ee8b7707942dd85588e9b1d3440e87a49f67193c17547a18f420f0a7a2c2d31e890b9e16882e685d70b441754fb1845a08bc68a4f458d063d127d7ceb9046a33fa7d6c2351f5715f42c6428b8cfe1b32144c28906020a2a35cc0af01b1079e0d281e685cb0b4417246b58d72185435a4fa985a61a0419f4fa78cc202d422b84789f4b196c32089569f47191c35b8fa18c4a151a7cfc2d306713e6e32d8f9a9ebb192435b43c987260f244e5c2ef1eba1e824acc65b12b1270632f81e30a5e15521f5c9cb1386120c4e040dd8c2a189c23440d581ba0bdc06a43e787d60bcc1f34f9d8d4a1c742628f9b8652190c3364f99952e2ba437a8aec9f2f0bcc180820e95f72a7457d86db15f93e560918f93806a021a503ca070dc228723fcc3270421055606d815506191c9639287f89f23096c01980889f1f0c841088f8d86020f8a7c5c3250cdd3e2601a83fc9f0f20743c9495d8cb625727c2c03501112576194866e8feb15dc3fe88210fe9256e12680888427077c2ac420d841a0bd41094957865219b24aac95512ae256c240895c9f070cac3374959865619b24aac95312b2120c4aa4953890e12344a94f818c82199a7bfc02b04723df603f8f7b85463de639c88210ef93dde40f87708fbf20343ef4f75805207d402d47778e4a1dda3b6c7ed0ed91dce41087729ee7010c7b8c27501251d9e7aa87669edf024c7a6cf4d0ee53d260158f4900fd3db60f78f6b807a016a7b4c57f04e60862335c63f0cd53d9e193820a9ecb209c40a47ab903e1eaa7b1c76910421cb27b0c5cf0b153d7e2be858a9ebb20bc3c74f5b840601ca7acc771103e1cda7abc043012528462a78a109eab207c3a04f53819e0c327a8c81f0e9d3d3e3a88f4d90421d0a7a5c8030fda1cf27a4c1b70e761dae40d876a9e8f14ec2c54f45875e0d0219ec3af0d060cf20e5c1bf0396008a79ec0b508f610b479e4f438646062c06b49e79e862bdc2b589e69e8715742b089ea9e8315745624f3f83be155279ec0b508f107160de81c50045) (ReplayFast.packedGroup 6 0x128c3db51b5854602548d9cf550ef546c6296852b004610442168ff0a35f143426551ad84e23d547bb8f712357002c8c851a9885a3e9a412c2291049469e22f8496a1e743cc07551a588363e228d1cf63036d468623784dca33f07a415f519d90061e4a8cdc57d0f21466602180908f731ebc3dc51978e9645828b3c0c922cd46562be87b6a32709d404a51918afa08a410c518f8afa08628c6c32f04391e7e07c879f01e9462e08e8086a31309ec7ab5187860e0a1a8c2c27b1ede42c28c1c2550111460629e85410c6145fe85d91610e961f8a8bed0b11e9a3d5a8bdc13712a5459e01d9166a2f311bc5554f618af23d82323c6470a8d45de07f84a9027613743f387e90ea21ebc0738009080d45d61d5833aa2e71cdc3d5873d0eee427c0058f68a10b011c8425171890a05ea877c02f008e3d6a85dc4eb21dd1e6e7b2803d08de42ea308c3330f3618428b7c13b0952039a8b6c57f043141c60ac9070a2d7093c0e8474f894604dc073874f02f5435e251813721ae039a8b4c01f03a9459e0a084f122c245960bd902f0e8d458e3958f5522c30504048479f875a1e7a893c543224d457e0fa8f6aa2bb032484b515b89d212ca8acc27101251c8e3bb8722a2af096c019808ca2ab09540455153847201fa8a8c46f2289453e237914d8a9e2aa28a5c321041545260a18094901b10bc40647dd88de432c3ee9144a28f145c2654a1f8a9e287a8a2c54f0809450e39c807ea123199484851418c9e0bb289fc5ff227b1a942d0513b845a42c289cc0310a86093c101840103a2074c328801f00de034417447dd8f5e1f7289bc46f080d42c62bf81a1216144d61139018a26715fc3db51318b3e168c352860a80af42cc3a08056a25f0834449512d8042074a895c5431ccd41ae80c906b201d3d260058f48a2530eac3cf5127849e43d2892c1430121448e23788faa2431eb488fc7390105436e01890daa23b16dc404880b0ee61ebc7b4800b0811446e023818102a6054488cc81b00dd445e352859a902b1cf439b87771eaa205288ac4150a863fda889c02b0342020c7ac8f68901b0134018841521b63fdc1fd80730a7a07fc2aa880ca22343f43a187390101443e18d865105d1443612a8f84a2171cdc0415109806e150c20051078e3a1c6c882c67f0da5440e1d786830da544062ea8f7ca1ff14ac2aa50fd84e23d5a87dc27b106d43e67ac8218a1ef1a1425c50f58bea167a879c75308453fb63288feca1e3128c07550ef893a12d27a9c0d11ea5432e24e90caa1db40c403e480d901a1042875c4dd21d31fac3d850e78a82168c32484008aeb15d40d68570906b1d7441a86c0a1cb192435950e38f561caa870c54321bf168c2618400a1bb116405350db882a013403840bb816e02ec01150d99eaa024286bc7530e8e024286ac0971e9a0862869c769036d434634385e50b21433e00e8070a19b068410c50cb89ca12d2864c71f0e56016a863c3fb218b19342a350c38a66117c20050c1809a008a85fc6870bca163285ec271217a1d0c04950bd8ee615f413887b70026086285dc72b0f56101a412c2711ede209285ad0b5043142e6840806ea16f40d42c550b58ef21f02859c03b1ee142c613d821893970c544e550af87be17e416150ad8b1a42ae21084b6a15314fc2a286309397272c1e350a7819e206a852c031009a105403950a385de20ca850cf51094603ac0088790a13f153c204509d8812426e2db9099901e1eca842c02f2109425e01d8058a10b080c0374fe7879642127a0c02700f93cf6237881892a700ec04848398482406241bc03b0125209e03f8001012520962be8271043520860a18fd9103f0024048481d8af209d42dc481b83fe081c18648198086101a40bc03b0e6e3d5404948158126002c10c415581620552406c4571e79201e1118fb08fe3124c4a944758cb211d2360c6550d811afe32a86be880b0fb4202440987da10223d4c55f1e810b7e16482de880f0fb4203479f85a63f9a3cdc7a90f350bbe40e82ee8ef31e7c3bc476f8f3e1dba3abc79f0ead1d2e3cf874a8a53208429447b790421eda00ac82100291da6410876889571fc425547f7904e20523f9c82710491e5e41387968fdb1fb441c47e5901a20da3eac80d0fa91f5e40d87f68fa7206c3e947af90361eba3c8c81f0f211c7e40f871e8f7f207c40347bd903e1f92308c8190c211eee40b86108a531fcc29444ab8fae12aa211c7bd08451ee63dd84228f6f1ee421147938f7e108a3c8c7b708450bbe3c982ee8e431e4417740158e420052391c72300291c7e38f8014a02704540434fef873e3fba7f8c45b1fe10a2e32e828a8b77197c2dd47a38cbe1e8a7c1c65b1f053e0632d8f8092af196c4ab42138cbe084a365c65d0d950d061698340867f0b4c19f46d38cba1b4a366c65d0d9919b632d866c8ccf196c33346d18cba1b42053c2d7014d0ba616882e88aaf197c2ab455b8cbe156a2a9c65f0aa53cfe32f8f3e8aab197c2aa45598cbe15620d4c2d5035111de330847688ff198423f44798cc211e223ec66108f9188e31190128fd720343f55095806e119c849c5450801424635e8afca11f1994498508d840e07fc0a681490619422e2378423080e1ee441087ac83cf09f40f3480f8fda203a844c41b07f9421e35e85b8a10b0f64840c0492101420e1e582830585)) (q (ReplayFast.packedGroup 6 0x48ba8d9c09523660a9298bc10d01014c56151831305494c4e09392fca6230474046530f89f2110a986c1a11ed1454e0159152a61700ec0fb92e2a61308dc9625303a16609d4981526da2b23d54936530784e24c168ac9303a3660a8a97ec03325f94c0613882a2a5ff00cc12b8088a5fb095c046522f8afe48ba97dd1db088d4b9601e92e485cb0c7417252f3a5e6024a97cc043213d060602389bf030202623fec7fd096d04f601f813d012147e68fc8058a5ef00ec01384410f8a1f0c3e387391eaa3f847a0809100b203f497ac1330182065a828c6e714fd005e00b9050a5e71d2440785b8a2bf00a48af509ba1364ad2978c6bd15d94bbe2db88118ef22042976c44f123d4bae2958552a5d31994482405da1c60172973c03b25cb11048ed805aa5c711048ed900ea5c311048ed9074a5bf00b4044501184f622fa7b5c03d1ed6438c84f4ff9808e081c0ff8ff901313dee7bd80808eab0f4c808441d883a004420f92db06621d543bb821ca5bb04841288084a5b70cc408480eaa5b304744df52d7826e05f4935875ea5ab002407341498142052407a52d382420212950c57f25414b462738444a59f09ec7f443ff80620ffa801c68f0af2400a966c14124e94b2e2e68442a59317b422352c78a0e0324949475390661b02211c57d04660cc421187930ea61ddc075800f2471022e12e808aa58b0eec15351979e7a010c8cb87b4a58700f423790eb080d4b06251810301cd4afe08784eb20ef127483b52bd8452179c2be92bb888601842c552b98a0a10fa95bc41307f14ad601e8408a567090403f52b18e724abe113807ea1db12dc87687e288bb029422e52ad8c9211a294bc50701924a5c22352ab84423e12954c22d1be94a9e353859ca54b14348eb52a3804e4a4a950c6bd0b694a7e01a8400a53b171c22151b9887e08848dc529b8f9210fa94cc5ef088d4a5e8ed805ea52b0c0c17980daa52700ec8fed1fd00b14a4600b9168a51f176c220528da41a1022945c507087d4a2601081d4a50f13d421f5285a2d201ba941c03108014a060a18952a4ff090c041527d897a192435744e189c20ed4368527b824e023293cc47b085a11e218bc653062e02ac177527780da106a932c0370801275693289d50ac6274293ac03b23f2016a939c2351c214986276843e940b49846864a01824a0e2a4fcc9f9141a27fc1a28a0493f327e4500835113f527e61a5835d13f102ce0588166815f02cc05780229fd300ec7f48092a4e32d5401d8b0ca4df049435484c8a4db1f0c22048219ea23d54410511f8be216824aad14912aa1d0c001911ea45300ec0218c1a954f010c90f49518172008a4a5c567120925260ea861705d122de32882ea915b22bc4568487116d20c633892290d2a1fce3f9883087930f244a4894b090e25424a4c48b09122ad21e4caa71292124c55641db8532076c1e4526b9eaa0252934c043012d499e27684449057090411d823f1a011c9e393882a9f9b3f3441152658ade1594561526380523d3e01d805a95af00ec90f4ad580a64012568c2a50f06470a4aad1490fe33d3c7ec448f92aa1fc42478489090a2b5a247cad5091e2b623f8c4910fe2122c56849cf939e498c55e856d1589498e2b5856f157d273e4e989d50ad2273a930c46f1a25497e2f68440a4bb15e43c8525b8bce110a86cc03b21b21cda92cc2410b9e163292bc7c5088149563e2924ea4a712743db525180861022927c4f9087d493607f8241010148ee39c8f55247601f2925c07100e607747b35249805a460a923c127248b09440455243864e083a801d003010549061e982c0a47f046407a523d9ea6446291dc001012148e62be821ca46f00f420352358da21b2c17986151f9148ce1cf86bea463005c00f81d6a45f09cc10d522d9f4a3e6c1ff522b8e361c6431f8956a37f00ac29d91bea45319c435f52278db60e5c1e35225a44a27544e8855f139d4896912856d0ace2aea912cac30ac22afa911c43d1f9e136a910c5e70881487e22091eb0125487633f86cea3ab00dc8ea521b8056091c03f52198ba611028f0c3ed23c1485e2a79210a42b00f4909d09f0ba64832908c573241f1c943d9520da39e1102905c24d0119482613d809292b700cc4ad52078232131a902c50723fa4172901d2030eb24772901c0272403043403e51ff8a0e3d948fed1db087d47ee0919154a3f34364395518d8ee61ce42be823500fe00148c680f881c71dcc39c857d046a1edc040807f01c6001410e51f7849e0b128fac119029e06628f8c73923e21f1421f51f388ca18c28f8c03d0e6e1cec3d58fe100b2122420351ef87be0b128f6c13723d210fa8f5c74b0f9947a63e18f5512a5479611791e4a3cf04dc04851dd8a0210fa2aec55d23b947962ef857d0a76162c8e8876f8ede20128f1c5df23b9478684f85790f71477e3e1843ca3bb00a48af844123b71cd43e651d9845a37a28e5d1cb0e7d475e35284c4a2d7150c8b551d58a8642222aec72d0e561da43d581b70aba10228e9c73d0e6e1db43d584090aca15740db51d1834206da8e4c027228746f48a191c8a39f1ebc3e351c9807a1cb43d691c8a39b1ff425d51cb807a01f439b873b0f563f848e4c4090aca41d28e3c57d0b1647160308440a3871f2c22051c1804e46fe2c58f4b00fd46f601391bb888246e63ac807ea36f) (ReplayFast.packedGroup 6 0x140aa42c6550cae16d2a41c11f099552062e691baa2e313c4a0a4481890245c29b8c4eb26e151fe19880eaa8fb046407b547b82324f5aa3cc1f71ed551dea068deca8eb03fc712815b1b9151ce171830c83cb07942ac547186960a92264c12509914ac69588440a8df08d403f52d380664b4aa2fd45f202551b6005918ea8d709945095469866248baa33c32f28cb1a141c454638af216daa30c7e10b21517e00c814b022a03d2a2ec0d90335477e27c8adb0b9a477aa2dd26728b3473c89b545780c210f2a2acee90a9e3bf2969c25725a5514e11f868f0b215146139857f034242d2a27c54f0ae551363478109096d48fe0a5923ea8971f1c93353bb805e03449dd544980c21642a23c3a5050d0b660cf82d8a88b0ef474e54438ea245baa20c5790f6d50fe3c1942c87530ea436847bba78e3802255c4ab0f754f060808331278150f62f3823f258950ee0d38530a87315f4114858ca86f0eeca165435844a3da20bac17512d150ce11f868f286315e42c6542f8a1a1312856c10f215950b6139822505490dfe1bf81d4a857035c0374adb894649724afc95f15ea122c56d51878606461aa14cf77232141de24e9076a1e712a487954278142008aa12c2d105aa0752a11c5011df150860938260a83f153c9f6537b8ba64deaa0ec441202b405415153a18bde4e82a0dc30705ea035aa0cc2252589505e136826f0e41505623793f0a8270a7c14a89aca82302c41865057847e415aa07d2eb158140f609d903ca81b15f411790cca8171f147ed8f5ea813128c0848422a80f13d47ff540588be12529f6c57f27d9500e2838cf6a07b040481e53fb8476200c2be93fb1ebd500611f9060a7ff1a242c653fd9fe2008a7afc2291ebd4fee3bb876d23a20a6c86644b5894612d29fcc57d23a21dbc2c744b5820612d29fbd3610fb24afa9fac4a31fea49743e153f38236098281ad03521994fc609d84a909b94fbe08f80f6a7db09cc2db53eb87820a9a9f4c10b02f94f9e6f58df122a237d29f2c10b1bb944b600c912ca7c70b4416a81d69f77042c7dd53e18216044474a53df8946041c25b53dd82163b0a9edcc9b09e632529ecc3d3071d4f5e0a580f69cd34f5c08281111cd14f5e72a81071e093b0e6ef81111bb10a0611682311d85054e140815301313186251849d18c14f561578ff8a7a7094c356859c9d57139c27f8eaaa7a3094c994516d834245b29e7c10d21754f362e9843ca79708b46f653c989521e429e3c49d0afe1e429e2c03d213d4ece10093b2a787128c24e8e60a78312a409d80e8a77f0b5c16980f8a77b13d42858f36a7770814037444589ea11129dcc7c525a1126e332849aa76f192c17453b5a03a01f29d9c2e303a14ec61c3811706814ebe29084caa6831ab40928fe295f3153c2e886bd15f1400e9b087c28f4f1b6c3d343138492400a0edc31303b546c630f91b0a1af040c86b474f82061d3a913cfc7244d4c661129318a397009c8e551bf848e46fa985c0431049444e1139112903b173c40e52db89464b6a294c5ed26151076009841c87e30fc4294439b86224d0218dc39b06354eb6321866ca4df145c93753ab806a0fea45bc31d116d3f4e05a8fd29fe319847f843298c820ca29d4c2cb059a4e9e2bf821c927724e447c86ed12754e961e982c4882f013420b8f5aa747046426553a187820a929cfc7c525154e76356938ea5634ac43e2539b893a1372878c2cf059643c2556c66515594e660a683cb03314e5e8408070a72b14ac79f4085806a02129c9c4151fed4d0e3bb9342a72310647fb538f823e13329c6c117066a053407950a7a71a01c48538072a71b012c0248f53103601da9c5c14f022e03d29c4c25d01114e1e098886ea34313c48d0538589621e427e8c0431fa23dca7adc02f1eb54e0e13a8f7ea70309049bfcff50eb24c5a9bec5ed154d4dee2a7892ca6f3141c964537784c23e128d5c7c31eaa1f143b98271235645629bac4e7087d4dce01d9160a6e3127425b51638076458c82e536f84b6168a9b6c007001a016a9afc02926bd4dae01481ef25c94da642d848b12254d9e3218666a6cb1734220519f84d6467a9b1c54f12014d861f6934aa6bf07d48f2535d9fc21f1c927535b807a44da94dc4b50fbe4a6a9accf4126af1ce492a529d89da4a729aac031082a0fea9a9c1f500524b9a8f4d1e923b94d460f7803b0052016c3958f5522b1478602191e0a69f11bc554934d88ae11da9a5c49d0f214d262bc85c90b154d1e2ef844086eb0dd489450f3866215fc879507789ce49743ec9076a68b02d406b52278da23ed41d4838a8f4f19c43d392268d2b19dc34a53438e7a01fa3d3c7a70d254d0631b82de8e0b1c141928f86a67f0494327533d8c7e199a99dc67706651e261d986d0878f0b7c3c483c6a6731ab4129838ea1b343647a053378c822562360c10325ad03ae7bb8f510436085c210800f01d519f63e287c30e723d54413464f8d52132a18dc67d0d81072618d864f03920baa999c64526654cd601f804105dd4cce18f866c85cf0c7c32282e69f7f19447df53318bfe1a9c2d0532f80564cb61168794a6570eac7cf53298d5a1682993c00d01254c9611a8082a223089c88853238bb6111a990c665123d4c7e3218958a63b010c7e8cfd1213d4c6e7c1895d00ed1fbe3a587eea633128c19892db0ec6))) (q (q (ReplayFast.packedGroup 6 0x1eac3eb87cb228a15c4243843c8d0313042d045a78d4e146a0acc4050b4e499a0abc04702a610d421b814b013209f47a9911900de028415682af0d0102c621580b102ae49244168ed50ba610c4765854f086a0562416c0b1086237ac4168156816310ac0ab953d249202c42188e1c816310d421881572a7a14ec2e48579005a011c85b8099016201bc10381ff20e23e14016804700de07a4110853b0b9215e470b91e50b16001c3fd8dc72792386a85bcf85044209ac85b940caa7b055c21a882d0a9e100c92481590ba6389a416c4350b92153c20181599f0a00b40238437105a02640ac80b100de0ad4496482d9f0a088421b827d0ab254f2058cf93005a20b405882f505e6058496c80ef004606a431586170a5a11a420041578856055aa8cc43119a9055e21881572a323352aa2c66515c94bc633292f0aa33055caa18cd6a7970e1c1c286ad0255055e0ab93cb27cf10c46f553cb82ae10dc9e584350ba6100c22093e70f85055e1168156a7974f2c0abd519086233540ab95192a8710d4aa0d53f19b554660ab9541086254646f5554182ae54860159520aa7f174ca25d44b22a14d0e9cf807e82af335c6f68157206b10c470b4ced9eee1ef410c85b309bd055e6ee8ced2686055a0acc2130ab201bc17a882c82af00c40238099026610d40158e271c4a454481a84a90f5a372439c815902ae020c40d93e504a653fa9a1c26b005615fc9a190ccaa7b24b415588b2aa33174ca3b52ef8afe4bbc8b6503588de4684874914499db15e4218842b206a08bca8c85cd046a340c67683ed0a9e141c9e687c50f961f0c40787ab0b6a4514a20843509aa341aa8cc2351a0953fe0379519057540d621890350b9237b4a7f8d0319da10d46839475888a1f0c3d591509017518c404880b0ee61ebca3a8218a9ff172421894771bd5512e3d7944aa8ef46ec0008441239e427a81ac579008e40d40f4820703fe10c42e4853b0b161fec3ff88051eee1eac3b587d7206253fc04c907128ee513c66a54778056020c0db898528eb002c84f50358062011c03984150b9214ec81a8099086a51d48e2d1c5293151d666b853b0b9215e4015858b0ff620143d59031010651d474b91511d1551d6a3a91511c2d40d629d857904d651dc81a9498a8ef14ec2e485790b161fec7bb94768c4f189c35841819ea609f40c0553b816a11f2a86c1a1274d4fc602381531ea609f4a9547e980c25262073c46f02764fc425481010fce1fa43a887af2a1a039aa9cc02d05fe0c2c7fc82a90111536611994d8aa6f1d8c0724b95972a2e4c1865535805e539aa99c5d119c154c61158d18943f174c50f552fa29e341aa96c325091d53462f48d42a7cf1eac9f354c78bd2531aa52c14b29a11e3630c878c80d701aca52552b808e02640c282c2a917522c6e8552987be145c0ce4fb99f7204140888dcaaa4f11bc2025525845a2f32a8fc2532a3d548e40785b4aa43174c8dd412f8a361a9c0974ee58ba617a47724957808e02640c282ba8d0348fc0a5819b0a36548407d86150d02440c4ab8714aa4303ec07a81170675547e2ff94e8a9f7153c6f554838d5a520a9dec23529f5261e28093bc930b376c07f8dc692ff25fc4c286db130d25de1ae8976aa3b407403f5023898e408c2654ec1846a3b02a8dca0714355466058832301ad545e7f28192978f2ebc0868bc6aa2b27545628ac10ace274a074c0e501d2003c210821caa235444896449b8a0a126a760c2311d81544ea5080d8a973074489694b8aa2308040fd830ca583053419a947c903f04dc40f92c0aa1f1ebc3ba550d801244daa85c22d00fd4f7676193dd2a13043470651d984624762a81c2f52a0523a61168d48915722ac15b88e8aa0f08c470555058192378aa6dd4db1e79540e179828eaa0304ec6b152a784a64a9aa7fc26b21993b061168ec0a9fb4e7c03e54fb845a3b2aa7cc22d1ced05de39a905c82df05bc0bb91f8a9ef11042e394f59e9e53ce8cf8836a9e31ab42d154ef8216384a236c46d095553b67a6821aa9d703e407a83ad02c94f969f28e0aa9cb09fca72539f8e724e7aa74c3d50589539e16882d5039d5396141830ca9c7042c62554e19eae16b492854df83ea4742417c07f0e721f1439b8f55105e254c0b8843ea9bb44b407a54db8f561cdaa6cc3312472003c07254d78f8a1f0c3e387391eaa3f847a0895302d6425aa6ac6bb20b61b84373891ea9a7130c35b54d1822e064aa67d1072456255c30a86d2a99b0f7c30182c0a913522404154cb846a52029d9c24b276553263e59364a00f0f4c80354c789e610f2a18c687286153160268410a5e71af497954c38af2172c2c454c18a2a132a8fcc03b23f152fe32e85c4a97b127425954bb848e09246bd54b986e603e2a5bc421096552d680c8c46a9673d5487d54b18f8a3f6c7d654af8a0a178c21e54ada26e36aaa18c5cb286152ae3e28fdb2935523e1e9948ea95301347ad54a78cb6197438d54a5a00a3d4aa51c235203152860ce80b10331527e3019494a93b1eac79e549b8af217342c654998af217342c5549784f6205640a807ea92b1464228546d80fe1cf439b87771eaa51b2a49c7450f5e3cf2a36d46d0125524608c819ca1733d4c85c548f84960b12189c111062552360888d4ca9170cc408280eb2215522607e8198a90f0bd406c45038d0e) (ReplayFast.packedGroup 6 0x31523a6c40323a912ae31c84aa8d03009c8ff452589ee149401394cb1bc514960ab840300d647520abc1571bda01ac6238ccf004e47fc6ea415782ae14942d686618cc208b46664661999a00a48a146358d4a16722d6c02923fd169e2d6916c8a4b37740ab85038052032402e43f18a1a131438c84650d8a18c20abc15700d6304a0abc15707e113de0358c44894f08b48dd44a5901e4a820adc15b01ed126e237935b0d7a118e3d887eb09b50d06115834087e301ac62742a980520aa21dccfc715910d06198950c8617128c0818502855307d47b5418787da12740c2c7b926b5054e34394c282a3153c2e481f50a76484495a405d807a07d402e909e825f427c7ea858a81c324f4172896c81531a3c25d406b886e03845cd806b01c202a48778437082a387a035c151015201ac09780e1210a10dc21a80c10406054c7548ead08de13b4884916b08be3fb424b951f0faa3abc3e494c682a738dc27a92870f8e1f4c71d846f234e44220a8c06b025e100c07080a90406421421b842b1d363cbc884916b1fa64ccc7f6951f086a3ccc2908f2b09ee19942378ad8825f0384054843712b6337c21a82350afa02a409780e1210a030421b81511d52177c23784ed24ce1f143e187c71fb61eac3e9858b080a157c24c41519c6e4a1c3e287c30e721eac154807e825f038421b842b1c5103860a98431170a10d40a9815101c204bca9f8c08825f02a4101812f02a6188430e8613060a44241278543227211a489683d30d5a48fc1a08a0082a302a421a815301c2256c0a8804701c2173421d85790b0a0fb40548203025e421421a81530cba196c21b854f046a079c13580992a56061c0c286050e2e1a147d687fb0f561efc92e91450b6a13545c840e1815210d40a9843121de106407041e78af2202a0d1c005231d054e097806b8152421421880472776054c101802f21de10dc03581e704fa06949758553200e2522097c0a912b604bca8c80a912b6068c0979542834704bc21580a912b6335a097c0a921de10540d18ddb015243bc20a81a3025e080c842830b251603043e387d31c3a44248b5845f1fda126ca8f8e20861704bc05490ef082a068c10193650f8a1ce47ed82350102526407e810b130a14cc8c68e09049644b20d1c12f0afe02a4101802f008e153c2e99477243208843e5880f03450c2611a94768553000489b412f815243bc20a812f0856385a097c12f05510ab61dc90a2855310ac21a8e24825f10ac6ee80a908560fb484280c122a211bc27887ad0f6245dc3ea84970932117c3329109025e44cc11a849d1cc63cc479195070d524e3a0d1c5b704d653fc04c412f815213c42379085018245443d887d50932194c24b86350f5a1dcc2a78403099e54ec1f68203086e15fc9d49133093a129425384630f9e1ca429281a307e2154c2b689d6815310dc0548b9b015210c421582a9086a03840978b3902a354fc59f412f815210c4023842b025e10d4070815117e2174c93387c50ee62f0c01886210c3e0c2418581a9004608b48b6826b013206060a580a681c3197c3308beb01c22fea097c2a9015204bc0c082ad086a2cfa156c4312a7e2ce2154c031008e02a4310861f0c260c2418592490a8e06a494f802308d24b640534181825e02a4218815117862ee42e98181086a2fc20c0c02b0e9a11120a8c0a902a2060421a8bca830304bc0abc5d3045a51da0a8d53f025f10ac5c480a8819b1feca4c40a9808e0f0c06680a9086e10c470f40cd885602a421b85a70d0204bc6858435086e04bc69e803102ae0fb40668956825f011c0a98180819b011c0a98157086e10d467584a909da11bc0a887ff0132350413e80cd1ea601bc9ea82a9055a16840c9812f0335255e21a8031086e34c47958e6524923e4c96e84a91e5e03f42118e0a8d03169c05484371bea337c7148de524923e1471d82210d0120b63b7858a8d03141c34047ff845e1a022d3c031008e02a421b87ff086a054c0ab8df51c6e38a46e8802b045a13b423784a90d0238ec0a8809904d609f4066948b1ea6384c03783d304a6169a0a8c4ed008e054c099815109ba446440d87eb27e21f2494e45a783364f542d347ff815210dc6fa80a9086e1ffc21a8e368fff00ac05484371c523794943874d8f8a1ce4a8546818afa14ec2ef92ba815302a42b8c047078700c48024315820a02c6015927e8153011c0588153015206060168315030201ba18ac04702a654e440d40a9885602a2070c54f08de2452054c0a901624f9ca8c90350ba6011c21a802b006210c40ab8e1b1b8e499c276857f034208b425487c50f961f0c39c8773101e020c10c93a701fa0414083826b01c2382470c80991ff233b403792a1030e193c71040cd808e054c13e8f53223201bc0a882a9055a0abc0c98681033502a621a80a91bda54fc6f840a9816200c40ab84350152550441640a9808e054c0ab8435086e1ffc05480991ff2446c03793f1030a061c4ab82210ae254fc71a85ff04a6165c3688e3912fe383a054c5d30a9e100c023815302d210dc02a829104fa3d4c2ac911900de02a40a882a9055a0abc4cc8a1f153625841218395062a0f0c3a680cc8fff0fb471287ff1b9125fe265850519d225fa2b8c5d30ae120b61f68ce71a5a1ffe2bf84a90f7245422d3c5a70b4115c62a785790a76162c3fd87ff1006)) (q (ReplayFast.packedGroup 6 0x4dc86a4ff382364efa7b1c0e50a76179c9fd91c281a72de40ae82f105fa039414882091f0a097441782fb01a62c2c5dd81ef0052179c9728bb700a20a147a88b50975b179c97240d385fe0bc406980e505fa0a441048b0703de032442749c781ca088c5bc48d18bda07dc972415d96fe271c0728b7505220bec17883e1006a18a430d83bb02ba3e147c9888304c21adc2618401038e22440fb8b0682bb03945ba83bb138e0a4417d82f107c218a430d815d0d6e220e16982d102e3234446e835111ed0576417804701ca0eec17d82f105fe0b4c1688ff302ba035c7c988d111ba220c429835102e223dc26088ee97572c4c0f78bc0938f2cf40728b7505220bec17883e105fa271c5df8bab162208240f78bad16ba0a147a8c27111152eb659e8bbf005207bc417805117ce17b49724bab905e1d7c0238be7174a2d724e3cb3d01ca20bc1dd89c717561d7c0238bc1174a2d525d5c0e507762cf414882fd05e2082482f8b0c938f039459e829105fa0bc4168820b138e22440d788d0938f08942f681f11392267c2ca89c6974b09c49be4ba380b63d8c8e84b8d86ba0d2c5294b3d806a096c8bb4ad986a248e20b7c723247103965bd907116ea03940b7482f806a40120b7c16f16950f5601385df237505be1ea816f026e03fc94585878f8a48ec3e1416f87aa161c021816f167a20bc56c8b08967b05bc1ea939f167a020407e93be95b30b4c16b93bf01fa020439b8f55175905be1ea822102de08d458c90c12a4905be01394d721de10fc0b78f408b0f0f5456c858722662c222c3cad907aa4efc07e8587046a2c1c417c027105d161e58c90d90266161a56cc3d515b21cdc59e93bf01fa01f40408025005608847fc90c117812cf65d5921b173e43041258221203e2e8a56ccad9009a0f0a56ccf5505a60b5c5d280fb02664a74048487d8e722b622c3c2d305ae03ec5d543d587aa2c842c38b3d171a4a747aa8091026600b47fc8f510a0241745d5887d0f8a1f6c7ed857d21ad446e12690c0a1af0224110825117461a3c054858f210b117c299929ea0bb0b4c16b80fa9ea32fb488d9198971b2cf45c68f5100762c1a7a8cf5505a60b5c5d6c091026603ea5c6c3d516e52cf62c387c323ba2e32440c2fd05f60bc417f8b9490fb47745d4486584a204b22c3cb2120ba0f561ea8587167a20ee9d387c323b9161e17d82ff01be05742c3475f805a3fe22c3cb93026e0b5416b875f005a20ec011803901221d0c7aa87c3171a1f6c280810309463fd43db8587096d1d7e5c68b07002304dc4a98f550f861d0c3ed803b0a02040c25190d71fea12dc00885870f6d0f5617d82ff01be05745909247210a04dc43e40e596ea41c45bd82fb05fe0b4c1688bad23fe037c0ae80e5163e04dc432888104a61ab41c6838701fa0edc1ea8b470a1605f43af8f5525412206597833110f9219609b80df167a040c095886481cb039407f8881160a4e7c7a0488181fe48445aa802b29f921f6169888081cb03fc17d82ff01be057496b80e504424e7c04040e5a18204dc07f93a90e6e3d547a8809501220024072821510f94ea603e802b16f14b5e07f813721b20bec17f80df02ba0b4c168888106622c4412993cb10fa0edc1ea8215163a142c96b53a79eaa3d4440f52bb849e45da8ffcbad16ea41c48ff52a192a60244581929d80720f0a93fc27b0afe08c440a5211849e43028ffd1ff05a60b5c5908b4b16e64efc07e811f01f62dfc099823101021cdc7aa9199012a2e0c13d842f173147fe5908b8d23ba04343e2873900fa0204012802b234f08845bc917785aa0b442a181d6a267009c9634bada0e22dd45d68b7aa23704cc899505d9fe62dca4c8c33113212eb69248b0716960bf417f9249006a4014029803904aa021488d895322f6024c099905d1fc21f1c8ee9133023a09ec2178baca2670b4c16b80fb1751417601a900500720b44064905d00be00a40f4916b16f1446e3a38f55205e1f0c8ee8b8d01fa04740648b730a0e04dc0bd5119891210fa877c0270e6e1cec39c8f551fc21f14a7b50c1840654d285bc1f5109d428e2a38400a10b0cc45bf507196f610ec21b84311732055c5c14ff985aa0b5c8604ff3823a4efa7e9c11f277d1a5631e869499db09740464ceb819233a60fa805e99cf003492e4c09849246ea054c10f01512ee60ab806b086231342188bb902ae287c66a4bfb846a02025e5c73929452ee60ab903497230d2c10d4ad98f8a4d1a50fc0272995275e40187cb261d2666013948092ff3fcc040496d84264bac4e081d292c3091ca4047cfaa461eca184c6fb0fca1f220bbc2330f9d055e0bb830902ae44346f14177861201ac622815102ee0c246ea47d58a664692184c17702ae01ac18487d5101524f692993b88fab0aa43ea430982ee0c240ab806b242a24f47c98f85045e14ec3ff82512932140462587fb18a23ddc08e950d0662310a4abc2511f0924f690a806b188d202e8868c548fab44346f947cf8b9a140434794ab08790c260ab806b02ee313c6f68151221a389a0bbc95b02af0c2466b830900d6313c013803d0612055c03587cf278a05dc3da47cf88064f143d68fdb23aa3a642bc85c90e9a14cc11a858a8e9b106c73346358bfe18d2184c06b0612485460945258d4a093c2a185ff0b390c260ab806b0a4a1a043a685d30612) (q (ReplayFast.packedGroup 6 0xf0c5de8bc12392472c110823101fa03945df470185fa0bc48bb8827049e08421e1d1a7004e00ec83591bb03d2174c413842f179d08260f882a280cb009403283c316f10196012870104120bf417881ab04162dec0f884150c5e0bfc23d861b05e219b416a82d7112a227c01180650916213a104c701082a186c178866d0c5a0bf42ab910d10fe2cd410488810cca21a45a385ff125a159c44e4881925e227c2a78565168a17d4498487f8c360bc4380866d0c5a0bf420a85570056082411691bb10d224bc2b2889e90d3158c2b7889a90630a3c15d4701804a18b430d82fd05e21c04418802b1ff2155c480866d120a158c2534831a21a18b430d82fd05e23fe42ab8b351202153c5a285f51206158c33689048e0306ac17e82f104162dec0f888928b4f165444e40518b4e01445a543c3a256209c104c0670785014601288810e020b5416b8023007215c417e82f100a221a41049177044220c2434c0510e020b5416b8023007215c44138173106341ac58340518e020b5416b802300a215c40f4882702e620c48e48b0690632eac5ea482785aa0b442a181d48e031c045908b3d16f11c062b88b2105e20bf40d5820901a6517c9c48b7b160e07bc169888f16fe0cc45b9469588d24a7a2d3c695004a220416a82d700460144035862d05fa0bc438081ab0b4e10dc2ad87f3005608b4459807f0e721f1410784410aca22223f9d10d1641169e8868b2104421c0416a82d70046014401c8b83005601fc39b87ab0e7a1ddc0358409237610dc8f885a716351c0688682d505ae008c028806b0e0208841278b25161a47245e0470185aa0b5c011805100d645dc21b8b0d178248545e74695804a2db434a92bb16a91a568868b1f05aa0b5c015822d034201fc39d87391fc21f1401180390d2a01345b191d308811a5658280391ee903961e98384804b00d4590803716f203940128b4a8713053c07d4025804a08b403f873b1fc20e241cdc03b1ee90396072838980622c1a072c037006a2c845bc822d01c90df67b48273063740ac1514173844e08b45de40e5886a10c4012807f0e721f1421f80e509da2fba072c0252285034e17e82fb05e20bfc1c48b9501a615c4072905d048205cc3e2873920322c1a0b9d22101c9034e06980e502e60c6c1388b1e86370e24072831b16a22db4120837d0f8a1ce4040924d01fa4efc5a7437d81ca0e2418d8b6d0bce409c5a8431b81ca09c40b94179a43e00048dd41738712034c07281730452089c5a0417381ca17b406980e505220e2417e82fb050a229413288c707361e0c3e588310daa111c413834301ca0a4445282d311760b4445c82f10a0213d40b988bd06fa1c0446588cd0d2a1fcc18d4173904e1dec7aa877d0e72034c0bc81730102025458f48318736209c3be873901ca0a4417e82fb050a0bc41f488bd10d220c2413c77b1eaa1df439c80d31646209c5a8486981a603941e0817901022d1a1cdc0e505220bf417d8285118e0e6c072829108760e2430648318712039443483c1177620c45a84869871203946068b71106346ac221439b88760394148838901a60bf417d828505a222e445282650686098c0d588c7054a18242d282d311760e4415186d503ee21a441888c10dfe1c2c38388cd1192232c33886bf07361e2c419486996a22c2c553802f1ff22eda418c6d50b4a039416988bb054a0e441a188a505a222e417d82ff02f2140443f886902ca0e0c36388cb119a18f4418438981ca407c87790d50712271c39e878316d62e7c15188c7114a165431188c30ac223125cfc27321ad21fe152817310fd2dae4e387390f8a0e2486a8b7501ca2dac5cf84430a1609cc6074b9f81ca0a4417d82f107d2271c39c87c50e7a1ddc3c1838921aa417c80f8b7505a60b449d08c0f22da470c5e886ad04b20e1a5b5d0d5138e1ce43e2905f0d4e2dd4222873d0f060e2480f80e505a60b445cf8387076e0a9421a8b6a973f43544e387390f8a2dd4222873d0eee0e2482f901f01ca096421a8c0b179245b45b5c2731815271e82e905f203e2dd407282910102454c5e380fd01fe3f4c4e38259173d0e2621b80e50b0a417c1a190ef21aa0e2436a86a70be230142d2905d203e2dd416982d1116a238c46b88c71266096433b863d16aa1a4c8a988230e7219a43e29233088a24d43638b6a980b09c44634389980a039414882fb05e20fa416982d120be1ab41c480fd173a407c82e80810e721f1486a902516e930165ba90d5178e1ce43e280e523fe3fd460251ff8e721f1428592c8a387110c7fa850b180901a6034806300452f1e82e905f203e2f1c07250ef81a62c840728b75203e09ac8e193a10efa1ce482f90ef0d5a2f1e148808122a603f45e38259138d470e82f90ef0d5a1a9c86a901f16ea034c5a3937f180943be82e905f203e2dd407282d305a243bc040915301fa03fc1c68259277e2e7a877d0d500f14366064885aa1af09c45b7505f81ca2dd45bf83bb0522417c17d82f107c2220c2cb88f321ab17b407250718076456282fcb7f01ca2dd480f829105f60bc41f083bb1151407e80f905d81a62c8280fc22701c93fce2a1825e9ec700b49c449c785f60bc416982d1070a0e3435383e882bb46ac91040d382ba4bfc5bc815d105e034c0238ff31f0a09744e380e500722dd44408f63000a2d2c5b9857d04e2) (ReplayFast.packedGroup 6 0x3b5c1168d30a9bf188423441fd805e07f252ac22914a9535e388860ca19f08d4a7c43a7874e0e944c1498b844e29520fec1fd1579262660b81f519fd25ae719810719c1259e27d84e51a7d25964b2896b131525964c489650abe259a4c4c5670ada26224c1c047013121ee43c887b0dae21da3d4c7a91305263627584e71cf915a62b4898c9fff13b47ff4af59c1604246e44af39c2a383c2798e0a95870a1421b8286957f0e9c0b04abd834a074a4f3cfb913ce334a4c0c579219d258ea62842f1381196e32d865d0e251ea64b18567130115a63d48ac30ad22b024f3cfb91996042466c49df920a15b4449498d957e2aec2b18abc92d726342b0896a9327277c4f38af513262bca13ec3a30675013e027827d0131530e0278098881f103c23d54ab8066021aa54c441239e2062a45c4030a9e11bc2ac953b1551033656d80cca1b710b486d5487804e535aa3bc687124151b60a084eb093a302aa21c02b0f291fa63f49364a82b43bc707531d828247e295dc043242547f63338f810c7e166a8e6d1ab24b53fee08e82550bea3fec3cf85a0a3271dcc8ca827300264642882c141232543a629680229fa711bc2778494837714048e691dc836b06ec00281b49f433e8475a81f718f53e860f881f5190d1d8e19893c103421d8c91c4af19e9a085a530c27b23a51f9e278813b895204eca0a90e90fce0024a2146158c2a3e824f2c52d0351278e5308345152927863ed8fdb1fa5265e01494de932b48ac16149938aca278a2d5c27b132e264c2d5899493bf277c57889e10abe2792578c56d0ace2bc24efc56f0ac615a44ef4fcd8c0619ba7d8c14324e91d3e2bf85d525751cc6081874f026e000c0bd873122b92bbe7ed859093ff03f4042479b804e1e6a4fdc3a707c51a6698e901e86d71fa49654369807a47f207cc45901f10d6e1ad836906d60d9452e436986b628341b489fa86b70d7c1b1835b13fd1a5e33b86931f9a0cca307c6970c1e1a62527c3b322090d9e3728aee86ab0d9c1aa8a4e9f5f1b8437289ea94ab3ec47d74359868e0d841ac8a549d833844760822f1a01036e17a830701b5436e02684150062436c0398fa7272a5312a31c043250f4a1c8f59160a2d300c48b450c987da00f48645459a2c247ac2224f6d80523db2a28c031082a013403a517f8dc245fa380c0370e01501e0b48156a7f705a4a034eab8a023aaa56bc5df15ad4c36111930c81cb04840725177806e45da5bac10b16e94a9e2ff92a697fb00945fe4f9da94e3e7285ec22921791ee62bf87b9278912969e2854f094a1eca02ec02900b94fc6018824d22d14f9e39c87c525914f560a184a909da302a9e7c03d228f13b48a3525d9eaa1e4400691609af71734a314b6187da49725aecd7b16c22d7485453cb800245629dfc44308be41129dcc1a103e20df240fc7c5103e1f0a9d4c6c90e314df60fb937ca4c707bc93153a784ea487a9d0c44123b6425a9c2c029258d4df62f69296975b07bc5d6519d8af246747b052fd8c56151a96bc25b0b3d0df62ea837ca577153c139909aa54311442ca8f88a4b315e492c529d8baa48ee13a900aa41b17ac9f551a78c56185c234506d8e8241b2867c235292d191e2c986468eb70e743ad4afb8032433a540d1a715f62a024a7c48b129d482e3328ac4a403044405851ff820e371a8e9d2f921322c062e4854f28c50dfe0a18c0a803f0dfc0e9401b803e006c0394aff874a0ec40cd4afb95fe2c0457d51c3a34e24ea580caff1601469e8e18afb15fe469a8e1c6dd0dca1b645514b018de22c0257fc6f50dc22bfa8d3c6dd0dae2a7a57fc6ed15fd45fe36b86df152945b69e7810d22fe1f8c0009031240145a69c98415009a46c48295147a8b210fa874d13721d246828a1c11d1f25447e08e9154a1df13b421f91cf1e7943ae3529146a1af4a7c042859909994356120827128d942ae12e927a903f1d447aa881ea0bf15e42e79400a0bb0974353911ea0a74e4c8629354a057041c7a0452f82364bf20f1c1e30a5e155a80fc13723313f4e855858e981f088ca284c0b88de43ac40c4bef8cce19bc30b82f50aa92f262a19390954b04146a246f997921be454986e515d91be637186f915492f2637a86f30dba2a5a5e3c6d711ed2eeea6a8922976f0c1ca4340b7816e03bc86e4baba3d6111a5d4c02f22d201d25cac543006e074a5c1c6a5223d2dce083807c8173116c05c80a696d700cc905429d913a224414e888a8ef3089c98b47578eae1de48294b4fa41a4ad259ec41529510f0e012858501a618a430d82d305a20f4c1e1824b024a1abc1c342d7804a2c8c3e287c305ae038c06987f316e50b5e7ed8739004a0b5c59e8b4f16a31ce411a808101fa46325a7c025175208d42be946f0bbe02042c6800727092cf601280e38e7251bc00380e296474d1c0124b0b8bbe00ac12391ba960f00147b4438985a60b5c1c444c98d5a13224e3c1f503e22c3a44ac1f725cd22068f5918890ff04840454827807649b23f9c119277d0f0e16982d107a6092c1c240e585a60b4412880e4804b00945c94065822a26fa028d1d323750096012805100ca0f0c583803b03ea1fcc116906a8fe71fcc41348699fc23dd2413c3c3160e4d445bd43c3960e00ec1e188270e022ef48ac8f550f86497a413d10d25762c921e1cb0701a60b4c16887010a52))))) (q (q (q (ReplayFast.packedGroup 6 0x186c17885fd0c461b347038fc9110622c22b8c1a30bee15c45cf82fd05f60a3420c88be8ae3226433d82fd05f6068c14685f70c52186c1788571119a2db458285fd03ee1b347e48b71110626d43a989b1089e1b7c4d648cd8cf60bf417d81a3051a23340fb8883111523362b8889905fa0bec0d1828d0bee18a430d82f116362c6413a85fd0d9a3f2458e88b18ea6113c412c8c111921b7c46645718cf6068c2e38571104a22c458d8b0d160615e42c587fb100a3d548188f71000201fa458c1f7007613645a28b9f1ef920965b78b052a8e2c7c80c8f4b1ec115c60d1867b05fa0bec14685f70b8e0bfc2b888e7006614cc44194e7105e095c01c80530826209458281f7135520964588b1b162246b441287fb0ef651c42c848b183ee4c122b8c1a30b8e2c3c2b888b10a762f3c93884d89163068c2c2861b0c5a151c5878b9f135d15c62c2861b0c5a151c5b78b0516aa05442b88b629133068c311488f84ea22fa446c6290c360b4c1688a2b145e0d441a78a3929a625e2441cb9f17ca09ec5ac4753947a27c451f85950abe28ea33dc1a30bee188c17882fd084a082c17d828d0cf6071c3a98be516b22f542a7827b13e51d4e0e381a3173e229233dc5f705e20bf49c8821089b309d498243978af21fec3df9485100a1e147aa8275103a3dc404a82a5262a0e5c67384d9266a19ec3a945fb805e50922fbcb87034600942c2860887130b4c16889b906a226f2130c2d305a226ec16982d106960d744db41a38c5a186c17e82f103460e2413085850bea17cc2f880252a723e441088bdb1f922c3c5e2842f0aae2fa48af872d0ed2265c299889a84c30e2430d82fd05e209845fe95390bf617dc1088fc9181a2f8c0fb8665113d09861c481a304c217ec44180d3162a256c4178039178a00a40fa853b1745220e178861b04c217e47e48389034618b431482fd01ca256c358820f0a8e223429d888317a22efc34488a0911b0b4c16888d511c222c44958929056e0d445a588f091070b4c168856d0a76239446c893706a22efa384cf5f1fba45621e1c62f0a8e4a7c7ca846884c30f0c17882fd071208440d1862d0c36220c1308b15161a034c3848b0f0a8e2262384c6290c360b5416982d10066073c12b901b16223e4c58b86b7022a1a3c8148b0884c3068c1c483c31106183417882fd04220b4c16881f7111222344478261138e095c705834506a2224438488a0938f18b430d854714ca2f12130c1f70c5a186c0698169138e151c44c8baf04c1271e169888f05a22234314861b00664b4c80d86b711420d445bf48838c52186c1698bdb01a63e4c7ca8121022a2f7c35b8bd317421a3c81443c38712068c2fb82f105fa0844316861b0786220c97f8547177a271c532c53b1131220e70386290c360bec17882d305a20f8c3588bd30d12236c44143c385e2186c7e482fd042218a417d82d114ca4bfc1f186b1078607dc44f888d112222841ae8b4b8dda3852532c62d0c360bf458785471136155c20988928ae3104c7c443c3963a54d4588438988520f0c0d185c72a8215c41c483c32a822ff431682fd03461d7c2ab861b05e22f6c2fc911b1f92151c5e2853b14c90e265fe80d320f62c8c88d92d317be2f4c2be868f07112c8e069862d0c36151c5914a6594ca2492591d07b0d2929964588929056a159c44d4571aa822ff43af802d0c5a18a430d8bd517d217e488d80d317ea151c5e0907b25ba14ec5f686af17ce1a2c49543c38346171c1e184290ae11e460f893048ae320bc01c926d170d0f0e2b88b4a834710dc5a585c7086e10a41e1879114ca09c48048b2317d2010c87e93050e863ef439c877317fa068c9594b238786171c21b84290f222994591900984e200947fcc57d21aa00140008f6f04312c8e138900b178a00bc7fc4a6596762c7c01291ab16451e461e18429086e1e4459d8b03163e00941388ad68f230f0c21484370b8e1e4401295392a4a3df23c8c3c3085210dc2e387912a4a3df458a47918b8e10dc1e182f105fa0a4410891bd160a2c34aa643c38852171c53283c30f222f6a1e1ca65085255045fe85c70bf240245a38b3b16064d7c2be8b2507861102804cbfd05ae300458a857d004e40648df95432011299621495410b8e2dec2fc8a6517fa4ffc59d4a6588522ff42be82f10c3617e47e4842917fa171c16b91bf14ca2f12aa8c61b0c5a553e2a39390aa9b3d7c3fd88051eaa40c49e592b2aa971cf44018f5eaa9314ec5924b0d8a6614ec53a8b0caa8f14cc29d8a7516a91e463c88b28aa871cf45e28689100600dc705858b049614cc9f155418b0a17d40128bdaaa7b16140128b86a19b1dcc8664fbd8b0a009416a82d103d207c45e2802f1f7a073a551cf5f00c24d1a53ac0372849226e44f889b0abe2262532cc0117fa18a430d82d305a2430412582b70d62382c344866514ca29d41a28aa2a7ff15f45a385050ffe10f459283c38f8a0f0c7ed93ff165d414e3168b3d20a51a5630d862f0d2954e60128b150be62c625d7c53b175e2f860908f92961f07dc0f88b0c91cf00cca124791a37a2c3a1c4c3ed0b1a1fec9b0879117c2128c1c48ba091b7236c1a288e6aa6b0ef4441552b8a0a381aa92c27116cd548e48f89210dae248aa8cc04b00e52636740898d1cfd53fe180820aa9fb089c1168eb4a9f3359413d8e78a9ef) (ReplayFast.packedGroup 6 0x2ca41308bbc850f03940d1822105fa0bc45e68b4104c30b5496f8210836306b40d880e516523e445de41b1835a54f42f985c703622d14212842b166a2c7c2a78043213e42649f641b185e2186c2fe8fc905f617cc07281a304420bf414392df04223e445e78bd1161e09cc33289b0835b03940d182610b0a00940d881ad04462f6a0d8c0e50346088c1158bd2835b09840d8887f035906c607281a304462ca20d6c2f104c217f417d85f301ca068c11082fd050e188c0d5820b05a60b441f483870b2606b42158882835b0b441e181ad036226a2130c0e5034609841118be281cb039430082c797260c4c16342d585aa0b4401b81ce86274aac0d14261845e068a072d53d04c2068c5fe8389062603945fe438984c22ff40d18389046a2c921c4c1a3045e2ff2189c22f17890396072824516f1039606980e516fd09861308bfd12b60b1e5908235034509860d1822121821c020d1c571062601ac163847b17fa1c0423d82c7004a15c45fe85ff18020bc430d8fc905f618a40d186cd0c4609847058253062601ac46a875305fa083c5e281f51342269c4d285b30dc22674158899e84c315c41638025062601ac46a87530b8e1ac423982610c02180c60684a5086a301a130c2610ae20b1c189806b0e022ff2130c3430ae20b1c012831300d623543a981a30c5a0bf417886b10ab611cc3af86010bf6083c5e681f50a9e09844d089e9056e0e223afc571058e0094189806b11aa1d4c2e38bfd0bfe3004252843517f11ac621883128bf718a430d86010c061ac2239c2c7004a15c45f4860117e50b1e189842b062610c416385fb17d10b1e2c281a30c0a1b5418985710ebe0aac21882b5056e188c0358753086a1ee4458888d0a9e18bc17f847f01a605a416382d305a2226453d89d1155228f452f8a6f049619640ed834508e6383a44cc5850c3618b42a38899111a153c55d48b18ae20c4c03588ab8862106a446c88d1669226658689992a911ee6316861b049a00d42a390888ebf0c4c3af84310ae23e1403587530f722c0c59a93c502a21eb45928fdb116214cca4c47b98346188c2b8831300d61d4c3dc8a11111b266458947b988f615c4189806b08351d7e189847b0bf610c45f445fb8ae20c4c0358b150ea615e42e393c502a21eb45e28fdb209622c223dc42b06250fd61f687b8862715c4316861b07ea0c4c300847b2182553a23dc313034615c4311842505e2186c3018fc905f618a436686010ea60aac15b847b16da30345f9854f04f628d452486e1148d11ee2b8831307ea186c300862d2a9e11ec3a98571056a0c4c1fa861b0c06180431481ab049617ec3588419111a1d7c314862f04f62d72446c27b16e11d7e344890688f71d4c2bc8571056a0adc155831307ea109431486030c02171c30d82d12aa200bc12585fb0d6214cc20c83fb0b161fec7bb87bf16022fd45f38689043611ec44643c385e2186c7e489af148a159c521431387ea0f0c3a985710b8e2d9c1898b3b0ebe446c5f48bc50fe709ec2a792ee88f70d14516431387862d9c1fa87530ae2171c13d8313178a44ec3bb873d08f6486c5fe447b88f60f0c3a98b6704f615c417d81a305fa0a3c30d82f10bfe3f24600866513e911ee1e18b670ea6171c2b883f504f60c4c5e2913b1eee1fec3bb873d25de1524015861b05e20adc15a847b17fa17fc2ca8fc90a9e489420a8be888f701ec16982d10b0a4c947d6826701fa5192189c57f2422080c8608bfd0bf6092c2998e0b0b161fec4028f772062086410d800506620c4c0418ba717ee1fcc5ba43f587861d4c47083f516ce2c5459d847b178a205e89d8f4d21f519ee40b901888f715c43a983c307ea2d9c4708b3b162a009c23d81a305fa0bec147827b114911ee1278bfd0af2525a1fac8e10ea615c40d186290c360bec17882d305a2180430186cd1f920fd401b847b116214cc44c867b160a2c7445582ab056e092c58886b10d1209ec51c8a2d068a28c2455c753115615c244cc2f10c363f2417d862903461b3431187530ae22c7c5a388991157539c15782b904f627bc4fb86e113e922663a98b4705f618a40d186cd0ae2171c30d82ab056a092c3588b2f04f61a2444c8a4d0ace26ca33dc57107ea22c4299875308f615e42e391c088f70fd401b857105e2186c3018fc905f618a40d186cd0c02303423d82fd05fe104c56a447b91562414370890887eb0bf42b882f1041e180430d862d0a8e180c7e481a30c46239491282f10c5e0bfc227841307ea11ec33d48e58c3618b42a3844b07f923862b8862d0c360bf417f882f00a6256c47084131f1218042a348e18ae2256c1e18bc507862d9c3a9882f0072461246cc7fb1eee42c246acb150c022c62466c03b0d2b09ec90f43c387861d4c01280d30ae2171c16b86950a66471234ac695164a22c601b8a75056a4f8a34acf950d290f0e16b81ab004a1614069862d0c360f0c45848bf8a8e1a52458c5c711622c0c9a98b1e916300942c287530ae222c445f905305ae2c7c59a853b25f23f54a4c48bf85ae009458f8b25167a298459a48b18ae2446c012858516451d4e0d18b988bef009ca3c45718bee10ac2b8467b81b2123a2b8c1a31106068c2b8867b16b21d4c2fb48998af216dc5248a4710121b5c577475397ca2f8c21291d317a919ee2b881a305fa0bec14685f70c52)) (q (ReplayFast.packedGroup 6 0x1f943c042cf859a0b3c38f43f183be1e8a1edc4e30b0a00942ff86a50a7a150432d84c508ca46041ed85a10442132c07e8507010213b46f083df0e321b0c71b87390f8a48621edc65b07e20f6c362866d0e252c862f49024963f431c7fb499d8d1e267253fc51d123929e678384e51e1126f64de8cd694ef29fc53c848714ed2c7636d86e1126d2c6e1f6849d21152c660f88c80936b4e444da88828acf07a4933846f09da1f0c3e387ab0fa644dc20280390ace01bc060849887630ec49284b1784d62a9a58acfdb26911ee658a85c90af246fc75987b929012c5675c95211de92c4e2ef8ff4962307dc0fa8eb6961f0f5c38e4b0d8216092404043e385ee4102182c2f9060a0f8a584c11b19d92c1e19089af038e53fa582c33126152c0e17c93b695ef0a041158d0a895f12bc3db4aef9dce153c77b4ad58b9a345a34bc95900dd0e461c88696958309cc13d8d8895774bfc0964aa985ee0c1c1084a81844a51a2327c1250c9d26a608689a894f7094c99843618a1a4cfa107c3ed041d0d561b08354910710644414a758b9a4fd2537c25527e129969508f8494bf174ca27496180562582526c16917711e861f6944086df0e8c18c836f07c50bfe17f87a0874b0e941424a49a87e1f2a523c02b2a39291617a8f8c948708b4a8e4a3f8ea21dcca6c4a3da6ce199c31f84c49477176c8dd4a399eaa1eaca704a35804e3fa2518c65105d9207e40f8ff4945f07a4060806e945b07bc864497784e22a9a1cbc1f7072d25be090808690cb08bc9fc481b84f602521adc0d3103503864328e1506b625bc4bb80e09457116423446278c32189a514c4f101cd28961138273220128761138dfc93d317a470349b993d226e4085810f19b128365068a25143a1b7450d4a279c2a08f47034a258dc61bcc5134a0d9442288c36f8a189417336c9408cca93ef177c5a749f5938243fc0ea49f3893a42f24f8cfdb0fb613fc34394b7217d0a861db85c705420a724f4cec31999274673f84f91cf9271e1138dfe937b08d471342f185e60bd417882f905ee48f24ddc205005e01dc00d831d039d26e64dc95091352346a4dccec319e126de02494268e4f08d482c946e872b10542ab42ff81560e543c742df8c1e1c9c16f41af861e06bc17f49b5a34e4312034c327015e01a406c49b386420acc1f149b1831640da4d7c32105660f821bbc31906ee0f8203cc0790101044e089933a9357150c2cf49a9821e334a4d3c02b048601fa4d2c1e30045268612082711ff1262e0a091b4900f29544c588071a11220e01883fa90cb220c432499f860e082a4cec4a302120914a3084b6933309642ce497984b253c24a8cae515ce1bb4548464f8a2e193a49fd01d22a524ae2f38241237524a67c09367080123c6959875924b5239e03f87390f8a4982472d2eb155123863328fd28f9f153c3e793c491ab09c47bf48bf8d5a1aa430348b1847246ea44cd2f5012122362fa85a082cb0bdc17981649107220c50686d71415220e37086db144921965148a0f0dda289a417c4030a9e4bac57b47c9844246ea3e0c57d045e162a3dcc00124251e6621085888f2f1274343915a8ebb07bc01483968733046c922433387320ccc0a3875d0f311e1691f814b003a02623afc25501191d4e01e805b0aca4ad2380c4e7093a4a6a369c27b045e45f2366c579046a09ec40a800500023dbc8c743b98af20ee2358c273054519163cb933a8c5f46648f593468c5b153c48d462983ee222a311c5d503ee4c0a30dca1320d2274a2fdd045087916c62a7827325dd079e2a7827303cd164e24e90cb06c612ca2b8c46f09da137218dc31b26190e5e01d8f4f0e823dc2152c2750bce1fec4028803072e1efc3c287cb103a0a9437392ca8ab713e43ca44a589f21ffa24dc0af01ad11ee2be823320c111ce2ef935287ef17d49e843e59f0a21947c9412f8af2172409743c3848e40621dcc5c9237d0ece29993d2876315942204389844e2c1c957432581425442145c3b3243a10cc145431f864a3f220bac175127d0c4e1d8941085ff18f41ae82de85fb0e047db42fb8c8a0c7c17540bd817a254216bc45724f10b567e385a085a7089491742d1a2ae150c88484c326dd0b1e7c294211f25022e093808a850f169436a85d10d7a0ee20acc46f084213b40ac87eb09b616a42d89267239e10120acc46f0f621f240ac426189de126a107c57f0f8106c62e884a482e72dec0b980d381a600c4214939108320fec213862905f61b4c07284510c5a186c178862f05fe19b423485150a2612f406b80770406151c9e883e501ca2a045ce41a39eaa45ea0b9cb7b02e6034c17e82ff084a014c0d1900481a7034c16b8b8682e710dc0b984310856106a0b9c4310c46039421581730e022ff40d88be917fe153c2e48ac0836303940d641738c46039430d82fd05e2083c0b941ad8bbe240a0d1c62d05fa155c30d82f10cda039401b820f2a2a106c20c82fd05e200dc1fb820f0345034e0698b210c3618bc01a882f035a2e1c886895b010e06c413084bf08d1098607282fd05fe114420c842b00a506c6316861b214506b62128b8681a718b430d80d3004a16145908f9512b622fa0d1c0e50c5a186c17e82f1082619b42ab899282e719b4a8a40e58346088416380e5035a45dc0b941ad835a06c414380e50346088417e82f10452) (ReplayFast.packedGroup 6 0x10c5dc82710c7114de29b84d983d63e4c0938e7b09b23a4229bc7f1105a14dc741482d83d63e4c0938b7b103320646fc47f183d63e4c09380cd105a359a0f9c1eb006a462c6df8f93024e3e1411080cd03e631a43f88c67185a10cc1528c6c8fe307cc63580cd185a010c6338c710f23176c9d344f78fe24492152c27101d907ae6ed8b5d03d613dc6ef82a50cc3177c5bc44af89f212ea152cb5d03d613dc6ef8f85044209442be83ed12b637a49a38bdf0ffe12bc3e241eb9f0a08847c98b9f03d639ec74682a504ba4bfc08d8e911cde36fc0d0857d04e2128c85a800d21790a960f58e7b054a3a442f38bbc854b07ac73d82a51d1a3e141108b9f1f2210cc7378e8f04e217b40f8901525a10a960f58ba71cf507ae7c28b9f03d609745c98dd683d72e7c0f582a502ba177c5e042a583d63a0c3908bbc83d707ac5cf8f9108661e446eb41eb973e010c0f592131d0907ae0f58585054907ae0f582a51d0513de01691831bc507ae5cf804316ba00b4044858509ee19840f58e8489ef03345e284f71cfd2f7e2ef93470a7651225dfd3610ff518e640c8e8317b63a1431c934690330b447358043045646147428433177d18e61f687c50f8646547aa87ab2332206426b863897b746248f5936497ab03340ae8d6a89b303346b58e8705a239bc2f681f1046e136474984331d1e13b422387cb0f064c0226cce8705a239bc11b81f10bda03346b584d900160df25e9c02d17a6096c870915697a710cc3c84bcda7aa39d21bfc4a906fd1e460218791179a08dc0f88bd18bda2f3e0219306979b39d45d0d49321f91e46736822304e217b43c84b7b819a0b4487e87450f5e1d0c3b98ad1261a2dfa568d2f91cf120b66ba80cd0bb635a41128ad11ae60b442d88d6481db0cc4254814322921d0c3a8877316f603b220fc013083e20b40db4b9397422e4a5e2cba1173d14de29b897697833a0c73f8b791bf11a562e68694977f43bc7404bbd977a05744bb8e90977b03346b78d691ae62ed62f38b78854b14dc06684f7177a2efc5da8e931d0e0a947484bbf819a2e845dec5371ad235d46b9928f00c250ca5dcd2131d112e9e0668b9f09ee2e847498ba71d0d2ebe3e287c30ee63d547b4800b1ee12e9e9478ba38f8a1f0c3b98f551ee2002ca1a4ba1a1fa3d543e1924e89ef13dc7464b9f819a351a5cec4f925352e6641087c29727057475042a5a86608fc1524b91a632128c20e800f21692dfe5d28d7496f7003c10b44f79ade3a8c7b991eb251d03360f984f7086e03325bcc9d708f52dd62f3919524ad2dc68428590841314ec4ce40cd841203346ed4b67883a5022066cf9301fa00d41f680cd2316049c6df85df16ce2d145b7d53f16dd2d9e7448423095210d475440cd87da3e4c07e8f8516ce3a1473f80cd1b7e10d408d8e8120ee37e2066c221281203346fc82570a7639aa5b3cb6716db179c5a24b678bce0fb4751857d086a24f47544b5d83e631125a2c22903cd082601a8f851f26088407e8b452316049c6df8b5d1cf63a4c7488e8704e6176c7c8833101d639bc3bd820896bb375c6f285db16ce38445ae8a8096cf3e445b38b5d8ee62024a0f4b459f0a08845a28e7b1d263a447c893b91cdd2d165b6843b168a2dc413985db16ba3e44304854f118e07944964b718afe0fb473f85d3127a2dbe21a8e8096bb176c7c282210b622d747394b459f0a08847428b451d4617b40f884410f961f0c3c187bd054609ac4c1843502663aa424e857096db3e1411081f318ce31c46358c6f0bb63e442d88c6496cf4c345408e6c96c70cc40d087c50f861da43ce80eb03660a641b64b5d8afe0fb42ed928f127a1f143b9930d086a39d25acc7c50ee64c32568c2730af2176c9478ad10f8a3f6c3b98b9129352d563bb94c896971f2c9474b478afe128c1988757041d2d1673c8f911d5919867418f911cd507ce6ed81f323c619825a0cd7512c232d259dc65f297d2c8e128927a8cc32c8c0f986611bb52cd611691c896472c8c6f14b2f84564612594c4d3246d07ce59493470f8a1ce4a5181f319990fbe01383ee9653375402a843b23aa378a592d2131d451d4e3e187c70f563f843a941f383e6256c6ea4b23a21a07ca1f7d1f128dd07ce6eb81f30bce0fbc6f141f39bb64dac59181f319992c8e01392b083e7376c0f983ef08821f143e58fdb0ee61e0c6ea931303ee23440028de31bb208a4a1c923906960a9a1f7c3ef1bad2b6688c92368a4f0ef415343ef9bb611546eb852707de23446ed4a3ba22e3aba293c52703e519de2a1859c8a4f0b446ea41f39bae376c0f983ed0cee00146f185e724422d3c3e286571fb61dcc6ef822908f64654a1c8f5f231e48e4250849f09461a34293826f0596184233bc6770e43179c6f14677a5ca11045a787c51bc63f6c2b08f5e8a6f179c2ed8eac87df009c66641f39bb607cc1f7853708aa457c7f087c726ea18e62198e808a6f376c1f78e7f08ab00a446843ef80aa375421d91d483e7376c01e92131bc907ae110918483731a3ca2b858c8157163c56c81b8802b00ec01492e72742110490f81eb03e61f143e18fdb0ee63d5404880ab073a1c840d0822f0afa48e42c6858b0cee18e429b87f707de005422a91948fcb174c9a94781844e28ea38fc1571bb50c6e13981ef04460c6a0d3c1d303a2069c32886308d8b))) (q (q (ReplayFast.packedGroup 6 0x1f6c28084b508be4a7c2998b63242a297c0f88c4696c747743e287db0a0212d422f929f0a66040c3e38fe10ea22d8c6238df511a210cc001916f1cd52d8e8ee87c30f561f2c39287830f8a1da4111804488ab2f7c22a8dc31a962f8421a8df91c024dd48a387c500121d4496d445588aa17b492f87cb0f861e0c3d587bd16c637046a28f8503e210d411082a31b9a09ac24e91511ce52d8e6b484a324be1f0c3de87cb0f061f143a885ed005a4e244df808901fa08845b18e7f04d6260c739813325aa484a73fc2a303e251fc6f44e73886a10dc4c18e37026615c25b1c4a30f961e0c3e287510fb617b46a48d4d03e24b6c27c82a7000612dc1ae8b6288ab39cc6e08dc308aa310a739ce731bce31246a582a9086e3812739c5ed24be1f1c7f080351ce62f8404482211cfe311c73ac5b11ce939fe92f87c71fc21f143a888d11eda000c96d8de89ceb10dc62b4e739a923db46144e6b98a63db46f84d6997c24dda5efc40317be39ac0664bdf9ce600b45d28de71b863e4c7c28be101fa08846fc8b991c0235a43478bde97332e649ba4e738086484c5d28de71b863124702802903ea49d40a18e6d88663802735d1dd0f863d5441d8f5704e2370a724c02d271204b40434bf997f2311a27bc04309ed377e717924918a135de8778c529ad3380c43f80891bf208840848d678866381268dc137203e329619880e90e852fce80f85ed17e532368b084f51eaa1f0c96447d78fae177c8e342e18bda07c417092c5054609cc21b8f048faf3b746538471807a11c47ba46378a6618dc3c78ebf191a068401e8f750052088c8d1478f8bda506231bc5330efe1e0c7f087d70f96297c96484f50c6e00f47ba87879dbe10cc76d4637995210cc65244718e5a1da44cb431183e24c24170c7830f96497a0dac50103690b2629d8044836b177c3cc40458bda07c49628573036a15dc15382a30cae1544164863706220b841c987870f1e011423884068abb00f40148f7503ea06842ae4cf18a0e1ffa665c5df0bda3bea657cf751dbd31c60ae8eb498df400c9ba49f19fb6434486189f098571a3ca5b9400968f05746d7410982122d1a519d3c918550a4e1498a3298d701ac6594c6982ba37e2633c15d1bfd30360358d52980f43f470142fd81ba0bf20ddd1570a8644240dd936e8f331e64054d0850151300687e8d1697ff3e447174bbd80d632a23ccc68f0f322ef25fec50b09ea34fa517ca2f21f903a63a8877301d12fe60358d4897ef13d492d903f20792fd62198df097cb2f949454bad80522eb25f9d1eb204d2fb69248c5697cf04dc6e84be5a3d6407a514ce131c6e4b645148dd08e531ca470383bf1bf126be1d389ae97c73924a168e4097a70914347810f13c12b562f38ad4979b01ac4df93f325bd2f1634785011fea1f143ed8fdb215928be1118271219a1d0a142c2850b8905fe1dd9309145e05fa5e0c11b1f252ef634790208c23127c3084b9f859608725c9c27323212dfe61e8157195d2dbe2c187b6837703f422f81ba910322049454b5d8a46216a524c3bb14911ca61dd906283771a140dd4693a3ba476c7b646738fb6040c25191b7096e19cc39488230d26088c9f540cd819a376a5a0d4af0d1252c234fc5f50d3d2c960188203034d28ee1f991168fe3092ca7443b180861fc2066cb6f07da2d740358b9f1a8e03342ef93470c5e52a43e2919509ae2f02066cb6f16ba03340358b9f224e351c87784331d4d069e12791090a8611942d1869d034d03365b78b5d00d6033466683b11476010c0288e77268e1f1439c90cf16fe01fa1d8c0cd16de2d7466683b100d62c94021805121de10cc73a4b258bea35940158b2527a235a412191bb0f2a17a46bb83db87b6445a592c02b045a2ef251dcd65161635ca51cc57d09b11a7e129869f0b410ec60358bc5172600ac1d88a3b1472091c95d8eac947346ec03f87370e7228e43e293471d5928ee5a08d7287632f140358b9317a62c945c9802b179a0ec48dd807f0a66171c39b873914721f1495c8a3a964b010c0158b2517ab08b42ad4bd3805635d4568c5d3094d0ec65e6807f0e7a1cdc39c876d0f561f1456883b123a12f361168b92978b01ac67d92bb1969014601581a1045a014403f4bbd8ab635ba5b7cdd716de2ef411385ed23760004a2d8bc1886637825bfc02b1ba92dbe5de8b6f178a2dfc2ed8bc0978b359c95d8e849783484c00092b096df2ef45e08b6f1d092f062f682272376110400087c30f5610242a78de4977b2ef40668cef0bda10dc65a804328b610cc67b4bbd819a33ec2a78cef0bda2d2e9f6880f16952ee63b98fdb2872038c8ca918f247212c41378112974f3aac7524b9f9bca4aec6a34b939cf24aec6b24b7ba51e20b63e288198e721dcc1c447f184f615fc84e4721844a09cc2bf911c8a6f08ac85844d98bbe3d1a0f9c5d30fe507ae29d812e819b03340f581f31bb600d48c58dbf1f0a08848c1924712b6378c6a38dd909b20cc429b81a1247218e63bb87cb268d14de2198bcc89b313643698de489b32f6c73c41f383e639ec5ea84d883e714dc0f581f31f26049c5cf872102ba18e46fc47219f26049c39088191d051c867c9812717a61c844bb45378a6e1614066843b0512177c30488c70fe239ec1388d6a8fe30334144853703d616142ef843b0c12231c7c981270fe2) (ReplayFast.packedGroup 6 0x3342c085ad0aba49242198c528c6f1f0c7aa8f570086484c31b82711c0918de3e18f551eae09c473645818086484c211cbf51be90b2620183e50086177c9a387c51fb6033490992870592108c31b87868847027c1cc93470f8a3f6c3ed81b50a021ffc6f442c987ca0b249a387c51fb6160463842c988060334021921308461d3c1648e048e9f057475d44238a02010c94387ff17e90f9604f813b822a3e4a073c1f717a1027e04f813b01ce4d1c2ef87c51fb618dc6e0413b8276027e4ad809e827704ec07383e51b820aa46e843e581ce373c04f813b01ce027412a85f521ea4ca42998dc11b8a08ac238409f81ce027c6e1413b82760f9492480e71b9d0f960738c428277027404f80e70276027c0738403019a0f946af84371ca610d4a9f8e4e87cb518c72784331102394a09dd07b0246316c8aa8c6281cf0f9409d80e70846256c9a391e3242a1f0c7aa8df5203e18e621b8d488847039c09d83e5013e02742b993131bf204049898df907da108c2548e01242a359a2b9d1e31bcd039e07383e50ae6256c9a387c51fb618e4016806b0112088451c8d488c734d1c3e28fdb0bbe311c31bc53b0f8116062be822f09b1039e2b9813b013e02746248d4b137e049c6fc850701ce10d4700457397ca04ea0b7c1a102dd0f962c083e5027602742b98c55005a01ac4df8b230112355c07e8e110442346a2b9c169087618dc6ab81570ae518de80f87430e8a1d447f087af22be4be46f98e3b262610cc70893c11c69160688683e5813e380c04f8035013a42ac6fc813b1f22379c28380e71c0210cc70285d3088e1f143b9834085b33e44701413b813a100c7ca80cc813f00d409d85e708821f2c3c18403013e033404e82d9059237049898dc5287a07dc62183e51a8a159c21a8dcc87cb057409d42d98276179c22087c30f7a3d543e587830f8a1e743b98fdb0806027c066809d203e0b241f2931305b235348b884351c1d0b6620182d901990f962c083e50e5e37a2164c5e708821f0c3d587cb0e4a1e0c3e2876904760b221f2c343287a2fdc1f281f1086a37c216cc0350bce0b621b6c1f728790b661dd943d020207a411f8f5f066214cc91c82d906d904ee09d809f08064df406645a78b4e3e1209dc13b0c7204ec201809f019a02742f6863718c6391c0f890270f961e0c9848e110e5f049c4df4637813e100c2f68035019a02748558c430e5e351496f8047137e10dc21a822101fa373427a86371c8216c472a472f8806027c06680431fa232346e684331ba118e67c88dce8c6f17b496487cb0f9a1e0c3b283bb02fe2f8a09dc09f0806033404e863726263e4470881010bda141c09d90271c6a1f0c7aa901f086a355a31bc403013e0334148809d17e60b1c04f809d0806033401a90ab07ca17b431b92df137e10dc11080fd086a141c09d8a290b6237c231bc5ed188e088c73a43e58bda35241888d4c85b7153c390409f9f2a0276022809d07ca100c04e809f268e1f0c3d587cb0e4a1e0c3e2876905b603340228abb25be37bc11082c88b071a9c305409f813e0b6a1d8c54f07610b6e16d809d008a0f961f28dfe85b70b6c2c0c5ed0876100c22a42dd98a2478c6f742db813a011416d92ff025a455c71742db808a37bc201809d008a033416d8c511c5e1d3c8af8e311fc241743e38b211c650b6e201809d052201147d080cd087618dc8d241d985223e846288e0d22be1cbc3c7409d80b201140ec8f851bde09346ff85e7168a057404e41d980b23e141108f93024201146e58e0d0afa06841988639043906ce77d8f911d69016602c809f9f0a088402a804517fe377c6f78dff0bda16c44bb809c80b3027c7c980fd1f0a08844ad803525ba016402283ed1b9638346f783310342108c91c84a916aa38b42198e30813f01146e58059008a37fc6288bad244237bc3e292d30ee638340ae8a81013b354c21b8e3080b300d40228059230638ba02cc0451b96011401a8b8b171e37fc6288e2f04ba383419882251f263e4407e8def034200a40f78f6d145a1cb4395809d013e1da43b980eb03660874137826d05b60b742c1858103b1011602283e5006a2f7c0228f8525ba256c11080591b9e15f49a386610f8a39047ed84d880b30fb42518059232a495202cc05900d63e4c07e8f85044200d496e8e11021238ec6ab8b990abb10cc71a40598aba0fb4251895b006a4b74a049195189637a439687ad0f8a00f40148ad900b115767c2822112b637cc2ae8c5497bf44340224abb957626fa5b1c7d51ebd297e2ef85d31e011a4e28080cc84bb0484676404587da011412e8dc31f224bfc70194091bf109760228ba504ba3e4497f8dcf0cc2371212ed25f0f8a1f6c1f6825c8ce710dc6ab425d894646dc12e857f232a355c2b9c4371c7511563ea8aa284bb455c884854301fa117c87b936e808b100c5ef8455019a140434980451bce26fc96f812d04ba1ffc70140458bda01146e08d45086e4b7c6e882210b61011620180cd23ba1f143ed850107da12d422f929f0a6639240228df31a92477c21b8df4808b47743e187ab0f961c943c187c50ed2011411d91dd0f8a1f6c28084b50206128c25b863b0ea243c42f687cb0e4a1e0c1f681f1261215dc2b986530a9a11843394693a3ba1f1c7f086931bce457c624469394be37043498c4294bf47743e587250f8a)) (q (ReplayFast.packedGroup 6 0x2a9c8cc81ed0cae1d6a028c407004e23448e4805108464f3c229846d086617d476d93d10462383a236c4331d6d114e201840700a248548e484230d0203349e78edf1dc24d04140442380a2101c01391f128de37ca03ec407242a014403e8d85279e18e2203c4230866101a211c45321de108a203c407084701445fc842288a701446f844098bd2423a203d2bb08a50b2e1f685df268e08d42be87c50f8646ec3db8fdb0ee6038c3d5800500023eb42c592390812101c33a85390a6a0b2c32b846c8c7310d4770445588be4a0a229c0511be9108e0288de700a217b492f822723761f1400280010ee63da48a3842280fb18e4028cb3502fe01f4229805108aa08b401588e7086e19162198daa88ab01440158ad10c89114e03e863708a601446c544538c6e00ac21a8ef929fa239a03ec45300fa014422a802b045a46ec3ca88e70bd2127c21b84331b6d127e2fa83da88ab100c22a8051093e17a42e985c700561c4c12187010cb6049487547138f2a239c389806b086a32aa389c3db1b791c06647806b1b25196e70a93410cb601ac658953f1959196e6db953f1b7901f622986370056100c380865b019a01f42f48e07170608849a1407d8c6e10cc015843b088246ec3e2822104861ce45c18df900fa148435680fd0995196e58580250c6e127c2e385e91c0e1a9488b85170a82196c26286c388ca460436187130e320f7433647018c6e127c363c5d31c0918ee276846f05b9114e585870108a6329c03580511b59114e380849f0b8e17a43a780510056100c2298b0b0056011431d806b1b761b1c1f28db28d8f0f7c28b86c706c2099c91591ee8e9f174c5858e3a8e032c2c31b87011e0200ac0228433100e239c77f47018c6e011421d88070f7119165de8dae8c772c2c21b8c3c80a3010c0284637805617b4458462d9eaa1eac59491988b5b146c48e458182b2307a2b9c04519b515760228cb2895700643cf44a784a6490224fc02b094d1156066822d00564d0a229c0cd045a4d0a1f2c22d11cd0b86280810d27690b7628b86a512264d3426242c988de245a0ddc04519bd05660ac8c6e836b1944234417f80562f52073c7db27bd037e013892a818f046487540c3808a333a056c4331a25027e0228c12813b07dc58c40598b1619d422984aa808b01148a1809e808b01640228bff01850166061895b00b2100c04e80450b0a332c0668d53086a161421d84370a3a4fec304891c813b0274a2f80451aa6016663380458186256c20180ad018e016406680c3008a14bc280843f01be039c12d92de81cf1f2c3c18e111c06355c2f68437286e38ea06fc501087e1f0c7aa81bb180d01660328058818f030c4ad80ad01860114063852f0806033407380df1f223842073cf9118a9037e8ee87cb0f060b642f683bb03ee089415340c7a8be045404291570442355c62a80e71c0502b6061895b0806030c05680c7268e1f143ed80cd1fb606d4022852f1bf2177c6348d4d168a10dc70940c780ca027a056c0c312b6100c0bf93470f8a1f6c0668fdb036a030c022852f01be37e49a387c71fc21f0c3d587c50ee63f6c2ef8403019a312c5c08b7d246e23440fb800500be464405680c7045250e491c941704de19120bfc0c312b6030c969804528be177c0bf8b7918d1076613881a106622bc20bfcd4b176a3532061c2c9018605fc606817f0186100c21d80351f0a460c11087d50fad05fe16480c31aa6076421a843702fe3bf4a9f8ef882ff4b7c110809f137e046c201945f019a05fc06182e083b300d404f80c302fe0b246a9840328be033416e8e2f1bfe2c240ec417f9bde030e16480c307ca05fc22a924900d6355a22ac403013e04ec06691dd0f8e3f848af80352306027c09d843b187a10dc5bf417f87ca030c01a82c9013e0fb4201845500ca03348ee87c50f961f0c3e687db0f061d9424f8b090aba10d496f89bf086e08840bf83918f7638120bfc0fd008e140406f843b0bda07c40bf82a70546383c1e0826b0e024dc428e89830c760e4407888de8abb352c04f80351612100c03280cd23ba1f2c3c185ed03e24c246a6449f979a355a22ac3e50186027c2018455019a47743e587c70f063f848af8c55189200d458485ed03e24c24625445587ca0b2404f945f18524854014845511a2359a22ad15f00523f8446887c726ea36321f2c0c3006a0f948c18df287cb100c04f82c901860f9406691dd0f8a1f6c28080350876115431c849f086a4b7c4df80fd0aba15cc2f685d31d7515ce201851d123a1654200845f234e42ec2a9862d1dc1157621d8eb90c1217b453f449f813e100c1f280cd23ba18e43e5880f1af2127c6c244558806027c1f280cd23ba1f2c407863908aa31cc640849f8bda507a22ad2151be90f96a2f8d488187027c201813b019a14043ff93470f8a3f6c201809f059204ec06685010bbe1f6c3cc80c3073237a2061c585013e030c5e68d488187100c04f813b019a177c061843b08aa31ca061d3470f8e3f843e287730bbe0fb44fb857303ee234402f86570a9a2ddc00280c3018e2dd45519191282e128424f85390fed0b26164855d0b020f942d68e310552377a2d6c55d07ca37fc7e88e3087cb15741f284331c590f9620183e528c603322c0cdef0abb0b2420183e5019a010c8ee9287242616042d686370aba2fb471d455d8806) (q (ReplayFast.packedGroup 6 0x32cc0288159015a05a4022843b0806101c0ab806b23aa3502203c159008a108c0228cdd0376011421a8453086a014420380ad28ea150c2a789790e42383a2c0c6ad133106ee0dd8159815a01140ac80430b0118b62a189788aa34d3488444078aa2101c02180452426337a2c0d2870cad1546056840700864a1c2a84407808a32cc0228cd9080e02b42018169087601542808581086a1472203c0ad02d2011421d8437080e18b231cc41b1205101e0ab84068c5b01146688045084602b48ee87cb101e0114a0f8cde8b03106c47e45778d1a14e42c442cd859a2e7a2aec6550cb2488a056c0ad0ab915ce08c8fe4815b43bc0ac80ac8ae317c488b455d815a154602286568a6b425401b8401287647ca26dc5f10cb5125e3328adc892b139ca5e41e589465132056c045015a337a0c0cbdb0ab902b60568403019a125c0c0804503ca4d1c90987c50016010c3b98b931971079668a8fd11989060621d860900a2100c90a8495005e011c9bd81e50aa615644d289830c560c1c0c04497892e011490980431965125e0358045242a308c21a8369184112560228c1716da308a238c465221102b605681ba88ab2c948ea42dd80a2093c89c8203274a401c2e38b16815b02b42018051087647542018051005e0b74127896d0406150c8b59333080b153c44d89250ada24ba16ec2dd062f176c18b42dd808a4aec65c40c380324a22056c0ad242a06ea056c403019a0144022843b01861014056843500d6011c16e8d3d27764dec2a7860b0a2e246c84a91090cda4d344978487122910160618403019a0144022843b080a01ac02382dd08464eec22a854f08e2182c6a1866f211d11c626784030c751156066843b125a182c28b84ed12351016022953f1849030e02280c3015a10d40358d3d0846344c18bc54f169502b602280ac81870114061806b08460c5ca258d38862f01140358423099e10ec27383170c1616b218bd3750f8e1f4c3e187bd0f5612742738051008a01ac21186d52a4e153c2a88b4308de15c426d83a118de19e488486bf08be20cc24a8317092d0b7602393bb005e4bac4b685531382084c12c8948818701142c08c24813f1a9428b83df0e321b24018865b214d014603e8051018501f6028804500fa478c154809f05ba35042198d3a85bb027c02880450cae01f48af8fe10f8e0aa4028804505ba4ae46a142dd808a01f4154805108aa34e416e85ff0d4a16842cd85330809115603e935d22bd101603e822108e1027e03e915f0e56027c7f087c70c5a10fa04fc07d22be1cac3d58051008a027c9ad84370a690b7603e8055080610ec20d81f5225d027e03e915f0e561eac1548051008a331c9ad84351a7901f6028804500fa027c877865680fb01f427c843f0f861eac04f92f9008a014466f40c789422dba04fc09f05ba031a167d27712ba4da448f4159808a10dc65940c780a201140638ba519a1031e0638051008a056421b8cb882b301440228159086a32ca0acc2cf03e217b404f807d09f210fc3e387d30f861ef43d587cb0e4a1e0c0288045086e330c24e846f080a136c2a486bb0c7209ac2e285f1199219942bb8fd30a661152063c07d09f210fc3e187ab1eaa01440228701008a014403e84f9087e1f143b980c7198e4c3465c40c7818e01f427c843f0f8a1dcc0288045086a34f49868d12818f01f4028804502b2337a04fc051013d01f6028804500fa031c95d8c250ae610cc6104573a1de031e03e8051008a304421b807d00a2011461285d3289602b621a8c2080fb0b3c03e80ad00a2011495d8d39086643bc69a40ad818e10cc20180ad019a465c0288572815b02b406386810bd216140128051008a43bc21980310bea2cfc69f86a50cb60f7c28b93a9214d1a06063804300a20114a2d86568cb71a9426ad1170a2e196a063c051008a031c2e98cde818f02b402880450806031c0668507088e1f0c3d592f919bd031e021945b0062031c02880450a1e135449486812576350a340c505264113562ff92a51476240a063c04300a201149098d3c815b01440228403015a174c2f685e91a2e381c2198d13232e4f5406680c719c502b6340804328b6014402284d501591c0697c8c008d03014402286751a2e13560f884d48ceb3f44668465b87e6131226ac223179d01f6167807d05bb01140288c6a80fb0144022807d0ba617b465c84371a2d01f620182dd019a01f421b84d48caf10cc66d463984460a8a26ac051008a135428384470f8a1dcc0288045261a337a03ec40305ba0334283844700a2011465c81f116b2331c111807c85bb0b740288045086e18e465c457189da15c47e784468c7307c416e822300a2011403ec07d0a6b10cc66142dd85ba01440228cb909ab345c21a8453a896344a16ec4410f8a1dcc028804508a610d401882dd261a34f216ec051008a10ec20184ed08de54fc69c82dd1a86182c236c929211d114e22087c50ee60144022930d198d108e2e985ed1a2d101e612806b198d0b3e167804500a233721b4d3470f861eac3e5880f0bbe153c2bc9213228a16d426a8ce6859f177c9a3853b036f1f147ed87c080fb13b4a2d846f088e002c00087c50f861f1c3b487ab0fa606dc20285330abe50149414051880e01f402891cb020e480c013803d07da4f3c27c924f06d21f0c3a980cb018a3d5416792e1169e) (ReplayFast.packedGroup 6 0x36fa322c01707de0c4c01690ab1c1610cc83d8ed31cc23a5c11b854d026e0404652459f854a391222ac1411f850fbe00b8403020e115421b843307de19146d1846f0b3d191600b8ba11c49167e8848543269a15c49b3859f123112be0828dc887df10dc1f784550866005c7128017293a1cdc257462f8a6615c2310c46f0cca24622cfc6651b51164e5c48b870c6116069a88c5e8a4f0484705440589d234ca083c107080a149c22a8433224e005c6f68e25005608b4a6d807e8a4f005c293910d19ad1536021801722c2407c7304527820e115600b8dfc820f041c00b8e2283b313942c941078a4e041c20280170b02010c00b854d08aa382c11285871b9207648ac458780ca10cc00b8ddd232e38922c0c54d26a2313a2a6c0171bd911560f88043002e417422a85eb1c55149e20281070626010c00b91590e861ce4257d1531bd9041e7c88405002e0c4c0838e0b02224442083c4050626150c00b805104b2171c2d184af0086005c888827101fa041c9828dc903d252e2258c4371aa112be1488a1c88ab09c41119304880f01448729108875717ac1de868b09f619941d586c50df5101621b842907df005c6a843ab8bd6149a1c8ce0b0e52511473e437188de2a1a1b4c1d503c6264a165c2cb190a07c463c4313802e335a056c0ad185d0b2e0fb81f51d65039e1128ef0815b08dc61940599972089465d4045804e08d48dd4017815a039c1f780590626005c02c8044802f0b2c00b405184b226aa00bc403002e014421d91d50627039c90a8e3a85970b2c02891270ce50b2e18985c705950c4e02880ad01ce009c18989ab04424722189c8d11c050b2e05680e7004e46ec113859e81cf039c18982cb015a005c1abc6cd18ad0c4e1658017086635da165c01718520c4c073801718ae0da41654313802e10dc61442dd8a861602165c43518a5039e00b8c5500b3014489580170876100c20d40178596010c02c80e7002e02b41f685df268e18bc95d8aa70f8a0e7416e8235237600143b98fdb232a038c7d692390962044e1ab811285bb042c943818129dd0b2e05682dd00d6039c02c80171a9a044416540598626010c07382dd002e02b402883ed0806177c9a394a9154e4a343e2865904d615347ed8773062e033408680ff28b208d42be82cd1f5a01648ca43178406401a189c05105ba092c07380fd00d6080c00b80ad0bbe4d1c3e28fdb046a15f4071858b1a8a14cc896918c85bb0b741898d4b257643bc7368e0486270b7400b93470f860c4c165d3470f8a1ce405682cb28de00048a3431387da10dc21a839085bb039c16e80170bce11040b480ad002e179c1f687c505e3090439c807f000a1dcc7ed943924720d5c5dc42dd8806033416e80170bce409a16ec0ad002e09043e2873900fe000407380ad0806033408691470595039e00b887d17f602b200bc2dd00d6039c00b92bb1aad0b760738017062e380a073c40300a2005c16e806b01ce009421d845525762d3216ec0510a86039c00b85a5015a10ec2e9921300021f2489840e7802e1694028802f0806039c101824f12da45ac2a1933300a2080c20240e7802e02b42e99213000246ec4e380ad002e174c909800124321f2c40787c3257616941f680e7086a507c1c840e78f02352a00bc025080e005c71d8407004a005c0358d57008b10cc322401780a210ec201912705ba011407e8051040645ac8848651049e150c00b81fd225a449c01780ad0806160c23480cd0c4244e4178806f200e0f4c9d28f5307560c4c2e3938d07160664220868509c61f1471880e71ba1011602891270876100c02282dd97361152022c051049e080c0179127080625b48b58543225a01ac02280cd05ba3562022d333015a01140b4899312ca171c098812b06e2110407d8d590266161a203c4071c062e942574645a1de38d2257c4af080e38ea257c673080f101c2578ba51c0912be257864521de39b2322c0ad0c8a08f4138867d24bd19162199414895f010c02891090a8600bc12c89791356168c87385c70d0a11043e18f55233204cc8ac845f015a11a422c84af01fa03d46e181071bfd12be22087c50fb612bc6ff440780a244242a184070c8a381402880ad080e150c8848645044e356421a80ad1c6e17b4473800128b5191622f8571086e352c2f684410f8e1f4c2198d5511c2356a203c4071c0a167e21b8d4a880f01440568403080e167c1138645019a195407e8e690cae36bc0888d928caf44240a5898327ae03748ba46458caa04340858f048b3f101c02885430876056612c81590b3d160e0868e30880f101c21b864500a2150c2c18685015a195c4d582210cb617b492f91bb0f8600043d584332959196ea4680ac8caf02b42e385f108821f2c3f6948d1b2236c41de86650a0a1bea322c051015a19144d582210cab17b403c4645815a171c31dc22700f1160e056859b0b4612542e38221088246ec3e180010f5644dc6a681110c8912562cd85a30b8e088403c4407886e014412c89ab0b8e11043e287db080d108e28d8f27059d101e2a182590b461a14884845f0866354c24a8d54837709c433e41818866383a0acc5830b4502b60dd8159110202b20acc159008a101c2118181198d108e2118159015a05a4022843b02ae337a229cc1326b6336a211c04519a201140ac840715aa2d140dd4407808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc7fd8255111a03340af8b8309b619e464a8c5d186a050c35f4679805207d433c92cd1a9d18be340842f0c5e03b404f8c4c8d7f3174645822b1f522642317c433086e10bc076862f0d7e3ba49a88d968d7f00a436193750f8e07d47f086be8d8736649a88eea8cf336648f68e588c5f44340bfc17f0c41127e36a851a87ef1cec7f08f4e82ff03b433c809f01da18bc2178c1b02fe320c8a985ed0e721f142199267192905fe04f862f01da10bc60d817f07ee041c01584330f2a127c9ed462f885e03b43178cd48d8300ec659469f8bda2252317c69f02fe03b436086c3086e18bc31b82211b0e2e0c05193528d8700a41fb810711cd1b0634f80ed0866386a35fcf4f1a9d1a7e0bf869f045a18be0fa802923761afc31780a28d3f1a7c1f2c02907c91a7e21884330d3d1afe7a4906a8d3f0fdc70789a70e763f8401481f51e9e3552346c759205505fe0bf868181da19e62178dea8ce71e543e187c704423d547f094f482ff10bc0bf466f8266410a32cc1f500524d747a746558cca47f428d8ae48c8b04447044587a4060332188d24f23b6498a0bfc0ed19aa161c076817f0621027e21b809e8a131994699409f885e027a26dc50b09ea3c72204c3bb27d10eae774881f1c950c462198f10813f027c07683ab062210247628d951dce3a2c13884db1cae191468f802d20ba42ac7878f0707821424360464581da09c411180ff12aa10cc78444db83e209c411180ed0b3e347c01588d50b8e17ac78786a701da10cc2cd8f090a6605048e88767012910261d5809f01da033420484db1d6235f472185ed0a0e111c09b827124d61f0a26dc09f019a0c441d580ed09b6361c28385ed03e2088c22387c50f961ce43c19153241a32f482e8d9e89b7027c1d584db0c8a033226dc0ed1bf5102604f80cd06220eac076859f0812340c7588d7d0bda141c32b8446881303b42cf80cd0caa136c6c38cbd0a0e102232ac22d0446343226dc0cd09b619160f885ed0a0e191496444db819a03b428384db290610cc290905d2886343226dc50709b63ba43e28739262e34342cfc03116110c460768e1701da0eac18885718ae23ac41128ebc8ae308ac1118df8862303b4219809f019a0eac1888eb11afa3af476485ed077609c40a091b2862303b404f80cd075615c46c38d8f0bda0c422b8c433019a03b42b8458183e2262a2b8cdfb1c3617b40f882711315136e92792c91dd10eae1d5809f01da37ac70b924901da136c1168cd489b7033412983f7249217d4076843314f614749fd8a19288617a46944107820e340c1188ebc875703b470b80ed249210cc2c04107845a54c204fc42f01da385c0768deb020e03b404f907b005a09749248dfb005a022411081f11c3238841d58e08820f03b404f806520f626fc07e85f10866041c6be859f1d8d041e924802d04ba37ec2f681f109b6041c6c744db913a3f2c6024409a7ce454a051c5ed13d1027e21780a3006203b404f84db1dce3b146ca8d1f17d22fac0f884090ca9136e66a84db17862f5c32c8b6489b733542c28025006210246f58571005608b426d45718c6e381a26dc5e92375129e9308f1c881315c42f884db0a2e1a942a086c307f5027e05180ed01a6385c66a8433013e2f0c2c38bf0813f17d4018809f1252129c2048ece894f17d49e884a6814710bc051465b9f4e514410582f708f1028e05180ed1c2d195678785eb11a9028e07680a30caa3b1c6cb8d211dd219660f885ed11a9195621980a30caa03b40bf8eb11afa3b249308657844e06ea32ac0ed014632f46918d031a1a07c42f692d10c8b1f2c3c182232601028e051862181da17ee2178e168147034c0768433085e028c7638f111a42161e01583e4814710bc21985f50b0e028a2cfcec91732390a2c3cb3917862d945f88b3b045a139c135867d087d028e21784330146160666a8deb094f38244d387390f8a498470d40a38bea094c34f84a7274a43d413f820713ca028a2a6d3b127b113de7f2819a81470a0c01894e523024204051802286270bb432885412505085e5528d4c820f17b40168089044226fc07e907b00ca35246a28d5303e2041c2198d54820f128c27392d10bf61f1422f87510ed24a0c96d853300064742076c0ed042e10dc2fa8017020e47ec9e884331ff6382c6a8801706261d0c3a88ddd1c4a4f046e4421781da449c07685f5042e4f440834313a332115400b854d1d2d085e0838313086e10cc00b82172a0e4f946a8801709ee010c00b8f550b010fe61fe83f90032130c3cf45819bba45847124217842e100c076811921d6052421985f5002e11f48fe8e250c4238aa27bc7370962020a10bc0171b9210cc10b44b1805637b210bc437002e354400b8cd7002e382c08295071c4a13dc4108003221503b60768f91042d0fbe8cb8cbe842f0fbc18940ed820e005c25880171bfa0fbc00b80ed0866085c5d0859e842f10cc00b8e25042e161c00b919719e9085e00b8065023243ac6828d3308de13bc0d0822321fa28bc13887430e8e10843b987eb09ba085c099832f28f903b61f7801701da19142198e25002e022c2c08e0a8b3f327c9a88ed28b03005c2c082250b3d16062c082230549160600b85808c8b005c6829351183903b61f78017062641ec01690ab1c16191422a91990e8e1fac112859f145e09c421080ed2342) (ReplayFast.packedGroup 6 0x3e40ce8bb70ff10a5e22d829704b21e349569108852f0a84028828908b63f1c1d2851b06be381c7938297123916fe08b80f688ff29f456286e115910a8612789aa853b3f1c23f42999e4a13a479540f9853a0a6415080f8853323cc14c88c68b7b13140c784cc8b63413c9dd456b91c624cc1a888d68aaf2b1456486d7158d136e127867688ff146c1af445b8a86166a211c0171e663f446d444078ba217ac77b4395872a24ca1d2d36722110e56479835d11ad019e0338e1886bf0e541af89310dbe24d21cac923123e1b7448e43818baa507a1bcd21116490dce1a18af686df0acc58341e78452079a14dc22305350da600c845a86331bc437d407d835601f2070c38f01c10bf62d2948a85bf16944174287899e0a1a167c63d05bd0a962c28a5483cf173c0f3429b8baa16c2142c0512261078e2be8726837708bc3b1418d804e31320b3c18d00ed03e614d88bc811702ec0b34067a3fe3352028c08b037601442f880f90e021a843529109225626ac0338a2b038903e60f1808b00a217c426d842f03761a9c35280f9221244ac017899306d2469c9db82f50729078e21b808b09b603e4017842f0376014437e85f106321a84999866d03aa0bd417981e3050903e621780510be2136c20d836e81db0444876405181163e4421b8433011644ac2a180372212449c21781bb01f21c1402891d50d5a130c25e8fc501da07442cb836881db0f9c190806d0d890146076842f0116449c88480f9037601442cb851b1e4e4d3415286f5115d0a962cb912b0a860de416781d080a3449c20380510c4a19fc5228557074903e6219808b1f221614076842f0ad606ec07c866b09b6022c8939109054a1a7435684bd086e1bd4253874f0cba170429a42a5811603e4217912b22124d3421140f989b61614076842f0ad606ec04582a50b2e07448848b9503c60a4c07c82fd22ad0a4e34e86ad160614d207cc08b01da10bc0dd82a50b2e136c0e888130bea03e437a847f0b7a146c793951a81f303b421785f5011606ec15285972212136c0e888130c960e041b98dfb0a363c9c23480f90b7a16fc14989731436281c3414293a8260a4c4e24649805e204c7c39291065601ba152c5f509b603b421781bb0116014421b89ab04424b5c253910926ce192401b86b3097a0da49db82f3243a0d64579871305491ace359851b1e4e19fc1ac47138bd60ef454c8a9d0ada27222fac08b0bea47da2b1c903120a158c480456b804a2fa20ddc433037506d60da80c2892b033474541bb8376136c39043a39f3e05c21b7c8ff112615ac48141bb81163e4421b81ba854b3b9c2798eea8377022c3a9825904421d64380802f063210bc07684a70e520f9c2a18929092a03b4217808b04b237ec2cd83e704421c4c7eb818903760dbc15285bd10f50dbe1f3836f28fa0e8c4d944a79e1e34a47038d9f04e219f425347298116150c2cd8701005e24a42de86c8892b138c57987292746041424a84ef1e110a960828d23197a0a946724105820a371a3adc5430b451d660458f9101161d4c12c84db063210bc07691090b364d9c28d8f2708fe1c4e2de952281e7030c07941bb9a32363c0dd87128ea7136c2d146f58dea37e41138d188deb08941188d0c874b0e942e2447f9a52289c37a445b88b611fa079c0f313cd1ca669184f31a3d1bd67878f171a52385405186f48e0310bc20d87008deb044403c450b9212142c8bf90508a172ae455b86d7156911fe05e847e87a32ff467b84ef19f90e1e394838682ff142c0bf432d88aa54046b640d781ae123a102c20505c60f44068832c8ddb1bb43a986f10dea24da3a9c8f50dd223da14bc8af052e23023a7d05b29aa2eec37b89388a17142c3a78e248a17142c75584f31d3d1d3e2748e228e5313fc27982271a691bce2738d3e8dc71b8c27484ff1de51b9643c88770dd221d2371cef909e63bc236dd3330e291a0e4b58dd28a9b263427a9422880b24c449a86d712650ebe5748ae70db62a421c3c22708090d2e1e98387075e1a0c1a5435f8de61b8c49c434b87a615320bfc17f1c550d2647988e3069624ca1a3c34706920d7c1a988dc8693229c1a488a8868f21ac433834710d9188631087290dea1b9449c472992621b8449a46ed926624c437688f286df03d407b836f01851c862f8859a868b0d145358a5b06a22a7a389ce0b253237e2380d12b01151bbe4a886ef15d61bd454a46ef8de21bbc3748a928df71b643778a968d9324ec58e8bc711e91b160ca89fb03391b0e70382251c291afe4ef88fe8d0305c470a94d5127519e64a18a210916285a317c62f13c629c2317c62f06ba0d44534462f94a20d2c52c462191e623d436e88f8868b2e34531834514e505c60b888db06960d7446744db8a86022a202cd2b080a34b21acc6f91f322b943708a9086ab0d644fc835514ba0d34536438d8f3e16721acc3b706b227e218cd127011505fe4c38ba68117022c310409f813e0bcc1d18fb3071d027e1c6838b06323eca045c0ed085e37ac0bf862f011610bc04f80ed189a027c076817f0c5e10bc26d820d086600a421b867903ea1a042f685a723491a067758e4b1f62361a33cc0ed085e05fc3178433086e00a404f84db041a04740fa86790bda46947c290d70b2a0fcc4e946799dd6361c9668f4f019a3f8487587c7298e381a26dc43323f6)) (q (ReplayFast.packedGroup 6 0x10e42e284050d9d134e0a594c289a30cd41f7c031234e0fea1f1c031245a0cd4315847704de0c621d3c46f1a3d0cd60188b1e829b053419a85be86ef34ac4f98cbe86df0da466b41278bc2377409380d50bae2172093c5e10cd6049a1a4c52915550cb61d389b0824f0fbc01a8175065a4d347c98f850c72245c26184bf024e462c48e8e0b09a6134444389351e8a0ed42b5837706910cb601a929f1f263e1448782210c72462c0938e0b065a23cc1dd849508de151c48b432d86de0f8c55f8f43110e01bc023832c8c73147431c891c87df0fbc2f080d510ba175c6ee43ef87de19ae20a8ff726aa10bc86d463989e2139474a43ef8bc218e40ba83ef0bc24d3432bc2c91c2d0fbe01881750cae17843358cf507de347a335c2410802243c2a38917090a120c42e93371261151e23b86190c5619ac2a346578cae335a32ed21722a1195e2f086570cba05d233bc2f708f9197670b8241008e00c4200853308de197484a8667122e19aea9d847d05ee02f433681c1144212444a14667942a2b4c0e093fc8cbb12c4aa592b28caf05d428e8e2309ca178448e43f18f460fc4a8c44b3893a139434784b28cab00ec4f94527844208fc29380848c97173c2bc8841269518f628b812507ae1aa4a50819d0e3a0cac06c45d78192313a2e0c15f065a2212294c46f1b2913a62378ec487fb1fbc9cd4071808e01c21b4c9a11aa10c661318678854f00841b4426f8476090468241759c0238d4712801702ea179c13782a7063205746aa43878c363e2218cd2d328be3e5442084311c1e3964a048f10854f38942f38319054d09be18c8e2502ea0ff41c3826f02ba330a137c5e7048222d413285290c7a36dc27c864f1b5509b6151805f018b09bc13680c513950ff67128319002e10c469180df19290c66712801702ea0c647c283fd1e3242949c981c722d10ff67c28be120f6005c1fe84e9214a16760e3939289d3179c7078b791e210ff600b91691c350c66712801706323c6469d84311b6617b41b6c65708810c6618c815d0062005c6618d99082a090400b8d99085e36d494783fd0f8a14cc58a4319802e10c469184370b3905d671a8e2502ea13a2153c20d0b8222720bacde10632141c0ba85e7088e1f2c3c182d52626383c1b68c5282eb08342e08507006a179c22387cb0f0650f44ed8e0f0a3a49ec0938221054e03540ba45c1962207c463e43198b82033421883188b8317049c985330bce502c9bc45c1802e141c9bc85c1239a36622e0c7c51fb6005c28385e7137e10dc96f8299123a3c6c11084bf1ec214cc94144e99c6a389427485e70c72170421885d68c7b4f9c41c45d78bae35c42948c6c8baf26849be8c3a8b8333dc9be8c2089d313a4712459d96f63c6a274c5e706ce127e20a8902880f2de470744058c9e09a44158a12870f057461d4367802e386a194c5e712050c7e00b8eea863305746b842d58bce0a6628e8fff12390a061448a4081db1adc7ae909281cf1b5402880ed0146039c0bfc6bd063d039e07380ed00fe13bc0288ef70daa028c14086ad1c160ef454887052a89039e02886d501da028c03f82990d7a0dcc27486d502fe1b8c02880a306520b545118319006a09740738e0a86531b54028840704b20ca218cc6d500a20b541c38a228533014436a80ed014601fc14c865481db03b403f83530d7a13bc02886d51f8e248a076d10d00a203b435e8319063f13bc1b943198ba203b607684ef123903b602886d501da13149b384ef0dde0ea41b340ed80fe01446988f250532127418c8253049e382c76b802b01d90c6636a805105aa167418c85430a820c7ca7b8a0c875f4e4c86d935480ff101436a83af00fe18f424f440580fe17021d7c05100fe1b542eb85ad08090a0636a8ae706e60a0436b83af15c90c1636a8ae706e60a0436b8f8b15c901fe03f80510bde0c12324c54322123efc0e843af863e15042cd407f80fe1af41d745d78daa47f21b9c6d515d20ea47e38372875f175c36a8051075e3f1c49a43af80a2175c36a83af126a16b61d486ec875f48d449a42818daa0eba03fc281049e08842f4910d09e6014466f84430f8a1ce403f802b1be90ebe1d78373a46a1bba140c5e9221a16b436a805106e60a0431ec6ab0cce423a140c05109e616b488685e90daa26ac28d828114310dce2ce8543116a0a061b982811a390d9e49186d912410c6618c8367152917d611887948b5b4f442f486d509e616b22f8c273044e206481645c189e624722d8c10b1e81129e2909482880f382c1de829104e6101c3c484a686533b441398328894f2a84522829104e6511c525445ba61a340a211c6d50b59101e52583a9146d0ca62bf832926190d9601d8b2e86a70144714434f846246ea194c8110b7103b634580ec853b0bd4179828f05850a5e4e48faf13d9028e051840681f33e44150829d08b60a5c35686c31c0e03e402891150846129a14ec45b053a03e419480511f8e0d7c25e9108869b0d344ba89fd069e280a1a6c34d06ca0d4c529434d92fa0d344bd429d88b603e4194805105390ca6194866b0c910ca6017859906523e1c40985b086b31be41ac85c10dee1b9c57e45c186b21be455086df15390c162eb8e0481f3116c14b86ad0d3a0a8402882891f8e00dc2a19109074a130c25e835f1c0e03e47e28a45060a3e3c4fa853481f3) (ReplayFast.packedGroup 6 0x362427580411c1614745e085c0808313ac24e92bf00821f642bc925c8083050424e92bf021e1f643f18f550f7a49743b29161027a025426f857b02fa0104919839f05590f8e0d6806307c63e546ff43e382ea018c0d683a707c637f49ba87c50fb60e9c21884e7093a177c21c8df90d1e101425b822113fd10e62ef92d308224d7c6bc4411a6a6379a202cfdb0fb61a3c5b884b287c719ac62443a786ee37f20d6c06307c606b41d38cef080a305c06485df20c9101600b866b1a190e9e0ba83e300c60e9c031839307c50f1e2ef8ab2872719ac1bb41ad80c633440d683c700c6381c31e81ad07c605d40318393190e009c1f7c4ed07dd0ffe2be832928dd0e4e273839287df08d43ca43d5846a0f520d6c3e300c60ddc20a81ac87c7018c6fe43c780c637e46fe82330bbe40ca1d3c4ed0727177c11a84430f8a1ce480c8c48870f197c2084377802e37ea0cac5170232052c91f819503320f7435c4363802e32f21a4c7090ff6002ca144281a0f6335a0c6d0b323d64c8a06fc275050102f60008f708117022c0cd406381be02f40318123802e387206fc66b00c617b403180bd02ea10c427684470f863d5462a8d5727961a7a05ec06302ea0d2409180df017a1cbc1b1907b019a005c27a818c86c741ec06685e7088a1f343b2801709ea26fc96f92d9086e247411084bf253e14cc1b58f03207a397216ad1cd1af902f603182d501be0d240ba80631ad2179c14c80351f263e1405e836286df184ca6f43638bce210448b84ed24b624743e28183110e135c8ca43498cd6048a19ac0171c1106368e68d4e8247018c0ba80df02460632194c00712790c669df929e831b179c276925b0f8a3f6c5b1412381be048c163818c85e314ec6c042c98a7630ba0c6c0df0246018c0ba8d690bce08347ff851d108e276c7d0857d1279048e06f80630bce05d40918f9305aa13b448e84bf253e14cc95e41238862037c03185e702ea4b4c1648123010a13b492d87c50f863f6c2be91cd28721a140c68c410a2e211c9d18a32831b473411085e71a9a07dc0c642c981be10c4031817509da496c3e38fe10f8a3f6c3ed92d30bce15f48e682c90386354a164cd91186607dc9b692528387514c8428c2a831b405c1b1835d12d2070c4bd40df80c6063406f81df802e33520c6c18d00c6179c0ba801703be037c06684f504df24fc6f540df8cd6037a0efc063002e06342f3817503be033427a88f1000251646a780cd086e179c22287c50e721dcc00b83891c3d077e120806301be179c852859d116906360ba806301be063410485e7002e34a427692670f86077c8e68cbc83bf10dc48e8d270a2e192c690418d8bce127a06fc06303be037c6098ccd0bce419a06fc06303be005c0ba80df019a13d40c688f081bf018c0ba80df09da496c3e2842f1032315a132c4ed127d077e0ef8ce10412018a0efc06303be106c19441df80c6179c0ba81df0a2e193c276822904ca28620efc06302ea09bc271925b03be0b248d5843119810b262f384e324b61f1424e88412329077e92d87c50e72090404081690bce077c959426f80c605d41048cd90bce139c24e884716e908262f384410f8a05a412080792376077e00382f08047013422c845712c6008a093c517024a0f5c18c926f263e0672031ce270bc2049c0ef8f95024e077c10492d300c605d4137833519223274164857d177d014e0298022866b049c0ef826f00c6149c0fb841b070d03b633f80ec84df018c1378c4e8593382c23d8c9c84df05d42188e230caa35420efc12703be0b243278e2a83bf05d409380630412077c13782c99c1608fc819426f8452313c0fb8343035605a421888b5113a070c83488d7124e14e41378cbf00760dda137cf791efa0c3c1c983c684c7249c498855f1259077e0ba8063041200dc20d8c4f03ee274c554922d08fa2aac0ef8241074d077e56289d30c3615a40ef87f9129d08262f08063041a0b2c44e40638bc2018a038d34d08ee01a494140638cd600c4093817500c63e4c032907b02423e14705822100e202f416480cf9e0e2d9c72b40bda69a11f494f81c1017901c6705807104c64a7c06e8f5d019e13a42378f0714f2082472b42639c1614cc7d180cf09d211bc7838a79133a395a067ce0b15be1a3c711407580624eac8d38b1e80e34d3423b8069253d018e0ba80630cae00c49a6847d009210049a6846b0452151c333406380c605d41378071019e098c03a43198a2e1aa4587426380da098c7cd82c91d8a14ec4af426384de098c50a8943090a285a067c03108ee11f47f8861905ee0c1c02489a50cda082c4c9407180c605d4034847700e201b4067407182ea01a423b8071019f09bc03ac2631346285c0f884e880e309bc7d2831880d3186497e406382ea018c03a807107fe01a45d49333139d01c60ba806300ea01c42a28cd712b254eca8a92eb086e26841a44071806201c41b7407580623fdc0e38075019e090450940cfa2f2347a03ad34d07f501a698f89ce80c73fdc19a86170a56018c03489592a2901a603180cf066a18ac23b852b0a6600c4093817500e201d4a8a834900723e041f7851700d1033e68281f113a501a613784b125661cf439b88031eaa1644892868527460b2472b4063866a14ac296862b0c2a00c409384d107c6033c0318f6700d2492c18080a709a6))) (q (q (ReplayFast.packedGroup 6 0x3c30480cf0a860562140c105050107f6327811707ae1a9c884854304b20dbc0fe838f029a0524a394105886e0da2067c0cf05ae0d8c08282ac863f4bac2ac89a508020c1c86e42ad886a10c418f410586c6033c218833506c60ab400780710a2e0b5c30486a52746033c218907b0b8e0e9c0828cd4874f005c1b1cdfd1c16003c16b80cf0862171c1b18e16855b033c21a843105ae0ab418f8431008e10d4007860907c63bc45778ee71dee3bcc24e84e508de45443d887eb09ba04cc4c185bb12290ab60678431086a003c16b86090b8e0ab47c98f9125be03f41108595074e1084269801727723b1a210c36707bb139c24e8318874f0a0470b42ad819e10c421a800f05ae0e9c19a85c707ba0ab425843e3806210e2156c3dd19b60ab41eec23d00f2005c0888e18879b005c69043a785ae003c30485c71c1611141b1c2db1c510b5e21b80cf8cd6033c1d34179882a531416b9354819f19ac00785c7019e18241b1817920f601c428b86a527460f3400b8e09002e0f7400b8105847a041403c4179801e033c304836302f20f366a7801706c505e600b8e09002e171c0bc80651f223e1418985950b2e0a241e6929f1172232c06e8351067e22ea0bcc179002e0f720bcc017047a05e470f43dd9a4e2e8c2204363819e0f8a140c46b1c51033e21080cf07ba033c00785c700a20a041b18d571a9a3e141108f9301fa06e46a9436380a2108406783630503005c0ae8e1c83731a3c27c81b2819f108414080511c4e382c210823f019e06e46d08cbf00ca2d9c6b140cf847e347c03280ce837310847058cd700ca06e45828e5e884301441b48123002e26846a7436980a20da47134113800a044c91c43dda0f6077a1b0c2211ed10d160f8865c8613005c70c42adaa7e3352152c4ff0de509766858275196d06e611f834480e31834028860a801f01c4028800f0daa028c01886d508d904263e2877308b501c60388e030062003c36a81090bde11b2084ce2700e3003c36a803100e206dc08485e3211d04266fe800f0daa00c40388109036f3e0c409895d1f024a12038cd6900e106ce0dc84210ffa10f2038c00f036609742f182a5055a01c49c985330a0a33fc2f181b7088501c628280310daa0c242878a0500e10c2601886d512525512152c00f04ba06cc36a952b055a344467f85e308861f147ed82a50d0e178c29d8590855b09740d9800f0daa54ac6f385e3048e291a12ec1b31bf901c64948071092d07ce00b8dea836700c400786d5125204262f2908e81bf141433283092571003e084866b055a037c084800f086a19ac19e40df801e144406f8f85044219ac83d810906c20f742c2805104ba3ba40d981f31df90976363825c87bb037c1b0800f0cd641ec1ee8ee91df629842198efc87bb0d8470181090bbe003c084851104b90d86007810901be19ac21a801706c2014414485ed118e0f3613a8e1e86c3005c288907b0bda247427c815d1e250cf600b8d4e81bf04241b080df19c2381c0288b7b1c7d037e084836100a20ebc1bb836100a20ebc007810906c2014400b8585004a00c428884350bda12dc59c80df09f234849a092a50d4a43ac68c93a3067a166c1e683dd03160fcc9cb40df9a4e037c65e44b7821212dc1b0c3610212003c216837686c304240078361085a048a1e3d40f1fed0d86084800f06c210b40ef4361801e10d44d08d5b001e04244d082410bce137c1e38415086a354c1b0946a878f105428884f9078d137e00b84351a9d0d4e0ae8cb284bb13e448e417984ea05e2084cdfd06a6137c016825d00ca014483d8e231c1608946e481091c51137e1a9907b001e10d433584df1e4636847838a6108663c9226fce271f0a08845f08e0b00ca0d165b38dc8867b1c6438e833d26660d121f1c3e31c51134691d8ec486a70d4c6fe414f87ae14440a7435399ae003c1a984df09a1053e0a781170331137e05e8e2889a310d46a843538866003e335800e821315fc1398b90801f13440208051063e010402884d106a641ec7c8800f09a6386414d8dee801f00b47c889bf0242022411080fd00ca12cc0078e0f2a7e3822007c5db0212371c26f841d001d04261f6857f021224f46e6400f8afe09cc60790b51d92390c00790f289bf128c24e8e5889a7005c78a44d19bfa19ac020805106a600b404482211f2238a423593b91d8911ae14d8dec86a7010402883af08d6077c1a944b1802e349a235c04106a612c42688e07024e11ac89e44d180a20ebc25bc05116f612ce00b8e1e89630d4c02080510962101418fc31f1bf654fc70244b1802e12c42028e1a8963005c028840509da17b422187c51032387a1a9cdfd1c4a010402883af06a5127e98282a30016434c3be43538082385c1a991510f66203c1c0446b9fe6445a222c4051c2d10e6a9d847d0aa201bc17b899e87c70f8c70b4405806210549aa93930a82008c23443e39fa235421cfd2eb0aa6469c2004393860e196a156c0171c4106b64169322817b09d42bf8227103220543a180bc82fb36240a18e4c82eb1ed43a59268808301040318e02808301040318dfd027b10c41bb4041835a0f8c03181750082352c6fe8035027a05041c9918b02be035442680c9189104f62768035087e3e4c8c587c301fa20846df404187c601042ef829880830f8c0d6806302ea2f745ec8e7d1de2) (ReplayFast.packedGroup 6 0x6e60dc842f18ad085696887c50e720ffa0fec111049201e20f2c4430f8a1f6c7ed879903ca36fa0dcc42d09f2314c61485d30372110a0fcc02b148506e602787c282db094c35385ff0db60e3a06fc0c70665013e7aa827b264e4f1a008c011009e10c406f80cf02da2f841288bc1010a03f40dc8d470b9a3fd43e18d45094629d46738007240906e66a385011aae06e46a285430946174c18c416d81be033c0b641ed9a8e14047fa87c50fb63f6c3cc8d4c837303241968d4882db00d47c2910d0442021c07e8d570b9a06e46a64159965e39da08bc0291be103963f28dd481bf045c06f815901ca353209cc0c90659037e06f8a1f050232ca06fc0df022f033c65940df8afe013c06f85d3119a46f41168d490a864a9c1d28117085a355208bc4ad0876133c273893d0a36003442288490ada4b8a06fc5d308821f0c7aa90fb1aad013e21d80df022e013c7c2822103f207b41f6804f01be07f408b404f81be013c09c843502d904e609c80de83fb2f842e68579127a10d420341f98d261f541b541ed81be013c08b8cd51f0a08842e689d70b9a15e421d87d50b15045e0f6811682db15fc1f684ad0ba607f449e8ffc8273013c66a4117809e12b421d8139019a1a4c08b413982da04e466a416d92ae335209cc95b221a04ec7658e1106c6396a027c16d0b0e005c027924f0f8a1ce43228f40809f10ec20d924f0f8a1ce4815804f027244ac0fc404f8876106c2568435024644ac02741f9802e390c2e9822d2379037e06f81f9002e353c2e68215019a053c7fa4215802e085465e813b17c235841048d8e842b005c2e68335026a08544ad8b791a31085600b92d319a904d66818f8502762f8411081351c8507e60b680de83e74e140f941ed89f207f206fc0170876106c091912b01bd04e600b8e5b0d1a486206fcd4f0fca37aa008c0110862037c2594117886a147406a90d881bf10dc008408d9ba20824709404f8296013c1e98117294a0664921951f0a3500460088139011a337c0b68cdf0076037c71d8543049e493c3e287c30f8e1ce47aa8fe120563d04048900f01fa04cc0f4912d01ea374206fc6591be901fe21d8e1500fe383a046c08d0876014400b842f1c3902360b6808d002210cc0f680df0daa17e41ef803b0bbe11043e18f5501221f143b98ad704d605a42be8cdb09ce12742ae8145065224f4973884303d20afc0ed82210599037e21d84ad0a360a942ef84410f863d540b4857d01be085450540df8cc22b5c2ef8e151c1e2cb459880df093a07e210ac03b08821f0c7aa809102660f4c08b819701824a4c1948cda83f300ec22087c31eaa02441ce82772336001c9d080cb05fd05ee125814d064a4e2a09cc01107c605b4659408d8022023409c825502f644cc0f6c43b00a2337209cc43b07ae356421d805124063312046c011011a04e46f2817ba266337a09cc011011a04e40b6c027046a156a09ccccd08e62b5c8f4826b199e2c4c3e38fe1027205ac0b6805f03d2037c67085f90fe226a206fc5df0d0e037a09ccb130f9a1d943e38fe10bbe1404256843b20e603241db805f03d20b0c15d85f90442092c29181b91f8251dc70a408d80220234659810d1a8d02366598f410e721f142ef930e802300448868f85049a02346ab803b1be609bc927408d9f2603f47c2824d044200d496e813b011a128c27c924f173a1f1422f87db0ed24a7c0f28533132e37a209acb671d7902369af8dc080230234008825510760f8a008c08d026a13e492787c50f863f6c01d8f550126004423985df094637545b580fd063215f429990a1042a162a09acd47002e040c2808b13074e1f143e387cd0fb61d447f087d30eca12d418590f1208e0324839846100be05ec0fc81ed027204d41e287a50fa20bbc23a8653093102361b4808d1ba210ec0288dce811b023412acde5087601446f1408d87c6107401d8399006a47743e187c70f9a3d547f08765012609ac71d8255011a384c07e80c920e6017c1db83bf03d20af42ff8e3e883b0e6421d80511c22043c01d91dd0f861f1c3e68f551fc21d940498f7504d637cc12680c920e6017c1db83bf03d20af42fc8e3c87c7356421d80511aad0f5e6b980511ae90e9e28085df16261f143ed8fdb0f310da61b480171b8e10bc6e843698cc20e641b4824d26be37a21b4c08501fa0e647098dd91a9a459c0c04363894615fc1a0822b0eee10743c9433580760ab2196d21923b633a216bc24517890ab61179184850300ec34a426fa3b63dd2104c23316cd07f69e291cf279906ce015950b0e7a1ddc89d4159a49e053ea5987c2820b177c0d940e582224d62067d0fb23d64862033c047135e0cb4037400f819e003c038864f001e019c202842f0c11019e0678be100ce077c0824067819e003c038864f001e019c1048609020a10141bb4067801e01c4067864f001e08243048405020a005c0078071019e2f842e380e5029e019a072c105002e003c104860900e2033c5f080e50b8e05640fe806780ce18ea0acc01702b213b431b8ec8841310bc104837702090826217810500a2005c70e82090209056600b826e820b04140678be119ad041608290351bfa041400781590c120a0488a8f0d017a3652140c00f00e2033c327800f02b2182408285c7080a3c342688d9482b317ec082c0cf17c2335c6fe81050502)) (q (ReplayFast.packedGroup 6 0xf4c9ec922705f61b247104145802e009c21a81451e3e0fbc78d4145804e005ca658e1c80ff174c03f4129802e3492067c431003902463568125099901fe97d8ce8803b007419e807f012212cc00b843b019e475470e40cf802e205c6f54091802e00ec21d8d271a4a475487d8d0310d21d1203fc07f03bd0076216801c808b143c01b824f0a86069c15090df057207ec100819902aa067200ec01d03be005c022807f143e367203fc0170d9a387a022c1df002e10ec0228d9b1b3247541f28d7c808b077c022801708763c6478d91d5102e3b22022c1df002e009c21d84ed008a3c7c8ea932d1d9901160ef8129029e110a00ec01102e600740488045143e3562022c09100fe011471b80cf26ca521c6f040cf828a383c1e985cd0b0a10ec06792f70a2e18120a2c5cd004e3022022c0450253171c013926109da19ca067c03b004e46ec971921f014b08848cf4091996602444668cde8123173466f407f8bbe011466082811a71007600e807f0122171c9e88cdd004e171c0b581970f2a088406740918b8e024405240cf825210fa052cd37004e3cd46d682cd0ce64982048c2530b8e0294048843e814b094c21d84e31ffe3c9c1e986a70e3a1c64999834a8123051405285c7025101fe00e8091019e01fc70880270bea065e2e984ed1e7505ae2e98db882531f1c7f087c31eaa009ca7a407f8b8e0a84094816b0b8e01fc77289a702db1cec7f0839a82d7174c2f48dbc8253009c0cb91b92279033e66e85c7019e1a9426d8129007605ac110816d05260ca40f242938ba6342c69e8cfb0052458a0f2c3df0a2e1c6438e910305ce18ba0b6cd01230a34720b5d13f019d04a62e98cc6819f174ca684091819e024470840cf814a05140678fff087e1f0ca438f5521f63a8a067c145014a171c21d81291e4e0f7c0b580cf203105ae01d80270b8e1cdc39d8f551fc220dc7a7826b03d20af412785d3195d05162e98dae8253009c3ca80cf844226ac0f240a58ba634e200ec01d019e029466e83a7004e54149498d56819f02940678cdd0876193c30282ff004e46ec110839d1aad033e79c80cf1b590296052843b025205ac07e873f04a605b40a2803721c105b653d83d082d71ab453d93ae82531ab412981250252132c27184430f8a1f0c39c8f5520321d6c474883704f64aa20afd39d066e119c23282eb05f24604a784129824a1ab418c84e3099502960528253087611043e287c30e723d547a080fd025214747ff82990bfe489c491815f1c5a1af42c18ea282bf3cdc75293731b6104a6129843b07a6057c0b68f270a3604a419a83a51b5e36ac9788db082bf440c91386a7071504a61e9816d06d1029666080cf1a71007600e80a51c22009c1a740a5998a350417790fa81233ce469b8dad004e49fa00ec01d014a04a40488027087605ac01393b51f76085c0678de48253009c21d816b004e4ed422180fd02510246013843b02be02440b5c16b032f17fc1ed4091804e4ed422180fd0f8a1f0c3e387391eaa3f8480c822123b244242a182170076024484b8f4f0b4604cc06081e9097a19240cb415f804e10ec08c90eb02be05ae1a78af282bf046422181298f8a1ce480c822123b200dc89585430b461e7c01081d708160a4a052c01d014a11043e287391f723d02052c43b064a3c9c2ff8027088246ec3e282210e723d0407e81e52212150c26d838d014a4ab200ec2a5003a0d1c09483d10a4a0c2a094c43b02be0ccc12791090a8604a406a86350a424d9c442891f10e2216c332816b19f90d1e18c830b087600dc1278543227e03e457983bf034e168c86f82b91f520d1a185c4ed1c1e34f466183651a0d007600e831909da500a00ec2a5023243ac0a4831909c6481c9d184650d3a1e7c23c801d00420c2c1fc8387077f2cfc2798b48870f11942338631081614c2185d18107e60e1a152c30b1eaa1f0c1528446874f13b42838ea6873b110c3e18f55004e00ec049919f25cd0bbe7aa87c305de111a1b4c43b0a360cd46c08daf1b5636c40fa86650d7a2bb44ae89dc866b00ec44c92a28667111c3e187c71eaa3f841998cc30736341a199c333196e33ac65a433388aa254a194c4ed19b50c9601393b508861e5407e87c304423d540f28d530a86009c01d92e7012207a409994dc83cb08c40f24319888e1f0c7aa8cb30076024c13d8cde8617330487d8d3885ff13b471a42ef89da34ea166c4ed1e690a962768ffc83cb364478287e51d7d051622387c71fc21b047ba8cce80230044624814500220dda0a2c43100220a946a58145059a0bbc21d805105fe177c21d805105fe3e1411081e504ae104217fce8310763942177c2cd028a2f046fc8035010e03f47c282210876014470184330d1e12b421d854d02090b360a282cd0bbe110420887c525a63f6c23d8df8859b10ec0288e0283cb12b421d8df9178a27440f242a58022352c00881db819e38120a2c14519a2480c6eb414588760a94028814519a210cc1ea8efe828b10ec0288145099e380c1668214828b127427384cf087601440b48cb91a2a00ec16692d10f8a1f0c7aa809312a605142be9195065220fc4208b2b164e10ec03894d70daa20f40ed92e6859b10ec2e385e300810a9670285d3119a352a0dcc8171bcd004600881b904ef005c626426f84f6421a0dcc011086206e212ac23526fd) (q (ReplayFast.packedGroup 6 0x4e24056825d195102b61408011015a30fc640809d044609c4a0e40ad802202b4131821d249d02b60088c2f015a09cc065426384462ebc94741d988620094131843b00a20044140828503b22dec60f41d988760144140801105220a141448543251e09bc3e58c1109f2203c13a93ed118e23042a4860b0e160762142c011187e0db4612426f96f60042131c025086210ec028801105220a04137843b00a20a04131426f9872307c63d8fa1270632a2131c01109f2110c3e287390ee603e41318389175e3042131cc3f184a320404e88d484bb0a4463d8fa103b70684111837c838b22242b088b281f3089c60940cb83e25072012c025086200446ab85ed104d00962188011052210ec0288289004a3e440fb820d1ea20044218843b00a2009406582910bda07dc144929700b23e54131405980220a447c8820d111500960088291086210ec028828900b200940fb827103b5009602c80cb08760044148843100a20a2401281f703b64df413180f9038a049435684ca838b10ec0088291004a10c4065805900a20a2489581f703b64df413180f90bda11c4884854304ba2aa47cd81c50509097600881f704ba19244448295112103e6028850f0a2e182c07c426384e60f5a0e2c2630b2e4e8c053840d0389098e205826284bb0884008843b00a207dc2f68291113a0b343058517112e13b421691bd1985076e89591090a86222c7cd840b03b1016621d8011052210c40658051051207dc10685ed113a222c138805900220a4421d860b0c9e0b3202cc25f111223a402c40cb81963e440658011052208340fb84310876014414485ed0b4e227444588930c1609c413781db1b5d032e0658011086217b40fb825d051e09c422087c50e7244d4659428fa2123e6c2a1803700220a44218843b00a20a248d3829303b1097621d8051225617b42a1829105122274445860b04e20974137c4f9112e1c2c205889a819710c421d8051085a004414881f7041a17b444e828f0c1605a4065822704dd0b361488289111603544278273054909766608b7b1b5d076646188c90abe2312065c1f70bda0a44144888b03b2330412e80cb198d0af62ed901526450a960648de48527270479f855503aa074c17a865104b20ba2147c43b0a3a3ffc44b42818bda004205cd311017109de14881f7041a22720ecc03b0f22342c1888d38819732d444e930f09f20cb43e2889701961f6c28887110e0e1c2c37f8cc31122228444f88a30cc612440ec87a684df17b48de421d98ea2e8c61741f38bb6005c18d8dea83cb005c21d80511c3d076e18d8d80834f1d0483841a3824a094c35693d90eaa22dc26440e980a2094c4184009866204dc074874323ce002c00495370439065e147830301b22bfa0b5c11d231612ac26541179d7a045c7214155a9ca42ba09ec1fb1579005657f828e802300446248015002204f200ac011002a005c6fd842f1a96055416c803502d64e246fc8e0500762cbc6f3416b80763c0475c8f7529661caa0aac58514be11043e18f5521f6381200ac011002a10ec0288e0307aa334200ac0111a96076c008c015002209da067c017192d00760678314802310bc00e8011002a31444ad880b02aa00d45918c57188e312c283853b032d05567ca8c44803b10bc00a801d086230a200ec0150022314400e81551826315462b8c4504f6141c945932f0cfa311c118854312f2312a0aacc5702aa304a0acc57f04dd055662a857f04f6174c22087cb0cfa203c11082310b7244fc6258c5926821af4629401d802a0d5c6094015803a00540aa843b00a2048c4ad801726be37aa0aac42f002901fe064807e822f040409b91e701cb28fc3a14015803a004400a910d02463e14128895b0612005c6f580352316005c70f8e091b8e2d541a040158862005203fd35f1ba9005600e8011002a0c2400b8d4f1f2a033401a8b2300fe04745b581f280ff005c6e38e090202005c6e3850700fd005600e8011002901fe064813722ca45ea00ac01501ca045c4ad80352036351c0648d590a0e01fc6a4411782b2256c01a816b223e032408b815517ce47e208bd11f0192141c9678029022e37020b5ce3b2036541496780291be5056601d80351646406c0ac8035203604744ad842d1baa00a46f081f508aa49d20acc75f16d63ab40ac8e10829f00a46f741178ba62eac8bd40e5822e03948868dac822f443479c40e592b600ec7c2910d0442461476e4015806a10b400a80e5022e053c126931102d5053e0d18d58822f00d408b824d16d64c4407e814f26ca1f343b28d55208e35120a7c5cd007651649b287c31eaa45ec6e64117822e053a0d1c03b258e4a1c0148ee081cb00d480d8de5006a406c072824d262236fc9b287c31eaa351c9408de0822f173401d9459022e4b1a0cbc24506d505ae6ac928b0f86068c6e84155805237d20a7d3650f8e3f84064805f03ea3522072cd4701ca11cc73c40158bbe3e14110824d029e2e5c6d78c03002a3b7a0a7d3650f8a1f0c7ed8f55293243ec178401d803a053c217843b002e01441ea8e1c829f007421781de828b0f7c4ca4139aa0619b2067cf5906810076008801d019e0c240ef8145019a053c21d91d5002e387c00b81391bd5053e06680171c3e10ec5268e1c828b10ec0a291d5086a005c1b392610f8a1ce480c8f410442041c07e913f0d5a) (ReplayFast.packedGroup 6 0x4c8a000c1d900020c2201fc1d91c3d00060c681d9010a03e421d8011001e000401f8017002244e48868d8f197a35f40889357016100fe07c8085000207649278017002210ec0079139221a00fa027ce09134e37aa01fc7c50ee6041c006827b0cf9003609f8d188003493c0ec808501f200046a7843b0022003c12985d30a9e1f2c40787c30f8a0fb41e98b4d0afe4f1c8db85b71aaa3514135814d27160aec050835a8003005c2e980f9010a051c220834302d21f0c7aa87c50ee61ce42bf827b009e206c049800b0002003401f821f16e6037a0a3c43b0022003c88681d919a903e604281d901f2051c0e280170d2603346c38d8f0ba60796524932283b71bd49bf41c5819a005c2e98ff5028e38245d18dfa838706ac2b890b0828f0cf406680170ba63fd43e18f55028e077c17080011ee237ea0a3c0cd002e174c40f80110b3e371a09fc5371a0503e60ec80cd010a0cf400892490386077a04ac0951cb502160ec84b303b20214091409586c63b2a042c01703b2021406680110876003c04a807b00ca3e145f0895b026a08845aa90b12a1a35841988d8e812b076419e84f903b2021406680110876003c01892cb0f8a1f2c3e1880f01f208840e280c7012a005c119813e812b00441018f550b9a15e421d8317274a09ac302907f0126025436a800d007e339c1d0893d028e128441a41c5a5961f0c7aa87c50e72173400b843b09462b6c6738007108220fc8928b730c0a144469140f9a5961f147ed801700220daca4d868f018e03e409fc6cd1a3103e6101824b12da0712063c773002e076c3668d02810b04fc28081d9002e02147778d9d239a3c7a042c01703b2387400b813f0a02076496585790b9a1f143ed8fdb018e1e640428d871b1e03e46be852f1ac2128c8c940858b9a140496587c51fb61f6c3cc8017010a07b429781e483db47346fc40858a024b2c3e28773002e17340f990b1044207b404241f385aa3ac20f6c571023607968e683aa818f173400b813f03b2031c6c393811979031e0ec86cd0b9a031a09fc13f031b0764259413f83b204fc2e6812282ef4c5c0c68814827f076409f8f8504a2140400b84430f8a1f6c7ed81771b361e646c741778a02110c3e28773002e3e14128822112b605dc76585371c2105de28084430f8a3f6c3ed80170f320dac29d8ebc827f076400b81ed0a02110c3e18f5503ca031e40f850108861f0c7aa87cb101e1f143b98fdb002e2cdc5998d250af205dc13d881b0aee35ec049813f0a96002c0068ce7043e031c30841ed9b36095465e41e585c2000490441db84f606cca068d2483b30ebc00841c38ba63fd417087c3000206be7aa9208831b001487c412185ea126a062c4151f12436c9d5407f8c120102008c011002e01fc626402584e20d247af4011886201fc012801102ba30a203fc011004a179c09080c500fe077a062c011004a179c0628121848246f2062c011004a10c403f8352813b108c020407f80fe00440ae802480ff01fc7ca809d00224df46a3407f802200940ae809d1aa603140b4809d00fe00d400880250bce4c3c27c87c50fb63f6c0e18b5b16be08a40c640c5813a01fc00880c526fa35ba062c01126fa031203fc011006a0274012834325fe01fc0908085044205740b4802526be2d5c6c08b53031b00440fb80250bce13e498790170f8a1f2c3e389f10f063f84136407f80220a4497f820d03ee009406a807f109d03160128011045200d40fb85e709f24c3c80b87c50f961f1c3ed8fdb13e21e0c7f081c30546017c5d88bb30189027621b80250022179c04e8f85044207dc0c640f98476136204ec4b3013a004401285e71f2a03e40fb8229031b09cca0e40f981aa10ec012858500220a4430485e7054a217204ec431002200942f380f9013a11043e587c30f063d540c690b303ee4df46b792d31b2208fc358418d80222d1c012409d886203e40d781d925a6004427c818d013a35320ecc1af086203e421d80250b0a004414886090bce4bfc14488c704ea07b20d7c43101f206bc00892d3004a179c27c930f0f8a1f6c7ed81c302ba364a0d7c43b004a161400882910c12179c216829881f300942c2801108760a4430485e704ed033e8c987c4815b0cc43ab409d804a00442f3925b0f8a1f6c7ed81c280b3088414f808501fa41ca012c02500b2033c00b80ad1f220272056c059004a31dc008802500b207c421d805103b6326204ec43b00a201640128c9900222dec60d4059802e009470e802503ca02747c88058813b004401281f280b300940f28011004a005c5bd8cd4804b009462a8431004a02b421d805100220a447c8828901f230fc04e827100b103e67c8842d050200d4008938901f231f410e926681f300440d78275087601440088291051203e20d7c43b00a200441488f91051230bc13980f983e20162065c1f103b502b6056843b00a210c40128011085a03e42a18281050a032c1378c2112f213b460c8ba3259103e6012842d002210ec02880f9184a320465591530e721f14140926681f3009421880ad0876004414884ad00a2176c0ec8275051203e446388a50b2a097c2cb88c30686232c106860b11161b5430788290f1615b446493330e1a22e40d788bc83b310b40088c2f1876099460840cb80222dec60840ad83b23e44218802503b210ec0288011006a))))) (q (q (q (ReplayFast.packedGroup 6 0x1340169393082a024429f81c703963cfc05c94c4827f3e5407141298002313a091c5d1212104864df8883083212fc5324113884e03a42378cc2822309d48e98cdc821300047114107800237f2082c0011bb903e697c9151198503a6441841927224d34472407d8c020a8420c860127a232cc6678cd300fa114a071c00119ad034ea2a8ef9110610641cf934e80eb106403a40c38af2172406140cf9f2e533a066c51519ba03345308c11198606c466440cd8b9215e42a78a6118221f3c84d86bb04d6180c0a240c794c230e40a88d80818716942a780c302a253e484d40c398ca1fcc61640b5a86e363a058c5ff23dd01f6a87853680f3415c8d6877a80c3092c101806b05ea0bcc1e78830809f143c8fa4017848a3b02008c00f1bad00060588011086e0002008c0171a9e02c421d804f0162057400b80111bf5013e000805102450046000842f000210ec0288123000210bc030804f0496004410180b500fa005c2ef93470f8a3f6c2be82350b1601e4299912d16a2261205ac01700c200440698001009e00c41018317018e0a0c13f81b7040a2e1485c404f80fa10ec0008051002e4ef42ef804f237502c6217800080c3000421785df00c201f400080b1042a0602058c1fd00f9018603e8061019a4e7c00b8b0d1c110186008806b0162353c00880610406177c058807d01a601ac0008031016a36445b48b411b6217e421990af210636ac13f846f0ace42e433b89d8816b0044030806b00fa02c42ef80cf0022080c069806b000200c42fc83df0a2e42bca53908304fe030c85c8f53033610cc7f240618162004403e807b00d610ec000805104ce52ec0718d8100c200ac8f28db103d202d2071c07d00f610ec000805104ce038c2fc83df0a2e02d416085c32455038e2ef807d002201ac067cd5b1682353205ac5f923dd02c62ef807d02d211043e287391fb61dcc11a946f1f5a078c13c80e3022601e203ec001085e01f44ab81de80fb01f44ad80010876014466e807d12b6334c058807d12b61984000842f079901f606780b100fa00447c2843b00020144537812300223e14537843b00020144074869301f202d46f440f98d1e00447c28221137e03f408240e9819a005c6788ec680fb10ec000805104ce033c058801100fa34dc7088cf91a12043c094822b082a04c44b8407d8162033c000842f019a0f3403e80171a06177c16b407d9a0201f468c40cf800210bc00b843b0002014470e8017019e02c44ad8e19094a04d206fc76f0f81033e058843b0002014400b8d211a4a198468c40618a0a52bc03085e31f561a243ff8ebe816300440588b3d002e02c44ad8cd4818f17e43f840b188760004028801122d210ec00080510162033400b8deb19e2387205ac7ff1c2102c600b80ce80030764000409f8d4a145c2624091a6aa4e4ca28853f007d000625980170001021612986ad07a62804092838f02be01ac0488467018d00368a082ed08ce4a0a000c08503b200340008f9101623352000c011000202140ec800d013e02d4189843b001e03342e980310a0e037c4df92df00ce03a42ca8599072a37e40658ebc81d3003404280110b0a0004256843b2506130c25f859b11a62484477860b061e0d7436a82cf019637e206fc43b0022003c06685070ba615c422387c50ee6353c0e18baf1d6102d63168011006242ac04fc09f01632dec6fd409f9a06032c686400d802202140ec8001001a2e141bc400d810a00040ec800c809f00ac6f5400d809e174c006404f809e0044035843b0d5a094c05880cd024a0f4c9ec809f1f66072417a80e88163174c2838011249233540fc8dea809f174c058800d8022492403592570e721dcc027800d197902c635682530b450276216803f28a24e54a62839302f100fe20a8031007e02749a280b505ea15540bc409da98a048487f408583b2048c04e81d90876004400780cd010a37ea04ec1d91c3a076405881d9013a033400080cf802241ec66a40c382324e8c90395290f3e1a6c2328fed2152030a063c3d3024a4f647f188b72a2e0baa04ec1d91c3a076404e895b19aa02c6008806b0d9a353a04ec01100d602c404e8f8504421fa429d8dea816325846f5409d997a4a2c06387c4807f46a44b1400183b200fc26981d9007e000404e8017002201ac77480cf016234847c880cb1d8d033e21d801100d6003c80640b1802201ac0d68ee8813b005c01f81d908760044000806b001e03347748f13010b141c058403f802e00fc00b808503b210ec008800100d6003c06685d3013a076c067409d802202740ec800100d6174c042843b001e00c421a8f851f26019c7c980fd08760044007851d1f0a1a4c066829911de16541ee8e0f07763baa067c0110ba610ec0078693019a34340f28d18813b0764008800100d6174c21d800f0d2610ec008806b0c1210d404e4085802e07640008011010a01ac2e9843b001e1a4c06684430f8a1ce43bc8376810b00040ec801100620214067938919a9033e21d801100d6003c34980df1f264bfc08d8eb11d96390c99184a3019d037e21d801100d6003c3498d0d1a4a02c699187cb101e176c13993ed04524af42b082bc810b004401880b1271200440d581d9000201ac04240b183b200042e9843b002201ac0078693087a1f143b9930d0ffe3bb2042c43b0022003c3498d0d0212) (ReplayFast.packedGroup 6 0x4f1405a4073986a079c61e404992b6008c6a5403392b6008c0488425262600cc4df92df084e1064441939117920d9c9a681c700e601dc024931f1e8629dc09083bb1b1e079c70840918b4a031c2ea8347013901e67e882628047008c2d28091052209d42ea809d084a175413a93131fa20db464582d100f2325a04ecf91051218244634091812210944ad80f88123008c0b485a5012208140648289068e03544284091804602445b580fd085a04a48b382d4812305a45b580d5049a00cc2d291d5083646944b682f5275614cc2e484bf04c6153c1b58ab109262532011c5a502d2024401185d502263f4404e41138122044a04ec27526260ca416880790611008e989895b1bf216940b480910066008c4df92df25b210644419391039a130c0e381c100e601dc024849b1e860bcc1d14023843e0b4453082f0801300240118117013a109409b80cb1862140c6c34137822e070c6178d79084a03240fb8d7d00be438c9e24117822e04842ea81f10392109421393910a66353c32e8d548243031c4df92d9084a109c07e8d5f1b0e1f9c6c64117838626fc96c8425084e03f46ae8d7d0fce360a011c00900460274212804d019603e60a28dfa813b08342d282cb05120d1c445404d9bce3f446f54023858e048416380f9006a05a42d28023023a435c2328117009a105404e9392822f032c0a2821e804700d40b485a5022e013420a939326aa008c04ed1b10139045e01a90ab0652045c13a85d503e208dc7e891b5026e09da08bc21f0d3209ba07cc0f90242077a07cd16901f2044e09f89be81f307e47e8825c801344340048d4901f2044c2128c29019201746a741139a9203e40d780c9031a00d45918329048a07d429d805f162a1cb207cc1c90b4a044a004c0f902ba491c0b480d5006a10947c2918b0442045c15f8e110012032402e8e1c8013002463142bf8b9205e406481f510ba0ad442741798da6313208bcdf302ea00ec530811682eb298463b415d806a2c8c19481df05ea091485887750ed614ec4cb8128801315fc00440f9805a0224110918b1646169407c8113805a02248c58b23137e109c20c8883272200341b384c30c2a114419f8603056e3e040bc40f98b4a0ca4062857f01f2002413b40f984f6474c04981370509024e0ba92f8802f336403e80e30126005a04bc6010541024e6598425012e109c13d922901261d143d780f919a9025e659842502ba00bc2d28203082e044c300824f084e0b1415f896d227e3e2c1d4826b012e32f46618af91991025e4c980971a46048c694409780864be43da874b012e050469f85d10cca0b7a089c5a5082e0df465e854f02250df620b837999aa0ec42e48cdc802f038c03e80171966304c2138ccf0052032498e8cda820300a4066c0cd22b90026080800886ef051460d4017802e33440658cce802f005c6594267a5f209ec0a08174802f0ddc0718267002d0dde2d283af19a9099e133860127a1099e2a784030b4a109c074846f14c234ea00bc0e306ee0de400b8601083211442898ce1080616942a785d1078d005e1338403083200c49c883f119ba005c50843798806106401888832722109c1f8934d2a5d0dde2128cd486db42cc064906c86d741f490792f886d3010c0974367a75612fc7c9436582fa041a1aeca81051d05f63ae81de800300040be435b800212ba165c00105950d5e000839086a700049e1434f800214221a5c0010b250d2600089bc868f000456043418002287219ec00115e90cde00094f6866b0004a83433380024f82196c0011e5d0ca60008e0a864b00046984319800234ba18ac0011d350c4e0008cf486230004699430f80023282185c0011da90c260008f0a85ff000479442fb80023cc217cc0011d310bd60008e2685e3000477a42ef80023bc2175c0011e410b9e0008d2c85c3000479642d980023a5a16bc001193d0b560008e24859f000471442cd800238aa15ec00117110aee0008f2a854b0004651429f80023cca14cc0011de50a560008e7c8527000474e428f80023722142c0011cc50a0e0008e6485030004722427f8002397a13cc00118bd09de0008e5684df0004726426d80023c32132c0011e11098e0008e1684bb000476242558002347a111c0011e0d087e0008ee6843b0004787421580023272102c001190907f60008ed283f3000475941f380023b620f6c00118f107960008e7083c7000476841df800237b20edc0011a0907660008ed68397000468741c9800235420e2c0011b4d070e0008d7e835f000461b418d80023692063c0011b1102e62bc827b04660cc4a76809280fb01f405c818d19b210940638e19035b37fc7e88d52818f256c8868e19018e38ba0c6c0b900fa169421280c30a9e3862061d39108324bac480407d817201f406141798d961a02061c42502f233346a380c30303376c7e88dd6818700d44ad91831f0a08846ed80c31bc505e666689bf084a04fe44184bf027d01f67ca80b900fa057e659842502bb19d466a413f9106109c20c934d11fa23ec244848710aa4c7c482407d817204fc212807c828f4bac1098bef0d7d01f603e8cd4819b06bc395407d8a2a0334300842700fa1142066c427019904fe09f80b8828b010c84f87b50e96462209fc4250b4a4e44018841925d6527c48089290a9e24143328d288173042409f81048123)) (q (ReplayFast.packedGroup 6 0x9d40f885d5000e308c0ae8519184e1af40b184251835057661085a513b626b42fe8789184e1af44ee40078baa07c411d853b233a001c20f41598b4a109420c939111064bac9a6815104ea1694212841927224bac441934d002e26d40ae851926ce11340ac415d88a217f44b38289118105466868a052299051e67f8d07028e305485987450f5e4d6c6818413041a40020a3c42508324e44441934d1a061694975952e8273109c0274137804e0e5a042c137009e007404240c7992e326c0638c9482670b0c058c139013f1c6c527871c8127057478e4085852205cc0428151013e18042128133102e18042138425012631340538c5918a6138c35e849d02c5024e3008427026600ac2d2851907be033c16180b104d608840498c4c826737ac97c87ad0f6a1ce43a594b50442311c01394f31ed5027e2128147084e04cc04f8df71be6172c332868712624cf449941338b4a14641ef80cf05860b141358221031a00ac0498e1d0af214ec2e491c11899024e97c80930f5a04cc39c9488831b37cc8e98dea828f180c04f818d1bd616942a7814712010636227818c813f027c1dc8e1c813f4be42a787ad0f661ed47ed87250e6a0e6c62c809f286231520c6c5a529f637dc33284fb031a2fbc48d418d95c6154c2ac862b234e0c1c5db840f091d05461488173010a26d421284270832220c0188601293e4c6c1b780dd269a429c1e585a50d9605440c681af1c410636021846f16362aac2d48aae82a3169436581511c7102166f78817031a10946f78085192506362d289b5084a109c20c888300621804a4f931b073e0dbc06e934d214e1b2c1e5818d034606be14391c28347453c78b418d82a23cda0b1d2f908de118a0acc15902bb174490541538b9219940ae40c7818e054a0aec7f502a504de0278017026e333c212842719b612740ae8cd519c20984609415d89ca127428c83df19aa304c605866f00b904de0278137003a0a440b98601084a109c2d284192722220c018949f073e14cc7c0836f01ba4d3485386cb079605642e8866523860dac1438d2282b334a48a78d3e82a3174423f4137803a04dc027414d893a098209bc017199e26d42128cd5245204dc61185791636109c610413782a23372063c7e10f2d013e082804f001e0d94094404f81c6077c0278817057a04a4406808504c5027e2e886650ae9013e02781de813b31cc048cfd118ed013628a8450803b013400e84ad00fa0244013839703710246623929d189101a61a38a34809b00740268069095a01f404e8091102e3112048c6010b4a14542138425013e029c1548e1b01223882053c5a518a6024462c409d902e04a2048c6bd09de17441b94069803a0134256807d009e01a415483b9084a3872034c04f18aa1094123853b06d23132027c3b905e90136026842503bd01360a28dea803b12b403e801d009a013c256807d005601a49c884250a66024413a85d503e2089c24f40919cf6021697c87ad0ee644ea034c5a5052a3f441d78494809f1694007851508321144027812500d1013e116800f1106013c213934d2722106428a8451006202142ca85fd125222b2042c22d001e106402785a527224bac1348a11045a169481c8dfa80d322fca60404d809a3754027c425001d0076048801d00d20a440b984ad00fa169402786ad273a094c04281370b460ebc11692eb07e6284424a404f895a01f41488173009e45a42d2809d08324e4444184270a664bac9a68159048e23649a4409d85f2029c24a404fa2d200c42d2814d0c9e02cc494860507a6013c2d2814d0da2027412380c6813b188417d4069803a0244256807d00d212b403e809d0b4a041405ac03108324e444418425084e180497584510a264d9c25f9515040e07fc4f289b709362beca75409d8b4a04641d7809d0652090c08c90eb04c60b342e887f280d301a48b48dd91bc6376c12180b482b33a448a78ea680d345a408c809d0225007604884ad00fa0074148817300d21ab41298085020a04de30085a080d30a440b9916900d2376c6f180a78086091c0f54069824a0f4c8b480310226145420c93911106109c059875503325284a4f8b1f08a214cc0348301075a22dc05385c7070a43a41108039024204be70e82fd1c6904869a4812f0ff6386c71087bf02b1044e089824705e90076048829102e612b403e801d020a169420c93911106109421392eb269a045e6ed914f1bc1007608b801c813f1a941ef809f1f3a445c38e82c30c9a04e208bc4250a2a169420c93911106109c04e949f263611449a684c3079218040c580b30c2a0c04365850b1c720bf4710401d865216941d7835b022e007413b4117848600ac89092f882270bd4063c263016b14ec1b44091852205cc6ea8091016a05340ef8515034602ce0188419163e187c853409181220f4c09281df0a2a1d540cc84250832109c05983011bd60bf46f840b5823202d2048c091016b077c04ec51508324e44228949f2982058c31286468123077c21285150b4a00c420c93911106109c228949f2636119426184770c020f2458f86150316187c36590a70a160c0477182fd1d9d020e124808280e710a4028405780fa002400b4049805200ec0f780568067032409440258b9e0092004c0091f2200cc024895b0046024421293130baa01cc0fb80c900be1ccc39587830f56) (q (ReplayFast.packedGroup 6 0xb2c04780870c5204540c18001131d02c60ac809582d2023c04a40159f22005204ac09512b6005204ac01d02d2023c88680068117023c0b4807d00a701ec00a401d8116044400e80531f0a088462a86231c05014e088813512b6022c5f08e11006a404c047816900f601f400e809f0b4a10940298c55012a38f40a68e34811704d40888f85044200d48098be1011e05a403d807d003a027c212808b0162188c6fc85c9026502c6630813923c2320a045c5a5026a0444047816900f601f421280352026007404f895b02a6014c2e480b080a714641ef8603019e0b0c029830103c22edc045415398c24784626413d8b4a05fa00ec01d022204d4212802d12de3844032808f02d201ec03e92df137e41ec04f9391110610644da8545038e073406e86b700ee059c19f818b08a218bc2e384e507623c6200ec08f02d2044403d807d026a4b7c4df802d12de41ec212813d0af2088407e8135013e16949c88883083226d42998545038e117c06e903b02ce19b435b807708a2062c2e386070b161c5c3fd88010d761eac3df87df103a432c00e413d92b601d2031c5c70bb2018a04fc427027a044443f8153013e04f4088815d051e04548ab817c82bb42cc3a1877315020ca20a9c111027a4434083413d884e04d209cc2750272474c6454139a0be1fec3d5813909464be462e413996c2313209bd05f05e9027e04f8128826b04d45f08110826b0444194808f02d201ec03e813b05ea082414741338af21a3c2c687fb0f564be46fd40b1811e05a403d807d026614ec0fa8153016104ce047816900f601f41d88134825f14ec01481f510c904460b4808f0029027e04f8291084e003a04fc08f02d200540888f91025e10944ad809e825f256c0074111884e05a40478015011e05a403d807d001e492401692dd065216941d780651f0a0884088830b06c60a12088c5790b921a3c2c687fb0f564be409a836304ed019e1bd806681e70fb40c240edaa0a3152031c29100c5039e26780e6816f17cc02840a788b206d2022c1111a4900560038139008a005421280b71792029c07c40b78b4a109414480b7015e03e205bc4250832223c04f40af884a029e7e881371899027e7018a611bf5012e0d68ee8802b011409c8007052205cc04b85a5002a109c04f80bf016e00dc2568425073e029c73383fb0a66117c06e934d0d96012c05740bfa6ce3e0493240a7802a109c2d28425013e02c405383f3089213ec486891f09061244489953b10b5029e00a84270b4a109405b809f016200dc256839f24ca03741b7934d0d96029c09e80ed24fa113c8e183d307960f640c481911f7e05ec1869231004202fa076c4fb0b4a014c48d89230b662092053c5a5095a037436580b10496029c35a844f238606240c78fbf056609f407986e4814f12b412586b5016213eca91409f884a14641ef8603014e499404f8f9b0c8604ca053c545014d02de01b84ad0b4a10941cf84192722220c5e48f5b293e15147c080dd06de3f9c36586af016d031e0a18dd2816f080c05b844d2a2902dea4f850b016338f45308e20815f4d8c06340a78a32029a025c901120a23ec484848b0b6628d200ac04b084e109400a854302be150c2a285a5084a00dc28a80a7125202bc05880b707a603b4247818b098d03b623b8627098902de05b823501d902de13d867b016d03b63a78e3c815f00dc2d285450a2a029c494842501da150c1f9934d07922edc029812f015e22b4803823124e502be10081bf015d04be2d292eb0a66071c0ae40ed808600ec62640b19f8e1312053c3df0c0602c4a6681c70585014ea818196802b1694212804b014e005402940a7828a386200ac1a50b4a10949328e670a2a425423281a3089600549b380ed035e07a4100819705820ea4053802706be3dac71040ed8b4a27040de8992816f31545308c4c80a7499421280370a2a425423281a302f603b4097820103f60acc057819b033a02ec05b8052825f07541748fbf053903b615a82b703aa3fb4a48818c813f00dc28c83df0c0604bc38d871d013e093c12580ec813f529c04f871b0e3a0b0c33f82130a6906be0e88fbf0589068e1e993b31fd6544c3aa418d9fda0ba47df84f6802b0f7ca5389c1034a425429a869b0e3a3e6c4ac8015058505ee0e9910f03ad057e7178a611c3102be05780d8825f14641ef8603013e5332025c037084a109c20c93911792527c0db8f5b009600e42d292eb0a66080c03b812f046a04820aed49f044204bc090c9d50241011609c8045001e05741a383410cf5057605e820482b3003c0944045828a0a440b98139000e05740ac815f0089058e13d8a3482bf12b4884854306de04a4013827b0afe43ec33d87430e9208c439c880f06522dcc953828f059a05ec2e8908705a90116094803b008a093c2a182d502120a8431a827b0afe171c97982cc808b042415e804482bb051409c800705ea05642bc81290692009ca4b4159967a098a09cc00701c6057c04b842506f1021620c860108a229ec28f4007800e02140d98dd4810b001c666401da5f23baa003c01d009e021409c8007017a056204ec1370139056600e804f010a04e400381b31bcd051e2fe9494800f051c00b8159041a001c3ae820d000e2624689849d09ca057428c8e0704c21094686415d939a104c1548d0c800f308460b849d09ca) (ReplayFast.packedGroup 6 0x1c5e4842500463f4413a8deb1c3608e42ea8580804700bc2128015007d001e00a802f002e1094012802309e2050488280070e861d1c0148739205e10248a9809d0a8625e48cb8e08804b001400a8c89232e320a00bc02f0072005c9c88533009210940128044809302f401c4017802e109c0174017811e00e40178049015e005a024c005182600140038c52807300540478039002e1b34701403f9c02465c6fd4039805e109c0178005002a169462493911106106421292eb08be4d340a8916d1c0100de0028015189100be00a80010b4a00dc13a802f075e01e2017c08f0b4a0354019802e805300147e88c92804700147e88c94800f043427e8141220a45b40038747205e1202003c14107fa4412002c005007200540008425030100161b68005000e3e4402a8015041a032400080d5216e379a003c36d000a00e40038015012a00a467f912b0826051468640058072014c002836d011e008c00a803f084a012a01fc0c900aa00540008056800b014c0648039000e013c01f90b300921d0c3a287470ee63f84817915d00be001402c8b931db9016602c8f68807f032402a8015000200fc02bc4fd01aa01842e48e02807f00ec01f405386da00e40648007011e005c27e8055002a00042d28d150b92018494a80db051a404420983b11a19013e04784ad00ad00fe77d82ad1d6900e60008105000e00e40278052807300dc85987430e8a1dcc7f0915d000a00e41b08f84807342cc3a1877304ea464418c4037802a041a003c037007e001a01bc001020a005404780c900d100be1448850800f01ec0478007004e0054017912b08260e5c07c402f804e005400083970d9a3a0a00dc6010765005601c8015012e00040178087002a021406a80ed028a325c2098854802b00e40488037010e00bc00a801b0002022c127854312f2035401990df29c6212a048c091010e00bc21280b0812300e4043802f002a006c0008215011613f42a1857f04f605dc1188329254e03540198b5c8117021c0178085061d021e00a803f003500e600a801b007200fe0648162805f015401c802f082e080c2d293910832151403b8959012500be0008087040600bc2d2841528a24e4c29f803f07f5021636680148073022c212808b007200540008091010a06cc04f408580f61064213808527ba4e1a048c08b00720244058c1451899027e0a28c7681230054000808f0b4a02d4048408b810e16941d78128810f051413140398072109401c80150002169404381450115021e01893911106106421383f1218a4d342968087263e024c103849a81271064449894b0185021e20c803100ee48b41e4844d0ac500e600a803922d2021c00a409188321694061813f0a9e2614437408b992e0ee463b40878226077a01cc30f077207b200dc01500f6023c003801d0002006c8958413028a376a00dc01500360004013827b1302541451a401b803a005403d808f000e025c00e8001188a005403d808f000e00dc00085a50406105c9c88883083201dc00d8f5b07e214cc98f803909360c8c4dd82212a060b0c30184270242378a00ac015221a021a029c03b0202077a00ac087002a022c0648001011e005c27e80e30c02024426d808f002e12b402a80d500a60184353953281230054045803b0202333a045c087221a021c04780010626001c8958413028a33ca043c087002a022c048895b084a37cc1548e1c81230054049809f1f0a09444ad803b084a02441568de8812302445308dea813f0054049895b011e015c0a7809580760332049cf8504a20054000808f00fa37644ad868f084a04bc0008a611cdd022e04582f481231a3c08784fd0052457439687db17a6421425d408b802a0074064808700aa000406a808b095a13f4048824d012a2f04194868f0b9208cc0494095819213f4398828e812725044a285230e0e250a048c03b055a077a045c01501162dac048811d0211024604893130211024601d832901720a3a045c0150076023c02b82ad03c5021e66e8015010e038c047801709fa032402a800101aa1724030408780023332030c85d10aa113c42d4053826226e4425401d8002041200ac015003a014c4ad8061084a0dda030c0010b4a12b420b8203005e256c9c884190a8a0fc403b801b12b2126c030813113721ea2029c01512b6038a00ec08f12b6005a00ac01d00a60054609910d084a021c0bc8c54810f05d463f4015895a023c2d28015075e001c2138cd504ce336a029c12900a6492407140538b4a038c062805305ea1b4c131405384ba2984185401d811e005c02b810918a200569248074800305a4047805302d2023c00e80150b4a0254047800102d2001c144808700aa022c04f8035084a083480980911c0212742728dc31bf6050c961409184ea18a2043c01d010e3e440884087810e024c04a8001084a3124048829b1899024e2d28095011e00040b480070512007403285a5084a4b7c4df802d011612b404f9391110610641cf85950b320374532814723fa1b2c0c781832386031c2d54087813e314c04a808f003a05a40038001013e022c25685a5084a4b7c4df9391110610642ca859901ba29940a391fd031e1b2c8e180931dc60a6c7034001803a0004027cf9101c50006058809502d2013c045809f006a0b54272808f068e1694144800f059608344d6800f041a)))) (q (q (ReplayFast.packedGroup 6 0x1e617a807584c60144034c157059d0196526826c80c700046a5405b8002354a02cc19d0ae6066a004c00900f9014e2bc805280af08d417840538b96421a027c00f054900fe0e480038006042201dc4a901e500ce19681570611002e1898319149a0c92001c00b000500be17a8a4d059d00a6192815704a9007e38f831480270b6415d940704c9002e21a806b086204a416782d50afe061c1314005846208ac0ed40038212041c005803b005e000c00282cf001600cc01d802f020a000c17a80310452173c2bc80e3021a020413991130e7a1cdc7bd81df10061ddc0f4858b1ed248bc2998013033e0cbc9a5801f02b60b52001c03b006600bc08284fd000626fc7c2843507061824031851d060a0102001c2cf006600ec017810505ea04ac11485cf0062000c071828f249a0ee4139802909461cf481881df1ef60b8c107877703d2098c7b49451033e126a019c107007600cc0178f6301c500ce167802f080a041421a810d0086442422f8033007e0992019c7dd04c500be08280d5006610d4017403f844e45cc3bc403b820e013c01d8329020a13f41dd80e3007e00b44df8f850c12019c21a80630a3a2a4201fc32900660bd41dd810f09fa08fc01f8760809f041c01d80e31f2201162188043859e077c14d826280770ca403d8131066610c401d82cf04c600c41cf854f10e500ee06a884b002b00cc082400b802a002c5f080e28017002c0078129020e0b3c17a85cf048209cc7be40298b9e09cc11a85f101020edc39e8737100603aca33925880170054005887f01c5002e16780150052041c007812904b2009c2bf8273044e4abc40c873d0e5a1ddc10c800b033e403c0f48b948053041c0078129044e406439e8777261a077a00ac01502120ca4014803b064a0cb4a2f8209050500ee014810705ea0ca482f87fb1eee0d74a2f80e280530b3c0838329001e089c09490190e7a200c09b4015802a3e4407182cf0652003c09485432212041c013823d20321cf439d87771fc20b4c7b4832f0016016c1ae81e90296029c07d4015859e00540848431001e04a419480e328be3e1419e8221051e15fc19884a30eae1ed4131935b002f10d416a40158652003c0ef8431002a0bbc10a822303de4c343b89074802b480439e8777261a041a003c04f04f1001608d89be8007040c1474001800e001400a8029004e000c0008e051c3e069c82a4007884a001a002c007000a18042128427005200ec00ac01500aa00140018001011e005c8868f91041a0a2470282710c510056000800318ae01142568001002a000c0038005084a4e4420c8883084e051c9a6936701ba1b2c0218be11f263e1453290e5031e16548e18e3e8087349c0218d3c808b001c2138001002a000c00280071c6214547ca8c250832220c0a3936700ad010e2378aad1a85001600180011c76001401a8003002a00044b790131f2a014a002c0010006001471d403b8006000471b803b1c3d00160148017000a000400180451c0900160038427002e001c0018015000200a402180010006387c71b803b000a180c6fa8e3f017e199427792ed25d1010e209949f00864ba471f40298052000c0038425084e220c9a68419000238dc00180012246387a02bcd3d0092350a029c08d1c6100a60018028802f000c00b4007800e000e039842905ea10a4001404f80a60a02001c4330006013c00a813b17c23e4c19480fd05aa0a3c0a180e52501014e13f868f025d013e0948003002a41ec032842f02120b542728052800710cc214800305e9012e00782d6800710a4001804b1342041a021d3671f024ada001c42905aa000c217804304c5000e2148002807700ec9ad87ad0f6a1ce439a874b2032403c0528836800704240258003009e015416680050bba077c1a4857d238214cc217874c809f0054148817307be17e428b94a7009e0a3c16a928117961d0a027c0150a2e01549d192070d361a8c232842f000a18c40ef853f0e99000e0018129085e0b5402782cd09de014e131837f051d013e0188929002a046416a82cd04c60524332846f08fa2462001c129002a17e4217812704c60b541948f3d009e1eb4147835b0e721d447ec80030105013e28b85f907be529c148817302320664a9494a1211a03440aa404b8852038a024c4ef20f10116013883903ee0fda021c57d00862c6a00ac001002a37942148015020900fe3ed868f0152278201cc1f104b900de42988ed090a23aa017c51d10b613c427e82ea8053000462b4025865a0aec0ec832903760a0a011c53b045e265a00ec2630afa4fdc16a40178002337a00ac015085200540008425084e387c8cb8e36802b0004167842f04c6465c21982d4800f0004167400582da0f0a000c08f000e000403e80bd00290006002801d095a000400b84250b4a001c9c8888308324bac2a08469084e115c08b4017895a023c0008023000a005c00ec00700390016003800500023112011c0070002008c00ac015000e00046eb4023817a3332003c0150b4a023c003807b006a00bc01184250832013c1448427111e00940698dfa804b00546fd946d1c01008e01b80051fa21094626401791064e443268419137e4b7c01a807501ba11a412b81c1038e11640968077084e126c1798165067603ea003c02f084e00bc0038425002e3f4466a4017802a3342003c02f002e) (ReplayFast.packedGroup 6 0x1541488173024a530434285890ff61efc580826b062e02cc9608235000101be00b808080b3020428a808b00b2180c03793671f9a3e0c7c5920709ed01be04080590116180c05e851500de23f448286df0dd624247e3890680df0204225805981021454045806f07be0164883871b06060bcc1da945c80b3020428a808d0d46021c4ac8058811b020428a93a3098a4c7c27b93ac80df022c05e8a3d06be3f1c2d640398102145404586010072013403791fd1f8e0d7c05e40238a76037c01140878c7e19b200dc4250c02021401380ab010e023c150801a810f0aa404482a1010d01be26283f30b35006e03781f5045a412439687390ed216c44cb801b0145022e213808081134f148718f6480ff022424e808501560fd403f408980da02ea042c08d085604a203fc4ad0162109401f406d884e024a033c6d5012a01c44d14057885602f201cc6a50bfa13540a3400f8072003a025c04b00720b5a000c125084a02c402b87fb0002163c34294c0800314cc9c8800080af0fb421380bb279202e2015c05501a900360368051007e0b44033806d00a200342e3910d00fe00ac02b810680ff01b4028803f006f3e54082400d80da003412d8037221a10c40288043020d00360368051007e00347c984c30b4100360368037006a003445583fa80db10ac01b4067806a4e2401b842b0651015e0ef831b059d00de01b80ab006e10a402880a4806f443401b403980d6020201bcf8504b602bc0318081084a4c343b98809070202c2004c4ad00f6002200bc425016100460408437002e00fc01c8129010201ac0158329002200dc16782f50b9e17c41e082cd0d5246bc03f4037802200fc0158329059e032c31681de802300440944017806e00ac194803f023e03f40948081082a098c14787e7002d00de094803901fa00ac194803f023e00dc040807b225610c421a8043011500de0408ff70862020403580570a6605a40838067086a00da033c5e100d900e6094802b065200e401f872f01c5015e1138056805704a401580810022019c218803905ea098c0f382ce80cf077c008911500ce014416740678baa0b6c1314045886e00fa016c231044a072a015c02b007200fa015c16902520204006806b00564b644df802d098602240338343035600345188081008a05c2041c4f105a9011619c932b130500ae040806b018e038c01582f5020e01440d580448057042c01580830e7a200c3b687770a7600ac04240c7845a08dc0e5400180020b22062c001042d030e0008cb2817f00046cd40bd8002356a05dc0011aa902e60008d44816b00046a340b18002353a057c0011a9102ae0008d58815300046da40a7800236f2052c0010389028e0008d8e813f00046cc409d800236ca04bc0011b0d023e0008d6a811b0004614408780023592037c0011af900fe000803e80db15f44bf4011810201ac083400d8002003401c803e801b0204018928326aa0034008892900da442421b82f7010201ac007830307d201c421a86d10a42023a036c2f7010201ac007830307d200c44948533007210d4040806b00e2003c368852106b2087470382e103e6027414f4039886e0202008c081086e1b54006830700624a0c040806b0022143403f91090a7a00e40d480bb130500e6035918680231b54040806b23ae10d403f400d810201ac21a8011001a1b5421b91d700fd00360188929010201ac0089355001a10d423e82f3001e035a008c081086a01ac00780110a4100de17c830905fe1f9c14240118a1a003436a808105e60c04018806b001e011c21b807f2212082ca15400d80620204035800f010e003436a83e706ae01c44948095150a0044040806b001e1b541f38357153a12345484011886a1482006c087065200c49aa9283010201ac0078097002210d423e816108ba00dc01c91090d4a003426680f100da1684033817080db16543888354807302040358435013d00de040804700624a0c26284c70d361a8c07790e9069500460408435010e4d5423e801101460ca49aa808100d6087c0078495077600c41fd92832212150401c8983006e40dc036895907d500de040806b008e01bc0ee914b006d00469aa847d012e021c9418533010201ac007808d014e004416c80a5013d029e194808100d60eec08340a580a2442418a81e5013b17541a2408d80624d54941808100d6003c023809d0146014488486a525d6023405290371fbe0f82052c329014e11bc5458a89014a3e942b289c2814b2a3c38a910314ce02941a882e514ad029e14c82bb0baa153c54d408d8e221c2c04640a5951a251c2488a8281470204035809f886e01fa04ec08100d6003c023809d011a3e943208696813b40dca9683e0812f021c9aa808100d6003c1f3835705260874049847d0a420b842788370812710d40404087810201ac007808701260b34354938f285e0582049c08100d61b5404a86650125025605180510121024e01886d51252020403586d500e224c2043c081086a021a048c5eb0bba0bc2047c35900fd022e040806b039609bc00880ff0115021e040806b001e4d5423e803107f64a0c0238983010e01bca0d8ac2811b23ac47a848311d9022e040806b04de0a6400887e7043d021e7d2806d010e242c48c849110b1021e04389110916215a043c4850906217a042c57d034202aa040c0010391)) (q (ReplayFast.packedGroup 6 0xbc00d8003016e00a40218003016e0014024801d007a00cc000826308de00c418f806d22124d342a78914800b00bc00b4003805e014400182dd0052006c02140038b0a12b4001800502d200bc008806d00261b5400c80c90056218442e801f0e1e1c0c42f88630c6619c434888230cd215bc7f7884f10a20c84005401f82d2004401580c90106216a00cc005005e00a419483bb00a5004e0028169005e00a419483bb0046014a002c02f002600bc002912b001a000c01085a0800b0064002801f0652000c1f981050052145c1668039077a19942de8a9c803f00647c0851702090066001859a800b00bc001859b099e014426283f300364bac9a68263229e0b3a001c0030d4a00bc03682cd01ce0b52001c6a5000600bc1664003805e001434e86a5009a01b436584c1097a1aac0068329000644241768021003209f401c834c803300a419483bd141e27bc50485af059d0016036802f0d4a0a2c26084bd065214840069109000a013401c80190062012401e84010d7a1664511401980724cf40028029003207dc022829713d625a41ba8189069e03dc1ad400b83ba007a003c02f009e002c00381048017013c0178037005e013c082802f001204ec5f08329295603f4084800b051d013e01782f5009a00bc00880c9005e013c0088029059e011c13985cf05461df43bf87731fc241bc5c94053802205a4015904c809f00bc014822905e9007e02a801e8033015400c40318062021200ec01d0109002e119800a8097133c09e400f944a0102000c00f00010126036804a80731b5401c400f805e003a023c1f70081005602a8014808300bc014402d8b8e010401d4003800600b2022c00300cd01060018090807b000c0274001832a000201dc003008100e60018094806b02640004033800601c2014c003020d009600186088047000c1f340218006097a00fc0030421007602380008033000c106400b89460062003c003001a35a2001c001085601b40008431003a077c0018073059e000416a800b0952000c039803f0b0a001c035808500f2098c9ad805d04c21ed406082cd0bfe54a409380fd045a15fc0568328803b0004001806b08624752001c02f0006004e03682d48007000400d8003005e002403580850afa00ec1314003800600bc1474009805e0bd2003c0010856038c4ad80010012038c009800300d600d480d92dd06520bd4003800901c6004c01a901b25ba0ca417a806d00063e4c7c280fd044204241a980198d1e15f41988757100a1f8c2c790850971004e000843112b6000400984370065004e00080130032000c026801f1f0a0944194802502ae125413b81bb04b9004e0008019003610dc00940198866006c000806904c5002e001828e8013003407140038012000c0118000800700040048437086201b40178003009201ac00e878528f648fc3c491290032106c494802100150076000802f0089002e02b82cc8013002c02680088017000400d802f00e90026005802f0011002e000802f00060ca4024806b010a0034a2f8f85049a450c218843505ea042400e800a8007000421b8002804f00bc0714003800210c40138003005e0e640148000804f00040018023809200bc035808500da517c21882e70622095421b81b10649000e00084370005002e14985dd0045000e000807b005e002c0a58009000200bc005814b000601b402484a680170004001811f01ea01b421882a70142026c02493ef1f6a0cbc03d802f00d6021400583d30f0a529413580d9063a0c9c99c8605291e0b141108026801701b4024802f0a42520c0054027804e01641f6803d0072016c030805302de07f2030c16f03e5016e185857f03421c8c10d40538d7a172c029899b15c2202426b87a080b309b410e826506120974029881128190086000878505560abc91f80210032052c08c82b10326028403580d9063a073c19580c1009201b4a3d8fb5005e4f6419a80e080730cb40ec833702dd002e000802f003e0124035808500da1484009803900b21e6c00540578aae015c56786dd1595015e36c86e91599000e000802f00050126000802f008a015c8a1802f0092013400440598002019401940578b0a00040178049003601e2026c43700010126000802f02960f7c21b80030232145c0cc4039a48e05aa011c02303c900ce0198000805f10ac000401b8862000200bc01102090026000802f02090006036800100b6002405d808100fe1094441934d0062106400080ab016211bc1cf914c801310a40404001810210a40408425000202d400b80850156000404580c901aa002406180270112020400480c3013e13c403085c90baa02fc00d8096802f02c4045808111064d3420c939101564bac8a780ba8003020400b80ab0a9e100c0008169011612b4040807d0176018c23785f701d20212000c0810a2a022c02c84190062527c494800101520124053400180de0204212805927224bac0458883269a106401c8001229e0272000c03900b201bc0008f95018600c40408419293e24a4026842527224bac44185150a9e021c261805703160ae403b40578af2171c29980570d7616d44048fdb046a4d2202bc081293e142c02b40878062020420c949f12524e447ca80c3052205cc28a90230c3a18548538203273203143d440019f2a030c2bc8081083201342e393910a66) (q (ReplayFast.packedGroup 2 0x441c82f48013011c00140078002001a002c02f00da00147ca80030082038c16a88390e6e1eac9ad801b04c500160008008800700c4000802f000600140368001005e00b401d86d51252013436a804900da007401e804b024613843c48034800701340124001805e00340138001000602dc00782ce8003) (ReplayFast.packedGroup 0 0x17804d007e00bc0028003000e0054004805f0e5a1ce407180290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32649 : (runProg 6 (evenMask 217) (s32649,get4 s32649 0) p32649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,Z5443,Z1026,Z1026⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6626,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2901,(R (R Z7233 u10 10) u74 74),Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4772 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1182,(R Z5716 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2224 44),Z6804,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3138 121),Z7429,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,(R (R (R Z4863 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨(R u91 Z1387 91),Z5872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2450,Z6948,Z2450,Z2450⟩,⟨Z3299,Z7685,Z3299,Z3299⟩⟩,⟨⟨Z804,(R Z5152 u36 36),Z804,Z804⟩,⟨Z1545,(R (R Z6191 u10 10) u74 74),Z1545,Z1545⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7089,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5503,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z6726,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2937 121),(R (R Z7264 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4797 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1219,Z5749,Z1219,Z1219⟩,⟨(R u37 Z2284 37),Z6860,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3195,Z7476,Z3195,Z3195⟩⟩,⟨⟨Z711,(R (R Z4887 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1425 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2486 u108 108),Z7003,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3319,Z7803,Z3319,Z3319⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5322,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1572 27),Z6246,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7146,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4035 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,Z5568,Z1111,Z1111⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6747,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2974 121),Z7309,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z565,(R (R Z4819 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1251 u72 72),(R Z5779 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2371,Z6895,Z2371,Z2371⟩,⟨Z3234,Z7519,Z3234,Z3234⟩⟩,⟨⟨Z733,Z4959,Z733,Z733⟩,⟨(R Z1499 u85 85),Z6090,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u98 Z2584 98),Z7034,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3382⟩,⟨⟨Z916,Z5364,Z916,Z916⟩,⟨Z1626,Z6366,Z1626,Z1626⟩,⟨(R u103 Z2849 103),(R (R Z7174 u10 10) u74 74),(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4749 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z5636,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2118 44),Z6774,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7372,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,(R (R Z4843 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1330 u10 10),Z5834,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2418,(R (R Z6916 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3271,Z7559,Z3271,Z3271⟩⟩,⟨⟨Z773,Z5047,Z773,Z773⟩,⟨Z1515,Z6128,Z1515,Z1515⟩,⟨(R u52 Z2651 52),Z7059,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3470⟩,⟨⟨(R u91 Z973 91),Z5404,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6474,Z1653,Z1653⟩,⟨(R u52 Z2872 52),(R (R Z7197 u10 10) u74 74),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,Z5460,Z1036,Z1036⟩,⟨(R (R Z1788 u36 36) u39 39),Z6680,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R Z2908 u116 116),(R (R Z7239 u10 10) u74 74),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4784 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1197 u85 85),Z5727,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2230 44),Z6824,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3173,Z7442,Z3173,Z3173⟩⟩,⟨⟨Z681,(R (R (R Z4867 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨(R u91 Z1391 91),Z5966,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2454 44),Z6956,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3305,Z7771,Z3305,Z3305⟩⟩,⟨⟨Z813,Z5178,Z813,Z813⟩,⟨Z1549,(R (R Z6204 u10 10) u74 74),Z1549,Z1549⟩,⟨(R Z2774 u38 38),Z7110,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1099 21),Z5508,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6731 u10 10) u74 74),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2941 121),(R (R Z7270 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,(R (R Z4802 u8 8) u72 72),Z512,Z512⟩,⟨Z1228,(R Z5763 u36 36),Z1228,Z1228⟩,⟨(R u37 Z2291 37),Z6872,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3200,Z7481,Z3200,Z3200⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4891 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1429 91),Z6054,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2511,Z7008,Z2511,Z2511⟩,⟨Z3341,Z7809,Z3341,Z3341⟩⟩,⟨⟨(R Z878 u85 85),Z5327,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z6270,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2808,Z7151,Z2808,Z2808⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z5580,Z1115,Z1115⟩,⟨(R u103 Z2042 103),(R (R Z6752 u10 10) u74 74),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u121 Z2978 121),Z7318,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4823 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5785 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2378 u109 109),Z6900,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3246,Z7534,Z3246,Z3246⟩⟩,⟨⟨Z751,(R Z5013 u36 36),Z751,Z751⟩,⟨Z1503,Z6100,Z1503,Z1503⟩,⟨Z2594,(R (R Z7039 u10 10) u74 74),Z2594,Z2594⟩,Z3388⟩,⟨⟨Z924,Z5369,Z924,Z924⟩,⟨Z1631,Z6382,Z1631,Z1631⟩,⟨(R u52 Z2860 52),(R (R Z7180 u10 10) u74 74),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3692⟩⟩,⟨⟨⟨Z181,(R (R Z4754 u8 8) u72 72),Z181,Z181⟩,⟨Z1147,Z5656,Z1147,Z1147⟩,⟨(R (R Z2166 u74 74) u108 108),Z6782,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z3100 u116 116),Z7386,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1356 u74 74),Z5849,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2438,Z6927,Z2438,Z2438⟩,⟨Z3275,Z7654,Z3275,Z3275⟩⟩,⟨⟨Z777,Z5084,Z777,Z777⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u52 Z2658 52),Z7071,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3489⟩,⟨⟨Z989,Z5410,Z989,Z989⟩,⟨Z1657,Z6570,Z1657,Z1657⟩,⟨(R u52 Z2876 52),(R (R Z7204 u10 10) u74 74),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1040 u116 116),(R Z5468 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1815 u97 97),Z6713,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u57 Z2929 57),(R (R Z7245 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4788 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1201,Z5734,Z1201,Z1201⟩,⟨(R u44 Z2239 44),Z6848,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3179,Z7458,Z3179,Z3179⟩⟩,⟨⟨Z691,(R (R Z4873 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1398 27),Z5986,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2471,Z6976,Z2471,Z2471⟩,⟨Z3310,Z7782,Z3310,Z3310⟩⟩,⟨⟨Z822,Z5210,Z822,Z822⟩,⟨(R u27 Z1554 27),(R (R Z6216 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2779 u38 38),Z7122,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3882,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 Z1103 21),Z5530,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6736,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2945 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4807 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,(R Z5769 u36 36),Z1236,Z1236⟩,⟨Z2339,Z6883,Z2339,Z2339⟩,⟨Z3206,Z7503,Z3206,Z3206⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4898 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u21 Z1455 21),Z6059,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7014,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3355,Z7816,Z3355,Z3355⟩⟩,⟨⟨Z901,Z5337,Z901,Z901⟩,⟨(R u91 Z1596 91),Z6305,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2817,Z7162,Z2817,Z2817⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4737 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z5591,Z1135,Z1135⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6758 u10 10) u74 74),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2982 121),Z7340,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z608,(R (R Z4827 u8 8) u72 72),Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5789,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,(R (R Z6905 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3262,Z7540,Z3262,Z3262⟩⟩,⟨⟨Z755,(R Z5018 u36 36),Z755,Z755⟩,⟨Z1507,Z6110,Z1507,Z1507⟩,⟨(R u52 Z2604 52),(R (R Z7045 u10 10) u74 74),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3443⟩,⟨⟨Z931,(R Z5377 u36 36),Z931,Z931⟩,⟨Z1644,Z6398,Z1644,Z1644⟩,⟨(R u52 Z2864 52),(R (R Z7186 u10 10) u74 74),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3719⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4761 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1151 21),Z5691,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2179 44),Z6791,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z3106 57),Z7403,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,(R (R Z4853 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1378 91),Z5853,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2442 44),Z6935,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3279,Z7661,Z3279,Z3279⟩⟩,⟨⟨Z784,(R Z5092 u36 36),Z784,Z784⟩,⟨Z1532,Z6166,Z1532,Z1532⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7077,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3517⟩,⟨⟨(R u52 Z1002 52),(R Z5421 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6584,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2887,(R (R Z7210 u10 10) u74 74),Z2887,Z2887⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5490,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u98 Z1857 98),Z6720,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2933 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4793 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1206,Z5739,Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6854,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3184,Z7465,Z3184,Z3184⟩⟩,⟨⟨Z701,(R (R Z4880 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1421 91),Z6018,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2481,Z6983,Z2481,Z2481⟩,⟨Z3314,Z7788,Z3314,Z3314⟩⟩,⟨⟨(R Z827 u72 72),Z5303,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),(R (R Z6226 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2797,Z7140,Z2797,Z2797⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3891,Z88,Z88⟩,⟨Z1107,Z5540,Z1107,Z1107⟩,⟨(R u103 Z2009 103),Z6742,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2951 57),(R (R Z7286 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4813 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1245,(R Z5773 u36 36),Z1245,Z1245⟩,⟨(R Z2354 u38 38),Z6889,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3210,Z7509,Z3210,Z3210⟩⟩,⟨⟨Z727,(R (R Z4902 u8 8) u72 72),Z727,Z727⟩,⟨(R Z1494 u85 85),Z6068,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2552 52),Z7025,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3373,Z7840,Z3373,Z3373⟩⟩,⟨⟨Z908,Z5341,Z908,Z908⟩,⟨Z1618,Z6316,Z1618,Z1618⟩,⟨(R Z2830 u39 39),Z7170,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4743 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,Z5601,Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R (R Z6763 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7365,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4835 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1307,Z5820,Z1307,Z1307⟩,⟨Z2398,(R (R Z6911 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3266,Z7545,Z3266,Z3266⟩⟩,⟨⟨Z764,Z5029,Z764,Z764⟩,⟨Z1511,Z6122,Z1511,Z1511⟩,⟨(R Z2645 u116 116),(R (R Z7051 u10 10) u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3451⟩,⟨⟨Z935,Z5393,Z935,Z935⟩,⟨Z1649,Z6461,Z1649,Z1649⟩,⟨Z2868,(R (R Z7191 u10 10) u74 74),Z2868,Z2868⟩,Z3742⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4766 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1162 21),(R Z5710 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2219 u108 108),Z6798,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3116 57),Z7409,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4858 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z5865,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2446 44),Z6943,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3284,Z7673,Z3284,Z3284⟩⟩,⟨⟨Z793,Z5104,Z793,Z793⟩,⟨Z1539,(R (R Z6178 u10 10) u74 74),Z1539,Z1539⟩,⟨(R u37 Z2703 37),Z7083,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3525⟩,⟨⟨(R u52 Z1009 52),Z5431,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6610,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2894,(R (R Z7227 u10 10) u74 74),Z2894,Z2894⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,Z5450,Z1027,Z1027⟩,⟨Z1765,Z6667,Z1765,Z1765⟩,⟨Z2905,(R (R Z7235 u10 10) u74 74),Z2905,Z2905⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4773 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1183,Z5717,Z1183,Z1183⟩,⟨(R u44 Z2226 44),Z6820,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3144 121),Z7431,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z675,(R (R (R Z4864 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u91 Z1388 91),Z5954,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,Z6950,Z2451,Z2451⟩,⟨Z3300,Z7703,Z3300,Z3300⟩⟩,⟨⟨Z807,(R Z5154 u36 36),Z807,Z807⟩,⟨Z1546,(R (R Z6198 u10 10) u74 74),Z1546,Z1546⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7090,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3873,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1096 21),Z5505,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6728,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u121 Z2938 121),(R (R Z7266 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4798 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1224 u8 8),Z5750,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2285 37),Z6861,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3196,Z7477,Z3196,Z3196⟩⟩,⟨⟨Z712,(R (R Z4888 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1426 91),Z6042,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2487 u108 108),Z7004,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3325,Z7805,Z3325,Z3325⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5323,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1580 91),Z6250,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7147,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4539,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,Z5572,Z1112,Z1112⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6748 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2975 121),Z7311,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z570,(R (R Z4820 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1252 u72 72),(R Z5780 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2374,Z6896,Z2374,Z2374⟩,⟨Z3239,Z7520,Z3239,Z3239⟩⟩,⟨⟨Z739,Z4962,Z739,Z739⟩,⟨Z1500,Z6093,Z1500,Z1500⟩,⟨(R u98 Z2586 98),Z7036,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3384⟩,⟨⟨Z920,Z5365,Z920,Z920⟩,⟨Z1627,Z6368,Z1627,Z1627⟩,⟨(R u103 Z2852 103),(R (R Z7176 u10 10) u74 74),(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3689⟩⟩,⟨⟨⟨Z175,(R (R Z4750 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1144 u85 85),Z5648,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2142 u10 10) u34 34),Z6776,(R (R Z2142 u10 10) u34 34),(R (R Z2142 u10 10) u34 34)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7374,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z628,(R (R Z4845 u8 8) u72 72),Z628,Z628⟩,⟨Z1344,Z5844,Z1344,Z1344⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3272,Z7560,Z3272,Z3272⟩⟩,⟨⟨Z774,(R Z5078 u36 36),Z774,Z774⟩,⟨Z1516,Z6134,Z1516,Z1516⟩,⟨(R u52 Z2652 52),Z7060,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3472⟩,⟨⟨(R u91 Z977 91),Z5405,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z6482,Z1654,Z1654⟩,⟨Z2873,(R (R Z7199 u10 10) u74 74),Z2873,Z2873⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1037 u116 116),Z5461,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u103 Z1797 103),Z6682,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2910 u116 116),(R (R Z7240 u10 10) u74 74),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4785 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1198 u85 85),Z5728,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),Z6830,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3174,Z7453,Z3174,Z3174⟩⟩,⟨⟨Z685,(R (R Z4868 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1392 91),Z5970,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2455,Z6957,Z2455,Z2455⟩,⟨Z3307,Z7773,Z3307,Z3307⟩⟩,⟨⟨Z815,Z5180,Z815,Z815⟩,⟨Z1550,(R (R Z6209 u10 10) u74 74),Z1550,Z1550⟩,⟨(R Z2776 u38 38),Z7112,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1100 21),Z5510,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6732,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2942 121),(R (R Z7271 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1231,(R Z5764 u36 36),Z1231,Z1231⟩,⟨Z2299,Z6876,Z2299,Z2299⟩,⟨Z3201,Z7482,Z3201,Z3201⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4892 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1430 91),Z6055,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),Z7010,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨Z883,(R Z5330 u36 36),Z883,Z883⟩,⟨(R u91 Z1590 91),Z6282,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2811,Z7158,Z2811,Z2811⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4733 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5583,Z1132,Z1132⟩,⟨(R u103 Z2043 103),(R (R Z6753 u10 10) u74 74),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u121 Z2979 121),Z7334,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4824 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5786 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z6901 u10 10) u74 74),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3258,Z7536,Z3258,Z3258⟩⟩,⟨⟨Z752,(R Z5014 u36 36),Z752,Z752⟩,⟨Z1504,(R (R Z6102 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u52 Z2595 52),(R (R Z7041 u10 10) u74 74),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3390⟩,⟨⟨Z925,Z5370,Z925,Z925⟩,⟨Z1640,Z6384,Z1640,Z1640⟩,⟨Z2861,(R (R Z7182 u10 10) u74 74),Z2861,Z2861⟩,Z3694⟩⟩,⟨⟨⟨Z182,(R (R Z4756 u8 8) u72 72),Z182,Z182⟩,⟨Z1148,Z5659,Z1148,Z1148⟩,⟨Z2170,Z6784,Z2170,Z2170⟩,⟨(R Z3101 u108 108),Z7399,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4850 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1357 u74 74),Z5850,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2439,Z6930,Z2439,Z2439⟩,⟨Z3276,Z7655,Z3276,Z3276⟩⟩,⟨⟨Z778,Z5085,Z778,Z778⟩,⟨Z1520,Z6150,Z1520,Z1520⟩,⟨(R u52 Z2660 52),Z7073,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3491⟩,⟨⟨Z992,Z5412,Z992,Z992⟩,⟨Z1658,Z6572,Z1658,Z1658⟩,⟨(R u52 Z2877 52),(R (R Z7206 u10 10) u74 74),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1041 u116 116),(R Z5469 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1845 98),(R (R Z6714 u10 10) u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u121 Z2930 121),(R (R Z7246 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1202,Z5735,Z1202,Z1202⟩,⟨(R u44 Z2242 44),Z6850,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3180,Z7459,Z3180,Z3180⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4876 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1399 27),Z5994,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2475,Z6977,Z2475,Z2475⟩,⟨Z3311,Z7784,Z3311,Z3311⟩⟩,⟨⟨(R Z824 u72 72),Z5230,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),(R (R Z6222 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2790,Z7126,Z2790,Z2790⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1104 21),Z5535,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6737,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u57 Z2947 57),(R (R Z7282 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4808 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,(R Z5770 u36 36),Z1238,Z1238⟩,⟨(R Z2350 u38 38),(R (R Z6884 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3207,Z7504,Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z4899 u8 8) u72 72),Z724,Z724⟩,⟨Z1470,Z6065,Z1470,Z1470⟩,⟨Z2541,Z7015,Z2541,Z2541⟩,⟨Z3357,Z7817,Z3357,Z3357⟩⟩,⟨⟨Z904,Z5338,Z904,Z904⟩,⟨(R u91 Z1597 91),Z6307,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,Z7164,Z2824,Z2824⟩,Z3649⟩⟩,⟨⟨⟨Z139,(R (R Z4740 u8 8) u72 72),Z139,Z139⟩,⟨Z1136,Z5594,Z1136,Z1136⟩,⟨(R u57 Z2076 57),(R (R Z6759 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7341,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4831 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5792,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,(R (R Z6906 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3263,Z7541,Z3263,Z3263⟩⟩,⟨⟨Z758,Z5021,Z758,Z758⟩,⟨Z1508,Z6113,Z1508,Z1508⟩,⟨(R Z2641 u116 116),(R (R Z7047 u10 10) u74 74),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3446⟩,⟨⟨Z932,(R Z5378 u36 36),Z932,Z932⟩,⟨Z1646,Z6450,Z1646,Z1646⟩,⟨(R u52 Z2865 52),(R (R Z7187 u10 10) u74 74),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3727⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4763 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1152 21),Z5703,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2188,Z6794,Z2188,Z2188⟩,⟨(R u57 Z3110 57),Z7405,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4855 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5854,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2443,Z6937,Z2443,Z2443⟩,⟨Z3281,Z7662,Z3281,Z3281⟩⟩,⟨⟨Z787,Z5095,Z787,Z787⟩,⟨Z1533,(R (R Z6170 u10 10) u74 74),Z1533,Z1533⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7079,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3519⟩,⟨⟨Z1003,Z5426,Z1003,Z1003⟩,⟨(R u98 Z1752 98),Z6590,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2888,(R (R Z7212 u10 10) u74 74),Z2888,Z2888⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5491,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6722,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2934 121),(R (R Z7260 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z406,(R (R Z4794 u8 8) u72 72),Z406,Z406⟩,⟨Z1208,Z5743,Z1208,Z1208⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6855,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3187,Z7466,Z3187,Z3187⟩⟩,⟨⟨Z705,(R (R Z4884 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1422 91),Z6022,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2482 u108 108),Z6986,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3315,Z7789,Z3315,Z3315⟩⟩,⟨⟨(R Z828 u72 72),Z5309,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z6228 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7142,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3983 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z5545 u36 36),Z1108,Z1108⟩,⟨Z2011,Z6743,Z2011,Z2011⟩,⟨(R u57 Z2952 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4814 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),(R Z5774 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2355 u38 38),Z6890,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨Z728,(R (R Z4903 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1495 u85 85),Z6070,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2554 52),Z7028,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3375,Z7846,Z3375,Z3375⟩⟩,⟨⟨Z909,Z5350,Z909,Z909⟩,⟨Z1620,Z6338,Z1620,Z1620⟩,⟨Z2839,Z7171,Z2839,Z2839⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4744 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,Z5604,Z1140,Z1140⟩,⟨(R u121 Z2106 121),Z6767,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7367,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4836 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1318,Z5824,Z1318,Z1318⟩,⟨(R Z2403 u39 39),(R (R Z6912 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3268,Z7552,Z3268,Z3268⟩⟩,⟨⟨Z765,Z5033,Z765,Z765⟩,⟨Z1512,Z6125,Z1512,Z1512⟩,⟨Z2646,(R (R Z7052 u10 10) u74 74),Z2646,Z2646⟩,Z3463⟩,⟨⟨(R u27 Z941 27),Z5399,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z6462,Z1650,Z1650⟩,⟨Z2869,(R (R Z7193 u10 10) u74 74),Z2869,Z2869⟩,Z3743⟩⟩,⟨⟨⟨Z247,(R (R Z4767 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1164 21),(R Z5712 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2220 u108 108),Z6800,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3117 57),Z7425,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5869,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2447 44),Z6944,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3290,Z7675,Z3290,Z3290⟩⟩,⟨⟨(R Z799 u8 8),Z5123,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,(R (R Z6186 u10 10) u74 74),Z1540,Z1540⟩,⟨(R u37 Z2708 37),Z7084,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩,⟨⟨Z1016,Z5432,Z1016,Z1016⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6612,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2895,(R (R Z7229 u10 10) u74 74),Z2895,Z2895⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1029,Z5452,Z1029,Z1029⟩,⟨(R (R Z1786 u36 36) u39 39),Z6670,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R Z2906 u116 116),(R (R Z7236 u10 10) u74 74),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4777 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1195 u85 85),Z5721,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2227 44),Z6821,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩,⟨⟨Z679,(R (R (R Z4865 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨(R u91 Z1389 91),Z5958,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2452 44),Z6951,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3303,Z7721,Z3303,Z3303⟩⟩,⟨⟨Z809,Z5176,Z809,Z809⟩,⟨Z1547,(R (R Z6200 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2753,Z7093,Z2753,Z2753⟩,Z3551⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u21 Z1097 21),Z5506,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6729,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2939 121),(R (R Z7267 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4799 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),Z5751,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2287 37),Z6869,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3198,Z7478,Z3198,Z3198⟩⟩,⟨⟨Z713,(R (R Z4889 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1427 91),Z6046,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,Z7006,Z2488,Z2488⟩,⟨Z3326,Z7806,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z859 65),Z5324,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z6258,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2806,Z7149,Z2806,Z2806⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,Z5574,Z1113,Z1113⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R Z6749 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R u121 Z2976 121),Z7312,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4821 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1253 u72 72),(R Z5783 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6898,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3240,Z7531,Z3240,Z3240⟩⟩,⟨⟨Z742,Z4964,Z742,Z742⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨(R u98 Z2587 98),(R (R Z7037 u10 10) u74 74),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3385⟩,⟨⟨Z921,Z5366,Z921,Z921⟩,⟨Z1628,Z6370,Z1628,Z1628⟩,⟨(R Z2854 u117 117),(R (R Z7177 u10 10) u74 74),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3690⟩⟩,⟨⟨⟨Z176,(R (R Z4751 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1145 u85 85),Z5650,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2148 98),Z6779,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7375,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4846 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1354 u74 74),Z5847,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2436 44),Z6923,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3273,Z7566,Z3273,Z3273⟩⟩,⟨⟨Z775,Z5082,Z775,Z775⟩,⟨Z1517,Z6136,Z1517,Z1517⟩,⟨(R u52 Z2654 52),Z7068,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3475⟩,⟨⟨(R u91 Z980 91),Z5408,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z6486,Z1655,Z1655⟩,⟨Z2874,(R (R Z7200 u10 10) u74 74),Z2874,Z2874⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1038 u116 116),Z5462,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u103 Z1798 103),Z6706,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2911 u116 116),(R (R Z7242 u10 10) u74 74),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4786 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1199,Z5729,Z1199,Z1199⟩,⟨(R u44 Z2235 44),Z6833,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3175,Z7455,Z3175,Z3175⟩⟩,⟨⟨Z686,(R (R Z4869 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1393 91),Z5974,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2464,Z6973,Z2464,Z2464⟩,⟨Z3308,Z7774,Z3308,Z3308⟩⟩,⟨⟨Z816,Z5184,Z816,Z816⟩,⟨Z1551,(R (R Z6210 u10 10) u74 74),Z1551,Z1551⟩,⟨(R Z2777 u38 38),Z7113,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1101 21),Z5519,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6733,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2943 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4805 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,(R Z5765 u36 36),Z1232,Z1232⟩,⟨Z2329,Z6877,Z2329,Z2329⟩,⟨Z3204,Z7486,Z3204,Z3204⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4894 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1446,Z6057,Z1446,Z1446⟩,⟨(R u121 Z2523 121),Z7011,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3352,Z7811,Z3352,Z3352⟩⟩,⟨⟨Z896,Z5333,Z896,Z896⟩,⟨(R u91 Z1591 91),Z6286,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2813,Z7160,Z2813,Z2813⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4734 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5584,Z1133,Z1133⟩,⟨(R u103 Z2045 103),(R (R Z6755 u10 10) u74 74),(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u121 Z2980 121),Z7335,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4825 u8 8) u72 72),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5787 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z6902 u10 10) u74 74),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3259,Z7537,Z3259,Z3259⟩⟩,⟨⟨Z753,(R Z5016 u36 36),Z753,Z753⟩,⟨Z1505,(R (R Z6104 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u52 Z2597 52),(R (R Z7042 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3434⟩,⟨⟨Z927,(R Z5375 u36 36),Z927,Z927⟩,⟨Z1642,Z6390,Z1642,Z1642⟩,⟨Z2862,(R (R Z7183 u10 10) u74 74),Z2862,Z2862⟩,Z3696⟩⟩,⟨⟨⟨Z187,(R (R Z4757 u8 8) u72 72),Z187,Z187⟩,⟨(R u21 Z1149 21),Z5661,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2172 44),Z6788,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7400,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4851 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1358 u74 74),Z5851,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2440 44),Z6932,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3277,Z7657,Z3277,Z3277⟩⟩,⟨⟨Z780,Z5089,Z780,Z780⟩,⟨Z1521,Z6158,Z1521,Z1521⟩,⟨(R u52 Z2662 52),Z7074,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3495⟩,⟨⟨(R u52 Z999 52),Z5414,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6578,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2878 52),(R (R Z7207 u10 10) u74 74),(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1044 21),Z5477,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u98 Z1848 98),Z6717,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2931 121),(R (R Z7247 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4791 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1203,Z5736,Z1203,Z1203⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6851,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3181,Z7462,Z3181,Z3181⟩⟩,⟨⟨Z699,(R (R Z4878 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1400 27),Z5998,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2476,Z6979,Z2476,Z2476⟩,⟨Z3312,Z7785,Z3312,Z3312⟩⟩,⟨⟨(R Z825 u72 72),Z5231,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),(R (R Z6224 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2792,Z7137,Z2792,Z2792⟩,Z3589⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3885,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1105 21),Z5537,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6739,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u57 Z2949 57),(R (R Z7284 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4809 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1240,(R Z5771 u36 36),Z1240,Z1240⟩,⟨(R Z2351 u38 38),Z6886,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3208,Z7506,Z3208,Z3208⟩⟩,⟨⟨Z725,(R (R Z4900 u8 8) u72 72),Z725,Z725⟩,⟨Z1476,Z6066,Z1476,Z1476⟩,⟨(R u52 Z2542 52),Z7022,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨Z905,Z5339,Z905,Z905⟩,⟨(R u91 Z1598 91),Z6313,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2827 u39 39),Z7165,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R (R Z4741 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨Z1137,Z5596,Z1137,Z1137⟩,⟨(R u57 Z2083 57),(R (R Z6761 u10 10) u74 74),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7351,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4832 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5793,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2394,(R (R Z6908 u10 10) u74 74),Z2394,Z2394⟩,⟨Z3264,Z7543,Z3264,Z3264⟩⟩,⟨⟨Z760,Z5022,Z760,Z760⟩,⟨Z1509,Z6114,Z1509,Z1509⟩,⟨(R Z2642 u116 116),(R (R Z7048 u10 10) u74 74),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3447⟩,⟨⟨Z933,(R Z5379 u36 36),Z933,Z933⟩,⟨Z1647,Z6458,Z1647,Z1647⟩,⟨(R u52 Z2866 52),(R (R Z7188 u10 10) u74 74),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3729⟩⟩,⟨⟨⟨Z191,(R (R Z4764 u8 8) u72 72),Z191,Z191⟩,⟨Z1158,Z5705,Z1158,Z1158⟩,⟨Z2196,Z6795,Z2196,Z2196⟩,⟨(R u57 Z3111 57),Z7406,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4856 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1380 91),Z5857,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2444,Z6938,Z2444,Z2444⟩,⟨Z3282,Z7664,Z3282,Z3282⟩⟩,⟨⟨Z789,Z5098,Z789,Z789⟩,⟨Z1535,(R (R Z6174 u10 10) u74 74),Z1535,Z1535⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7080,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3521⟩,⟨⟨(R u52 Z1005 52),Z5428,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1753 98),Z6598,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2889,(R (R Z7213 u10 10) u74 74),Z2889,Z2889⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5493,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z6723,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2935 121),(R (R Z7262 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4795 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1210,Z5747,Z1210,Z1210⟩,⟨(R u37 Z2278 37),Z6857,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,Z7467,Z3192,Z3192⟩⟩,⟨⟨Z706,(R (R Z4885 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1423 91),Z6026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2483 u108 108),Z6990,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3316,Z7790,Z3316,Z3316⟩⟩,⟨⟨(R Z829 u72 72),Z5313,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z6230 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2801 u117 117),Z7143,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4007 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,(R Z5546 u36 36),Z1109,Z1109⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6745,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2953 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4815 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,(R Z5775 u36 36),Z1249,Z1249⟩,⟨Z2367,Z6892,Z2367,Z2367⟩,⟨Z3219,Z7513,Z3219,Z3219⟩⟩,⟨⟨Z729,Z4906,Z729,Z729⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨(R u98 Z2573 98),Z7029,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3378⟩,⟨⟨Z910,Z5352,Z910,Z910⟩,⟨Z1621,Z6354,Z1621,Z1621⟩,⟨(R u103 Z2840 103),Z7172,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3666⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4747 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,Z5606,Z1141,Z1141⟩,⟨(R (R Z2112 u97 97) u109 109),Z6770,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7368,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4838 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1325,Z5832,Z1325,Z1325⟩,⟨(R Z2404 u39 39),(R (R Z6914 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3269,Z7554,Z3269,Z3269⟩⟩,⟨⟨Z771,Z5039,Z771,Z771⟩,⟨Z1513,Z6126,Z1513,Z1513⟩,⟨(R u52 Z2648 52),Z7054,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3465⟩,⟨⟨(R u91 Z967 91),Z5402,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z6463,Z1651,Z1651⟩,⟨(R u52 Z2870 52),(R (R Z7194 u10 10) u74 74),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4769 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1180,(R Z5713 u36 36),Z1180,Z1180⟩,⟨(R Z2221 u108 108),Z6801,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3118 57),Z7426,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,(R (R (R Z4861 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u91 Z1384 91),Z5870,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2448 44),Z6945,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3291,Z7676,Z3291,Z3291⟩⟩,⟨⟨(R Z801 u8 8),Z5134,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R (R Z6189 u10 10) u74 74),Z1541,Z1541⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7086,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3546⟩,⟨⟨Z1018,Z5439,Z1018,Z1018⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6618,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2899,(R (R Z7230 u10 10) u74 74),Z2899,Z2899⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5457,Z1032,Z1032⟩,⟨(R (R Z1787 u36 36) u39 39),Z6678,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R Z2907 u116 116),(R (R Z7237 u10 10) u74 74),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4780 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),Z5725,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),Z6823,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3172,Z7435,Z3172,Z3172⟩⟩,⟨⟨Z680,(R (R (R Z4866 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨(R u91 Z1390 91),(R (R Z5962 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2453 44),Z6954,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3304,Z7770,Z3304,Z3304⟩⟩,⟨⟨Z810,Z5177,Z810,Z810⟩,⟨Z1548,(R (R Z6202 u10 10) u74 74),Z1548,Z1548⟩,⟨Z2755,Z7109,Z2755,Z2755⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1098 21),Z5507,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6730,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2940 121),(R (R Z7269 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4801 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1227 u8 8),(R Z5761 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2290 37),Z6871,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3199,Z7480,Z3199,Z3199⟩⟩,⟨⟨Z717,(R (R Z4890 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1428 91),Z6053,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),Z7007,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3339,Z7807,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z866 65),Z5326,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6262,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2807,Z7150,Z2807,Z2807⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4659,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5578,Z1114,Z1114⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6750 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2977 121),Z7317,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z582,(R (R Z4822 u8 8) u72 72),Z582,Z582⟩,⟨Z1254,(R Z5784 u36 36),Z1254,Z1254⟩,⟨(R (R Z2377 u102 102) u109 109),Z6899,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3245,Z7533,Z3245,Z3245⟩⟩,⟨⟨Z747,Z5004,Z747,Z747⟩,⟨Z1502,Z6098,Z1502,Z1502⟩,⟨(R Z2589 u116 116),(R (R Z7038 u10 10) u74 74),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3386⟩,⟨⟨Z922,Z5367,Z922,Z922⟩,⟨Z1629,Z6378,Z1629,Z1629⟩,⟨Z2859,(R (R Z7179 u10 10) u74 74),Z2859,Z2859⟩,Z3691⟩⟩,⟨⟨⟨Z177,(R (R Z4753 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1146 u85 85),Z5655,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u98 Z2160 98),Z6781,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7383,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4847 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1355,Z5848,Z1355,Z1355⟩,⟨Z2437,Z6924,Z2437,Z2437⟩,⟨Z3274,Z7652,Z3274,Z3274⟩⟩,⟨⟨Z776,Z5083,Z776,Z776⟩,⟨Z1518,Z6138,Z1518,Z1518⟩,⟨(R u52 Z2656 52),Z7070,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3488⟩,⟨⟨Z985,Z5409,Z985,Z985⟩,⟨Z1656,Z6498,Z1656,Z1656⟩,⟨Z2875,(R (R Z7203 u10 10) u74 74),Z2875,Z2875⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1039 u116 116),Z5463,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1799,Z6710,Z1799,Z1799⟩,⟨(R u57 Z2915 57),(R (R Z7243 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z300,(R (R Z4787 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1200 u85 85),Z5730,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2236 44),Z6837,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3178,Z7456,Z3178,Z3178⟩⟩,⟨⟨Z687,(R (R Z4872 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1395 27),Z5982,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2465,Z6974,Z2465,Z2465⟩,⟨Z3309,Z7775,Z3309,Z3309⟩⟩,⟨⟨Z819,Z5194,Z819,Z819⟩,⟨Z1552,(R (R Z6211 u10 10) u74 74),Z1552,Z1552⟩,⟨(R Z2778 u38 38),Z7119,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1102 21),Z5521,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6734,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2944 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4806 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,(R Z5767 u36 36),Z1234,Z1234⟩,⟨Z2332,Z6881,Z2332,Z2332⟩,⟨Z3205,Z7488,Z3205,Z3205⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4895 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨(R u121 Z2529 121),Z7013,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,Z7815,Z3353,Z3353⟩⟩,⟨⟨Z898,Z5334,Z898,Z898⟩,⟨(R u91 Z1592 91),Z6294,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2815,Z7161,Z2815,Z2815⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4735 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z5587,Z1134,Z1134⟩,⟨Z2054,(R (R Z6756 u10 10) u74 74),Z2054,Z2054⟩,⟨(R u121 Z2981 121),Z7338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,(R (R Z4826 u8 8) u72 72),Z596,Z596⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5788 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2382,(R (R Z6903 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3260,Z7538,Z3260,Z3260⟩⟩,⟨⟨Z754,(R Z5017 u36 36),Z754,Z754⟩,⟨Z1506,Z6106,Z1506,Z1506⟩,⟨(R u52 Z2600 52),(R (R Z7044 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3441⟩,⟨⟨Z930,(R Z5376 u36 36),Z930,Z930⟩,⟨Z1643,Z6394,Z1643,Z1643⟩,⟨Z2863,(R (R Z7185 u10 10) u74 74),Z2863,Z2863⟩,Z3707⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1150 21),(R Z5667 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2175 44),Z6790,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7402,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z645,(R (R Z4852 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2441 44),Z6934,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3278,Z7658,Z3278,Z3278⟩⟩,⟨⟨Z781,Z5091,Z781,Z781⟩,⟨Z1527,Z6162,Z1527,Z1527⟩,⟨(R u52 Z2665 52),Z7076,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3496⟩,⟨⟨Z1001,Z5420,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6582,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2879,(R (R Z7209 u10 10) u74 74),Z2879,Z2879⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5484,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1851,Z6719,Z1851,Z1851⟩,⟨(R u121 Z2932 121),(R (R Z7257 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4792 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1205,Z5737,Z1205,Z1205⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6853,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3182,Z7463,Z3182,Z3182⟩⟩,⟨⟨Z700,(R (R Z4879 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1404 27),Z6006,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,Z6980,Z2477,Z2477⟩,⟨Z3313,Z7786,Z3313,Z3313⟩⟩,⟨⟨Z826,Z5234,Z826,Z826⟩,⟨(R u27 Z1560 27),(R (R Z6225 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2794,Z7139,Z2794,Z2794⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3890,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1106,Z5538,Z1106,Z1106⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6740,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u57 Z2950 57),(R (R Z7285 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4810 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1242,(R Z5772 u36 36),Z1242,Z1242⟩,⟨(R Z2353 u38 38),Z6887,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3209,Z7507,Z3209,Z3209⟩⟩,⟨⟨Z726,(R (R Z4901 u8 8) u72 72),Z726,Z726⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨Z2548,Z7024,Z2548,Z2548⟩,⟨Z3372,Z7836,Z3372,Z3372⟩⟩,⟨⟨Z906,Z5340,Z906,Z906⟩,⟨Z1606,Z6314,Z1606,Z1606⟩,⟨(R Z2829 u39 39),Z7166,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4742 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,Z5600,Z1138,Z1138⟩,⟨(R u121 Z2093 121),(R (R Z6762 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7362,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4834 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5799,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2395,(R (R Z6909 u10 10) u74 74),Z2395,Z2395⟩,⟨Z3265,Z7544,Z3265,Z3265⟩⟩,⟨⟨Z761,Z5026,Z761,Z761⟩,⟨Z1510,Z6115,Z1510,Z1510⟩,⟨(R Z2644 u116 116),(R (R Z7050 u10 10) u74 74),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3449⟩,⟨⟨Z934,Z5392,Z934,Z934⟩,⟨Z1648,Z6460,Z1648,Z1648⟩,⟨Z2867,(R (R Z7190 u10 10) u74 74),Z2867,Z2867⟩,Z3739⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4765 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1160 21),(R Z5709 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2217 u108 108),Z6797,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3112 57),Z7408,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4857 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),Z5863,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,Z6941,Z2445,Z2445⟩,⟨Z3283,Z7665,Z3283,Z3283⟩⟩,⟨⟨Z790,Z5100,Z790,Z790⟩,⟨Z1537,(R (R Z6177 u10 10) u74 74),Z1537,Z1537⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7081,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3524⟩,⟨⟨(R u52 Z1008 52),Z5430,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1754 98),Z6606,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2893,(R (R Z7214 u10 10) u74 74),Z2893,Z2893⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5499,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z6725,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2936 121),(R (R Z7263 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4796 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,Z5748,Z1212,Z1212⟩,⟨(R u37 Z2281 37),Z6858,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3193,Z7474,Z3193,Z3193⟩⟩,⟨⟨Z707,(R (R Z4886 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1424 91),Z6030,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2484 u108 108),Z7001,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3317,Z7794,Z3317,Z3317⟩⟩,⟨⟨Z830,Z5316,Z830,Z830⟩,⟨(R u27 Z1571 27),Z6238,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7144,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4023 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1110,(R Z5548 u36 36),Z1110,Z1110⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6746,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2973 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z560,(R (R (R Z4816 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R Z1250 u72 72),(R Z5776 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2368,Z6893,Z2368,Z2368⟩,⟨Z3233,Z7516,Z3233,Z3233⟩⟩,⟨⟨Z732,Z4948,Z732,Z732⟩,⟨(R Z1498 u85 85),Z6084,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2577 98),Z7030,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3380⟩,⟨⟨Z913,Z5361,Z913,Z913⟩,⟨Z1622,Z6358,Z1622,Z1622⟩,⟨(R u103 Z2842 103),(R (R Z7173 u10 10) u74 74),(R u103 Z2842 103),(R u103 Z2842 103)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4748 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),(R Z5612 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2117,Z6771,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7371,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4842 u8 8) u72 72),Z618,Z618⟩,⟨Z1329,Z5833,Z1329,Z1329⟩,⟨(R Z2406 u39 39),(R (R Z6915 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3270,Z7555,Z3270,Z3270⟩⟩,⟨⟨Z772,Z5043,Z772,Z772⟩,⟨Z1514,Z6127,Z1514,Z1514⟩,⟨(R u52 Z2649 52),Z7056,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3469⟩,⟨⟨(R u91 Z971 91),Z5403,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,Z6470,Z1652,Z1652⟩,⟨(R u52 Z2871 52),(R (R Z7196 u10 10) u74 74),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4770 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1181,(R Z5714 u36 36),Z1181,Z1181⟩,⟨Z2222,Z6803,Z2222,Z2222⟩,⟨(R u121 Z3132 121),Z7428,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z673,(R (R (R Z4862 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u91 Z1385 91),Z5871,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2449,Z6947,Z2449,Z2449⟩,⟨Z3298,Z7679,Z3298,Z3298⟩⟩,⟨⟨(R Z803 u8 8),Z5141,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1543,(R (R Z6190 u10 10) u74 74),Z1543,Z1543⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7087,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3547⟩,⟨⟨Z1021,Z5441,Z1021,Z1021⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6622,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2900,(R (R Z7232 u10 10) u74 74),Z2900,Z2900⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32649 ok32649)
