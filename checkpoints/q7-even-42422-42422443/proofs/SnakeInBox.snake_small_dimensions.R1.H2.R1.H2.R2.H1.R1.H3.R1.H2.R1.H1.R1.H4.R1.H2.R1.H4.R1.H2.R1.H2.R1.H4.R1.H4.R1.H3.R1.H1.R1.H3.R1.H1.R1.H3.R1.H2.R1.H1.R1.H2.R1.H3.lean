import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 6641602571436743295004) (lf 11342766243) (lf 11342766243)) (node (lf 12953575583) (lf 1071955127001006092) (lf 12953575583) (lf 12953575583)) (node (lf 2023669) (lf 8781343814799604269076) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 1116999920441557020) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 8412526037910170271784) (lf 59927477723173) (lf 59927477723173)) (node (lf 696403) (lf 103366106218556) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 8191147086930162090010) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 9150539922645040398388) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504023779) (lf 738665108498317320) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 1153018270220419114) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86321998758028) (lf 7895981166252251250712) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004373065261234) (lf 1135043453861691504) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7449976939) (lf 7305604284502109274124) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 9445804925813288452156) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 9150368772665060474908) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197728433) (lf 135800021139482) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007157) (lf 1062930883167993876) (lf 2007157) (lf 2007157))) (node (node (lf 11678236806) (lf 878307491728326696) (lf 11678236806) (lf 11678236806)) (node (lf 1062952877965025420) (lf 8486466136592473571368) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 103367511432038939215151126) (lf 135805524607064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615725) (lf 9445777885523826507802) (lf 8389615725) (lf 8389615725))) (node (node (lf 101715094446217) (lf 1135023667417153620) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 8486529196882861523002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307766132901) (lf 1062924286098227208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162371) (lf 1062971565098647594) (lf 3162371) (lf 3162371))) (node (node (lf 253981) (lf 837753101091291160) (lf 253981) (lf 253981)) (node (lf 35738221977629) (lf 1112479277041090568) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129722662957) (lf 792710503452721164) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326269) (lf 1153051255569743960) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 9298023790048298139676) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 1112516662316040228) (lf 1630279) (lf 1630279)) (node (lf 16980549845) (lf 9445579723841686962196) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 107213927350316) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 9297996777246626889772) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376087579) (lf 630578717441228808) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345131196) (lf 9445525689442251440164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120407194820755) (lf 1135033563021803622) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 9150548936441364922432) (lf 1515577) (lf 1515577)) (node (lf 131407277777063) (lf 891787498916200456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440913) (lf 8781541988576371720240) (lf 3440913) (lf 3440913))) (node (node (lf 55528357437477) (lf 8412679151501408124952) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 1071931486091722760) (lf 139100906021045) (lf 139100906021045)) (node (lf 138554371768492) (lf 7305757406889440149516) (lf 138554371768492) (lf 138554371768492)) (lf 3260743))) (node (node (node (lf 1368199) (lf 107212585173016) (lf 1368199) (lf 1368199)) (node (lf 33538393350187) (lf 1144000075715706908) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925315) (lf 129754385449002) (lf 1925315) (lf 1925315)) (node (lf 70926621122649) (lf 6936714446720102334490) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 99516339658901) (lf 954870335466537012) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995961000) (lf 1035922479812231212) (lf 105564995961000) (lf 105564995961000)) (node (lf 12913288357382577635406) (lf 666607517547266056) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 140204578824415) (lf 1153011673150980132) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4093878299) (lf 9150287705672744402968) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 1026937270790029396) (lf 12953526425) (lf 12953526425)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178789) (lf 8560181066288524214332) (lf 3178789) (lf 3178789))) (node (node (lf 125905692598437) (lf 9372062965723380514840) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 846775145632071692) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70926084202605) (lf 1071933684510818316) (lf 70926084202605) (lf 70926084202605)) (lf 3277149)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 8412490002516081475612) (lf 11745419427) (lf 11745419427)) (node (lf 17114325179) (lf 1112473780288176148) (lf 17114325179) (lf 17114325179)) (node (lf 2007219) (lf 7305649324896429572116) (lf 2007219) (lf 2007219))) (node (node (lf 3020005381) (lf 878300893987373086) (lf 3020005381) (lf 3020005381)) (node (lf 97318390243469) (lf 8412553059507934543912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385237) (lf 1112516663926652988) (lf 5973385237) (lf 5973385237)) (node (lf 17114833147) (lf 7305757414586021543962) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429642899) (lf 1035935129564659776) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 9298185932829023305780) (lf 134702859460773) (lf 134702859460773)) (node (lf 15504007331) (lf 738665111585325064) (lf 15504007331) (lf 15504007331)) (node (lf 14167680481138641338432) (lf 1044938474622779434) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 135799081689100) (lf 1548349) (lf 1548349)) (node (lf 8255266859) (lf 8707556834106585333772) (lf 8255266859) (lf 8255266859)) (node (lf 3391797) (lf 1153030364848652358) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 7084360458003596869660) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231151800) (lf 1112519960179884058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121131061) (lf 7305703368091958116372) (lf 8121131061) (lf 8121131061))) (node (node (lf 401417) (lf 1035935127954047016) (lf 401417) (lf 401417)) (node (lf 61026184060971) (lf 9150611973642008690728) (lf 61026184060971) (lf 61026184060971)) (node (lf 1108003719927611542) (lf 1044957171353976926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658067517) (lf 90165859401764) (lf 8658067517) (lf 8658067517))) (node (node (lf 828746454143238280) (lf 117660831318102) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515671) (lf 9298194943326812946490) (lf 1515671) (lf 1515671)) (node (lf 9003074085041039229092) (lf 792708307113869320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3285391) (lf 1153051255569743914) (lf 3285391) (lf 3285391))) (node (node (lf 237593) (lf 7896071238244798824472) (lf 237593) (lf 237593)) (node (lf 68723839311901) (lf 1112485874110955528) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144620) (lf 999876089398771724) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 9445795937305731367006) (lf 3440961) (lf 3440961)))) (node (node (node (lf 738671712145571973) (lf 3309953) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8560081976655523119240) (lf 954848890426392604) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503909063) (lf 1112519960850972708) (lf 15503909063) (lf 15503909063)) (node (lf 16443416757) (lf 9445624759837960749076) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 9298023798844391161900) (lf 4362477613) (lf 4362477613)) (node (lf 14698569883) (lf 630578720528236552) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609204256956) (lf 8560136017098110894116) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 981886983818403986) (lf 139651063988336) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 9298185939426093072448) (lf 8120639541) (lf 8120639541)) (node (lf 9076843046387410583718) (lf 999873890375893000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227925) (lf 1062946276331159600) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414894044227608610) (lf 9371909843336049639448) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557138605) (lf 806229005090111500) (lf 106115557138605) (lf 106115557138605)) (node (lf 69826572574767) (lf 8707709956493916209164) (lf 69826572574767) (lf 69826572574767)) (lf 3244363))) (node (node (node (lf 1122313) (lf 878288799225069596) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9150395795362336374814) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 846775148047990832) (lf 7449731143) (lf 7449731143)) (node (lf 113643749955258445950943288) (lf 8781388854094412939290) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626117) (lf 107214464221236) (lf 99516339626117) (lf 99516339626117)) (node (lf 417811) (lf 1144008871808729132) (lf 417811) (lf 417811)) (node (lf 17114587355) (lf 8781316786604770230280) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106302) (lf 8707908128071660404772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4093878285) (lf 9297870665461944008728) (lf 4093878285) (lf 4093878285)) (node (lf 16711622809) (lf 9298276022413756923988) (lf 16711622809) (lf 16711622809)) (node (lf 136904835916005) (lf 6936642381429482881036) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326245) (lf 1044938474623008828) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 711654510547943452) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 76971719942156) (lf 1564735) (lf 1564735)) (node (lf 70926084202545) (lf 8781650055176219508748) (lf 70926084202545) (lf 70926084202545)) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 9297933718055750565916) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 98416223518740) (lf 1581121) (lf 1581121)) (node (lf 2023603) (lf 8707601874500905631764) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 107212987826206) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577741) (lf 7822284270745919422504) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295908500) (lf 1153024870713393212) (lf 14295908500) (lf 14295908500)) (node (lf 17114816747) (lf 8781496940485470027802) (lf 17114816747) (lf 17114816747))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1135006070466281524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437)) (node (lf 17249067257) (lf 108857557303338) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 810731503327019032) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311931) (lf 1112466082901360648) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943843) (lf 6493992581253686394892) (lf 16040943843) (lf 16040943843)) (node (lf 3408183) (lf 1044957166320730200) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 9297969746852769595420) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 846775147242684452) (lf 1630403) (lf 1630403)) (node (lf 7852564565) (lf 8707655917696434176020) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 1144021519011135528) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1116985074618597416) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 1071986465699643500) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224768237) (lf 1071946878649974820) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 32437673631771) (lf 1035953271707844708) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 9372080998813587701818) (lf 1466519) (lf 1466519)) (node (lf 1099008067021611172) (lf 9445525674049088651272) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3547567) (lf 8191201142220318539824) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 9298023787849274884120) (lf 1335331) (lf 1335331)) (node (lf 68723570745373) (lf 135798813556744) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127639781) (lf 1152998479011069964) (lf 139104127639781) (lf 139104127639781)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 878297595049787416) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 1026906484464451612) (lf 32438747504683) (lf 32438747504683)) (node (lf 1908873) (lf 103366105989162) (lf 1908873) (lf 1908873)) (node (lf 1040503) (lf 1071938082557329428) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840614172431630340) (lf 1026927929101942830) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583703081) (lf 9298113870836938735660) (lf 7583703081) (lf 7583703081)) (node (lf 191323345469524) (lf 8781280757807751200776) (lf 191323345469524) (lf 191323345469524)) (node (lf 70927023726655) (lf 8560181053094384680996) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1946378253) (lf 6198808653873847435288) (lf 1946378253) (lf 1946378253)) (node (lf 3825541145) (lf 1116998268758130752) (lf 3825541145) (lf 3825541145)) (node (lf 62129454243941) (lf 1152996279988191240) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 8707863098672456384560) (lf 3162395) (lf 3162395))) (node (node (lf 95119098552483) (lf 9298185917435860516888) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472877) (lf 76969236840460) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407411994799) (lf 8191246158425383026700) (lf 131407411994799) (lf 131407411994799)) (lf 3162451))) (node (node (node (lf 9740061028098481635332) (lf 878300893853155356) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 9298023791147809767454) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 135801497911344) (lf 14430150867) (lf 14430150867)) (node (lf 141303956283577) (lf 891797393312661530) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7822230220957885309074) (lf 878307492936286266) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466515) (lf 8412553062806469427246) (lf 1466515) (lf 1466515)) (node (lf 17114587295) (lf 6936669400828223897608) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 9445795905419894161444) (lf 2105473) (lf 2105473))) (node (node (lf 1946329101) (lf 8412471985918548705304) (lf 1946329101) (lf 1946329101)) (node (lf 33539064422427) (lf 9150621006130030886998) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904835915945) (lf 8559955859918876213260) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457321) (lf 8560289152679581302844) (lf 3457321) (lf 3457321))) (node (node (lf 8412490009117514285188) (lf 7822176177757792567324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 999897532962947084) (lf 8523358271) (lf 8523358271)) (node (lf 70926084153393) (lf 9445777877827245113356) (lf 70926084153393) (lf 70926084153393)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 7895990175650529263644) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268288241712) (lf 1112519959777230868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1859795) (lf 891794094777778196) (lf 1859795) (lf 1859795))) (node (node (lf 11745353863) (lf 878296496611885096) (lf 11745353863) (lf 11745353863)) (node (lf 130304812884109) (lf 9150449844055423057960) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 122057803939928) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 1071941381092212762) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 1026937276360065108) (lf 48929945329673) (lf 48929945329673)) (node (lf 516153) (lf 9372080995515052818484) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280612) (lf 891787497708011528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751809) (lf 129749620555818) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 14966579351) (lf 7822257240352062128152) (lf 14966579351) (lf 14966579351)) (node (lf 33539064438813) (lf 1112473779482869768) (lf 33539064438813) (lf 33539064438813)) (node (lf 68726792478821) (lf 8560027917512914272268) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359035) (lf 1062977062656868440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 837755300114546716) (lf 101716168319113) (lf 101716168319113)) (node (lf 21743960068) (lf 98417297260580) (lf 21743960068) (lf 21743960068)) (node (lf 16712114405) (lf 8191201126827155750932) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 954870334929666092) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410598) (lf 6862999537914772619308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248486494232) (lf 1153057310131617900) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 141304224719037) (lf 8191147092427720228900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85232590957988797898440714) (lf 1135032463510175844) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 9150539929242110165056) (lf 1368215) (lf 1368215)) (node (lf 61029808136231) (lf 8560136001704948105224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244301) (lf 891809489148756016) (lf 3244301) (lf 3244301))) (node (node (lf 1017911383462019235) (lf 954846691403137048) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557187741) (lf 1062947927477813256) (lf 106115557187741) (lf 106115557187741)) (node (lf 138554371817700) (lf 8191147079233580695564) (lf 138554371817700) (lf 138554371817700)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1035913683719208988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647179) (lf 16576610346) (lf 647179) (lf 647179)) (node (lf 2089207) (lf 9445777882225291624468) (lf 2089207) (lf 2089207))) (node (node (lf 99516071190675) (lf 1135014320159031342) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 9371909854331165917228) (lf 106114751783081) (lf 106114751783081)) (node (lf 191323345420316) (lf 666607514460258312) (lf 191323345420316) (lf 191323345420316)) (node (lf 141304358985967) (lf 999889283538681892) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537051025429) (lf 7822122132363240767512) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 9372062987713613070400) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243881) (lf 8781695088973470040072) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293467) (lf 9445777897618454413360) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565667) (lf 1116976278525575192) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971869) (lf 792710503654096908) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407344877742) (lf 9445624755439914237964) (lf 131407344877742) (lf 131407344877742)) (lf 3277145))) (node (node (node (lf 10268778629) (lf 963877533110681628) (lf 10268778629) (lf 10268778629)) (node (lf 33538393350157) (lf 8486276985408123666472) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 1062947930162167856) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360888) (lf 1071941381091835930) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838675991) (lf 1035935129162006586) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 7822284277342989189172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2097374) (lf 8559982879317617229832) (lf 2097374) (lf 2097374)) (node (lf 70927023808625) (lf 96762929217578) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 103914386186389) (lf 9371702677753190219800) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1117018059967430756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241449) (lf 6051225687487578062860) (lf 15638241449) (lf 15638241449)) (node (lf 3244331) (lf 8707908141265799938108) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 9150341751067296202780) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 1062926485121556492) (lf 8523341871) (lf 8523341871)) (node (lf 13577380161132188991536) (lf 693635709294297108) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 17114341567) (lf 1112519959240359948) (lf 17114341567) (lf 17114341567)) (node (lf 2056437) (lf 738671705568083988) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 1135014318951071772) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 810740299420041256) (lf 59926403915789) (lf 59926403915789)) (node (lf 729173) (lf 999902483382517820) (lf 729173) (lf 729173)) (node (lf 8523849851) (lf 8560081968405024210970) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 9298113875234985246772) (lf 134702591025317) (lf 134702591025317)) (node (lf 15772459235) (lf 6493992579054663139336) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525313) (lf 891816085010481194) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 103364630364308) (lf 8412490000317058220056) (lf 103364630364308) (lf 103364630364308)) (node (lf 9224227824150620029082) (lf 1144050653250650224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742763) (lf 693631314334793740) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 999907975236354118) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 9297942725255005323292) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197695665) (lf 806241100657721370) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389599349) (lf 1071938082556952596) (lf 8389599349) (lf 8389599349))) (node (node (lf 106505) (lf 954870334661230632) (lf 106505) (lf 106505)) (node (lf 1062952877763625100) (lf 963862686750916648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976631495) (lf 135805658841176) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615677) (lf 9445795899922336022554) (lf 8389615677) (lf 8389615677))) (node (node (lf 828746454143238280) (lf 1144030866671910996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 1026922977138868282) (lf 1515699) (lf 1515699)) (node (lf 134705812644005) (lf 1071931485487185928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3187075) (lf 1071978764487606314) (lf 3187075) (lf 3187075))) (node (node (lf 253977) (lf 9150422813661565763608) (lf 253977) (lf 253977)) (node (lf 68723839311925) (lf 98415417835528) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930605) (lf 846753699786473484) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1153052355081388120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 7896161312436369653788) (lf 128104984289417) (lf 128104984289417)) (node (lf 1468229559387799623) (lf 1062947929356861476) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16980549813) (lf 891794095985967124) (lf 16980549813) (lf 16980549813))) (node (node (lf 29138736029715) (lf 1116999921515298860) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362477615) (lf 8412580083304722071596) (lf 4362477615) (lf 4362477615)) (node (lf 14967070931) (lf 6493884492663606050824) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606975676) (lf 7305757420083579682852) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120409073901723) (lf 1144040762276560998) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 9298122889031309770816) (lf 4362543157) (lf 4362543157)) (node (lf 131407143526599) (lf 8707754990291166740488) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457297) (lf 9445624775231123537968) (lf 3457297) (lf 3457297))) (node (node (lf 55528894308389) (lf 8486466127796380549144) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399599773) (lf 1153057303420731400) (lf 103916399599773) (lf 103916399599773)) (node (lf 1957999) (lf 846753701665669132) (lf 1957999) (lf 1957999)) (lf 3293511))) (node (node (node (lf 1630343) (lf 1116999920173121560) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 9298275991627431346204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925339) (lf 135805524607018) (lf 1925339) (lf 1925339)) (node (lf 70926621024345) (lf 738675007189975066) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 117108525703317) (lf 963877534721294388) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995944616) (lf 9150620983040286703660) (lf 105564995944616) (lf 105564995944616)) (node (lf 12913148743045081579550) (lf 8191020976244990836744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 140204578693311) (lf 8560289139485441769508) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1946329101) (lf 9297861658262689251352) (lf 1946329101) (lf 1946329101)) (node (lf 16711688377) (lf 9150611997831264501844) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 8707755018878469062716) (lf 3227941) (lf 3227941))) (node (node (lf 125906229469349) (lf 9372080980121890029592) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 1112492471449255948) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129856946225) (lf 1152998479011446796) (lf 62129856946225) (lf 62129856946225)) (lf 3293533)))) (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 12819226783) (lf 806234503185203220) (lf 12819226783) (lf 12819226783)) (node (lf 2056439) (lf 738671708655091732) (lf 2056439) (lf 2056439))) (node (node (lf 3020136461) (lf 878307491057238046) (lf 3020136461) (lf 3020136461)) (node (lf 130304007577765) (lf 837761897184313384) (lf 130304007577765) (lf 130304007577765)) (node (lf 958549) (lf 1112518862949941308) (lf 958549) (lf 958549)) (node (lf 16980599019) (lf 846761398247063578) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 107215269527616) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 9371972909123995729972) (lf 134702859460757) (lf 134702859460757)) (node (lf 15772442787) (lf 8191093033839028895752) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 1062952873400696874) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2080595991) (lf 7822230218754297856024) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026805) (lf 630578718045208584) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040960235) (lf 8781343810401557757964) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 8707863110767084290118) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7822230220953321111580) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151792) (lf 1153019921233346586) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8389566565) (lf 792714904183635988) (lf 8389566565) (lf 8389566565))) (node (node (lf 149536802701320) (lf 107213658914856) (lf 149536802701320) (lf 149536802701320)) (node (lf 91277957943850287122169894) (lf 9298185926231953539112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553853078) (lf 1062977067421630568) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566525) (lf 999889283538305060) (lf 8389566525) (lf 8389566525))) (node (node (lf 101165338640520) (lf 1117010368419266646) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023609) (lf 1116994970223247418) (lf 2023609) (lf 2023609)) (node (lf 1062977070778040484) (lf 8191147077034557440008) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293443) (lf 1153052355081388074) (lf 3293443) (lf 3293443))) (node (node (lf 532509) (lf 8412580072309605793816) (lf 532509) (lf 532509)) (node (lf 33538661785629) (lf 846775145363636232) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314407980) (lf 1044912086343565324) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 8781713156148537688168) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 878287699444989976) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 9150539909450900865052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 96760446189610) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298276040562678857908) (lf 999880487445659668) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83417800140907063963435012) (lf 878304193596047406) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 9371810775139363586092) (lf 7583703085) (lf 7583703085)) (node (lf 16846119067) (lf 8190984947447971807240) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 8781496945983028166692) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621714) (lf 1135043458626453624) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 1035933474928508992) (lf 4362543145) (lf 4362543145)) (node (lf 9076870068535266164902) (lf 1044909887320686600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 1071953475720118320) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 8486529178191163850776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138589) (lf 1112473779751305228) (lf 106115557138589) (lf 106115557138589)) (node (lf 69826438291503) (lf 8781496932788888633356) (lf 69826438291503) (lf 69826438291503)) (lf 3260747))) (node (node (node (lf 2751537159) (lf 878294296783290396) (lf 2751537159) (lf 2751537159)) (node (lf 59926403964965) (lf 9297969747952281223198) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 891811144321777712) (lf 7449862223) (lf 7449862223)) (node (lf 113643749955258445950812216) (lf 9445471640749164757018) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136348821) (lf 1116999922052169780) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 9372062976718496792620) (lf 1482931) (lf 1482931)) (node (lf 14967070879) (lf 6051225685288554807304) (lf 14967070879) (lf 14967070879)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237581) (lf 6862945483724127797272) (lf 237581) (lf 237581)) (node (lf 9150449853405299277976) (lf 9372081013107238862932) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893)) (node (lf 3375401) (lf 1062952873400926268) (lf 3375401) (lf 3375401))) (node (node (lf 125906229436549) (lf 6346436651858344083484) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 98415686647820) (lf 4362592315) (lf 4362592315)) (node (lf 70926084186217) (lf 9445732841830971326476) (lf 70926084186217) (lf 70926084186217)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 9371720694350722990108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575921) (lf 135799618863124) (lf 4362575921) (lf 4362575921)) (node (lf 2056419) (lf 8781388850795878055956) (lf 2056419) (lf 2056419))) (node (node (lf 10470137988) (lf 1116999920575774750) (lf 10470137988) (lf 10470137988)) (node (lf 103915460010125) (lf 7896071247040891846696) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154714497172) (lf 1153057306910392380) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816731) (lf 9445579727140221845530) (lf 17114816731) (lf 17114816731))) (node (node (lf 48929945346057) (lf 1144021520621748288) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 1144013269855240244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 59930430971941) (lf 9445471630853560107016) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 1062958370958917674) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10671579287) (lf 9150395792063801491480) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504365) (lf 806225706286743560) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846282987) (lf 7305649320498383061004) (lf 16846282987) (lf 16846282987)) (node (lf 3424567) (lf 1062971565098647640) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 7084387479601361141788) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 1112492473059868708) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 9445525680646158417940) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570256915) (lf 878300894926897196) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 1134999473396514856) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 1112519965682810988) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224768189) (lf 1153011673150603300) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 85231410240267290920763402) (lf 125357412712548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564839) (lf 7896161332227578953792) (lf 1564839) (lf 1564839)) (node (lf 1892455) (lf 7305757404690416893960) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8560136023695180660784) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 7896161310237346398232) (lf 2885984291) (lf 2885984291)) (node (lf 95509714830349899919622172) (lf 1044933528968298504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307900350637) (lf 6936768482219049484300) (lf 130307900350637) (lf 130307900350637)) (lf 3227973))) (node (node (node (lf 4764917767) (lf 878300893584719896) (lf 4764917767) (lf 4764917767)) (node (lf 90067113590792198824411146) (lf 9150611967044938924060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15570878600) (lf 135802302988330) (lf 15570878600) (lf 15570878600)) (node (lf 974951) (lf 1153002877057957908) (lf 974951) (lf 974951))) (node (node (lf 83418980840616371454885892) (lf 1035935128356700206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583834161) (lf 9371900847131911159852) (lf 7583834161) (lf 7583834161)) (node (lf 191321063718940) (lf 9445363544462503018504) (lf 191321063718940) (lf 191321063718940)) (node (lf 115457138711704186634747998) (lf 8707755005684329529380) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4093878299) (lf 6346382606463792283672) (lf 4093878299) (lf 4093878299)) (node (lf 8120639529) (lf 1135012667536048192) (lf 8120639529) (lf 8120639529)) (node (lf 66527500755045) (lf 8707863076682223829000) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195163) (lf 9445732861622180626480) (lf 3195163) (lf 3195163))) (node (node (lf 99517145063587) (lf 9371972893730832941080) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472861) (lf 98415686270988) (lf 139101174472861) (lf 139101174472861)) (node (lf 140203773485231) (lf 8560181039900245147660) (lf 140203773485231) (lf 140203773485231)) (lf 3359063))) (node (node (node (lf 92919001325703) (lf 878304192388087836) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 7084324435803647606824) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 999897535378866224) (lf 14698586323) (lf 14698586323)) (node (lf 136905641238713) (lf 84668301262874) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7822230218758660702340) (lf 954870335869190202) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 122610245099679) (lf 7305604282303086018568) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841401) (lf 9445804912619148918820) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4093878293) (lf 8486258962213521129496) (lf 4093878293) (lf 4093878293)) (node (lf 67624059232299) (lf 1035953266137808996) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257833) (lf 8707529812508821061644) (lf 15638257833) (lf 15638257833)) (node (lf 3522857) (lf 8707863105269526151228) (lf 3522857) (lf 3522857))) (node (node (lf 8412526037914533249156) (lf 8412471988117571960860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 1112511163147206668) (lf 4228341807) (lf 4228341807)) (node (lf 13577380161132323242088) (lf 8781713105571002810380) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 8412499009715336232988) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744829) (lf 806234503587856410) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859763) (lf 81369766379540) (lf 1859763) (lf 1859763))) (node (node (lf 1294470) (lf 878297596123529256) (lf 1294470) (lf 1294470)) (node (lf 846773498580074636) (lf 9298023796645367906344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106587207) (lf 135804584968280) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034554964132026) (lf 1153006175592841242) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5972893705) (lf 1035944475614822484) (lf 5972893705) (lf 5972893705)) (node (lf 466983) (lf 9150449853951027707962) (lf 466983) (lf 466983)) (node (lf 130307766132963) (lf 74772696612872) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249050817) (lf 130849266401322) (lf 17249050817) (lf 17249050817))) (node (node (lf 14966841503) (lf 7896044216647034552344) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860077) (lf 738665109102297096) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930565189677) (lf 8707601870102859120652) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391803) (lf 1071984262045827160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 9297996768450533867548) (lf 128105521160357) (lf 128105521160357)) (node (lf 21744091140) (lf 135800692604964) (lf 21744091140) (lf 21744091140)) (node (lf 16712114389) (lf 8560136008302017871892) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403111059) (lf 963877534184423468) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 8560081973902582349860) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421711769747) (lf 1144039662764933220) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023591) (lf 9298113881832055013440) (lf 2023591) (lf 2023591)) (node (lf 108203214782563847118798886) (lf 8707709954294892953608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 8191246178216592326704) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 1062924286836965384) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307833233580) (lf 8560081960708442816524) (lf 130307833233580) (lf 130307833233580)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 9150620974244193681436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 876635) (lf 135804584968234) (lf 876635) (lf 876635)) (node (lf 2023655) (lf 8781713109969049321492) (lf 2023655) (lf 2023655))) (node (node (lf 99516339626131) (lf 1144021519413788718) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 8486529189186280128556) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911)) (node (lf 141304358985951) (lf 1044925280483475492) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1946378261) (lf 7895909108658213191704) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 9372081002112122585152) (lf 12416622745) (lf 12416622745)) (node (lf 66527500754985) (lf 9445777875628221857800) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326235) (lf 8781713125362212110384) (lf 3326235) (lf 3326235))) (node (node (lf 125906229436579) (lf 1134990677303492632) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905906333) (lf 806241099718197260) (lf 139100905906333) (lf 139100905906333)) (node (lf 139654017663150) (lf 999876089399148556) (lf 139654017663150) (lf 139654017663150)) (lf 3178845))) (node (node (node (lf 11342520453) (lf 1026927927893983260) (lf 11342520453) (lf 11342520453)) (node (lf 59927477755949) (lf 774711502401011752) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 1112518862144634928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 1153006175592464410) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659603) (lf 107214866874426) (lf 5838659603) (lf 5838659603)) (node (lf 93091568007182266614972436) (lf 7896071253637961613364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1859683) (lf 8707556831907562078216) (lf 1859683) (lf 1859683)) (node (lf 70927023808577) (lf 999895880608120874) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 103914386186381) (lf 6641602569237720039448) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 1135032458745348196) (lf 105016045559963) (lf 105016045559963)) (node (lf 16712016041) (lf 693631311247785996) (lf 16712016041) (lf 16712016041)) (node (lf 3260715) (lf 9445777904215524180028) (lf 3260715) (lf 3260715))) (node (node (lf 3154452519) (lf 9297915703657241051164) (lf 3154452519) (lf 3154452519)) (node (lf 8523341855) (lf 1062947927746248716) (lf 8523341855) (lf 8523341855)) (node (lf 1007733) (lf 6493947549655459119124) (lf 1007733) (lf 1007733)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 7084324429206577840156) (lf 11342766215) (lf 11342766215)) (node (lf 12819325103) (lf 1153019920293822476) (lf 12819325103) (lf 12819325103)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 1144021518205829148) (lf 352267) (lf 352267)) (node (lf 59927477723149) (lf 9150395800859894513704) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852466261) (lf 1112511166368432188) (lf 7852466261) (lf 7852466261)) (node (lf 8389615675) (lf 8707655920994969059354) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025301) (lf 1026919678603984948) (lf 134702591025301) (lf 134702591025301)) (node (lf 15369789603) (lf 6936714436824497684488) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089857) (lf 103359999082538) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 103364630364300) (lf 9150359763266782461976) (lf 103364630364300) (lf 103364630364300)) (node (lf 1126003273486450842) (lf 1144052852273938544) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449960491) (lf 8191048000041778364428) (lf 7449960491) (lf 7449960491)) (node (lf 3440943) (lf 1062958370959065158) (lf 3440943) (lf 3440943)))) (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 9371729701549977747484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 869299194305118384) (lf 1112485875318915098) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121131109) (lf 1153002877057581076) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288440841) (lf 963877533915988008) (lf 3288440841) (lf 3288440841)) (node (lf 8707709976289488437388) (lf 8486529186987256873000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553951430) (lf 140749501890648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067565) (lf 792723697592254500) (lf 8658067565) (lf 8658067565))) (node (node (lf 84122707067016) (lf 1026938375871692886) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564857) (lf 9298185936127558189114) (lf 1564857) (lf 1564857)) (node (lf 134706081079461) (lf 1152996279987814408) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 1062977062656868394) (lf 3227907) (lf 3227907))) (node (node (lf 4362330137) (lf 9297996766251510611992) (lf 4362330137) (lf 4362330137)) (node (lf 35738221912093) (lf 135798813179912) (lf 35738221912093) (lf 35738221912093)) (node (lf 68726792429613) (lf 891789696731267084) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 8707908159957497610334) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 8412670146501176623132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468220762757849094) (lf 1112518861339328548) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547861) (lf 8560181044298291658772) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 1135014320024813612) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703087) (lf 864785693971841068) (lf 7583703087) (lf 7583703087)) (node (lf 16846151899) (lf 6936606350433440595976) (lf 16846151899) (lf 16846151899)) (node (lf 1153060609606910140) (lf 846766895805202468) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 837756402579759250) (lf 136352529055856) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 8486529200181396406336) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 999895880608448560) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 963853890657894424) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 806225706555179020) (lf 139100906021037) (lf 139100906021037)) (node (lf 69826572574823) (lf 8191201122429109239820) (lf 69826572574823) (lf 69826572574823)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 1135014318682636312) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416811) (lf 9372062967922403770396) (lf 59926672416811) (lf 59926672416811)) (node (lf 15705260226) (lf 130853897093162) (lf 15705260226) (lf 15705260226)) (node (lf 70926620893241) (lf 8560027925209495666714) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 99516071190661) (lf 1026927929504596020) (lf 99516071190661) (lf 99516071190661)) (node (lf 434227) (lf 1116987273641852972) (lf 434227) (lf 434227)) (node (lf 12913288357382577569822) (lf 8559955857719852957704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 140203773386943) (lf 8707863092075386617892) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4093878293) (lf 6346391613663047041048) (lf 4093878293) (lf 4093878293)) (node (lf 12416524441) (lf 1135023662652325972) (lf 12416524441) (lf 12416524441)) (node (lf 13282160193960349040680) (lf 666609713483513868) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 9445624781828193304636) (lf 3260709) (lf 3260709))) (node (node (lf 125905424130181) (lf 6420178592157042720796) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298010295745849426076) (lf 891811141905858572) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70926084202601) (lf 8560289126291302236172) (lf 70926084202601) (lf 70926084202601)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3260783) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 774704905331245084) (lf 11745419399) (lf 11745419399)) (node (lf 17114325167) (lf 1112479277846396948) (lf 17114325167) (lf 17114325167)) (node (lf 2023651) (lf 8191093040436098662420) (lf 2023651) (lf 2023651))) (node (node (lf 9887652997285959254020) (lf 1026927928028200990) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511117) (lf 9150422822457658785832) (lf 103915728511117) (lf 103915728511117)) (node (lf 696341) (lf 1071960077420576828) (lf 696341) (lf 696341)) (node (lf 16980599003) (lf 8560136011600552755226) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 134702322458773) (lf 9150620987438333214772) (lf 134702322458773) (lf 134702322458773)) (node (lf 8634112179769926238370) (lf 8560027915313891016712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067261) (lf 1071960072789655594) (lf 17249067261) (lf 17249067261))) (node (node (lf 4228112411) (lf 8412526029114077249560) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026797) (lf 806221308240166920) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906726115) (lf 9445426597056309575692) (lf 15906726115) (lf 15906726115)) (node (lf 3473717) (lf 8707908146763358076998) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 810733702350274588) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231119024) (lf 98417296883748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389566549) (lf 8191147083631627206676) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 1116999921246863400) (lf 1204243) (lf 1204243)) (node (lf 11142328850567662002214) (lf 1035920280788975656) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 66526426882133) (lf 1112518865902731368) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389500989) (lf 1044925280483098660) (lf 8389500989) (lf 8389500989))) (node (node (lf 101165338624136) (lf 1135024766928781398) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 1135009369001164858) (lf 1564851) (lf 1564851)) (node (lf 1099005867797004452) (lf 8707655911099364409352) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3318163) (lf 7305757426680649449520) (lf 3318163) (lf 3318163))) (node (node (lf 532505) (lf 864774698855563288) (lf 532505) (lf 532505)) (node (lf 68723570810925) (lf 1112492471180820488) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788191944845590572) (lf 1062926485121482764) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 9445795942803289505896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 878294296514854936) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034123400) (lf 9298113862040845713436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1908935) (lf 98418102239274) (lf 1908935) (lf 1908935)) (node (lf 2023543) (lf 1044916484390453268) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 878307492130979886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 7896161321232462676012) (lf 4362477609) (lf 4362477609)) (node (lf 1126021967331868826) (lf 8559919828922833928200) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70927023825007) (lf 9445579732637779984420) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1286173) (lf 1144050657881211000) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 9150620994035402981440) (lf 4362543129) (lf 4362543129)) (node (lf 9076870067985174806694) (lf 1062924286098604040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326229) (lf 1153018270220746800) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414894044026257412) (lf 1026904285441196056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472885) (lf 806234502648332300) (lf 139101174472885) (lf 139101174472885)) (node (lf 110620845065368920025317422) (lf 9445579719443640451084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293515))) (node (node (node (lf 2751537157) (lf 878296495806578716) (lf 2751537157) (lf 2751537157)) (node (lf 33538124898317) (lf 9150422816960100646942) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 1112497971423395888) (lf 5839167571) (lf 5839167571)) (node (lf 113643491687329514818043960) (lf 792718200034115610) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641530511650192507012) (lf 1135014320561684532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 9372080991117006307372) (lf 1532083) (lf 1532083)) (node (lf 17114587351) (lf 693629112224530440) (lf 17114587351) (lf 17114587351)) (node (lf 9445881518900173848766) (lf 9445777891021384646692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 499741) (lf 7084306412609045069848) (lf 499741) (lf 499741)) (node (lf 1531963) (lf 9150611998930776129622) (lf 1531963) (lf 1531963)) (node (lf 128108608659625) (lf 666609716570521612) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408169) (lf 1071960072789884988) (lf 3408169) (lf 3408169))) (node (node (lf 6641602578041397330052) (lf 6420223628153316507676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 76973800620044) (lf 4362592303) (lf 4362592303)) (node (lf 62129722695729) (lf 8707908114877520871436) (lf 62129722695729) (lf 62129722695729)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 8657575997) (lf 999897533499818004) (lf 8657575997) (lf 8657575997)) (node (lf 2056403) (lf 9445471637450629873684) (lf 2056403) (lf 2056403))) (node (node (lf 11543879812) (lf 1135014319085289502) (lf 11543879812) (lf 11543879812)) (node (lf 130304812884133) (lf 8412580081105698816040) (lf 130304812884133) (lf 130304812884133)) (node (lf 134154714497172) (lf 135802974306374) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816699) (lf 1044919782925336602) (lf 17114816699) (lf 17114816699))) (node (node (lf 1677893641) (lf 963886881576763476) (lf 1677893641) (lf 1677893641)) (node (lf 9002839869819446395028) (lf 9298276004821570879540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7047258149) (lf 792708304429465608) (lf 7047258149) (lf 7047258149)) (node (lf 17249067201) (lf 122052099637290) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095707) (lf 9297969744653746339864) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 1112470480947937288) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126030764565946594) (lf 738667310608580620) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3473719) (lf 1071978764487606360) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 97318121808009) (lf 7822257242551085383708) (lf 97318121808009) (lf 97318121808009)) (node (lf 1859779) (lf 891811143516471332) (lf 1859779) (lf 1859779)) (node (lf 7852433461) (lf 7305757411287486660628) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1144006672785473576) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486510676) (lf 1153051258992459884) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139105067180221) (lf 6936768495413189017636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85232590831888008332066826) (lf 1117018065000661092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 8412670166292385923136) (lf 1564823) (lf 1564823)) (node (lf 61029942616135) (lf 846751502642413576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 8707709976285125509168) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 8412670144302153367576) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 1112516660436992008) (lf 106115557187765) (lf 106115557187765)) (node (lf 139104127639725) (lf 7305703363693911605260) (lf 139104127639725) (lf 139104127639725)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 878304192119652376) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 9298185919634883772444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 745551) (lf 135802974158890) (lf 745551) (lf 745551)) (node (lf 974935) (lf 8707863083279293595668) (lf 974935) (lf 974935))) (node (node (lf 83418980840616371656237060) (lf 107214061568046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526761) (lf 963864885774172204) (lf 97318524526761) (lf 97318524526761)) (node (lf 191323345469468) (lf 5682263782215928414216) (lf 191323345469468) (lf 191323345469468)) (node (lf 115457138711704186634747966) (lf 8781541981979301953572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 237595) (lf 6641530511643681980440) (lf 237595) (lf 237595)) (node (lf 8120639513) (lf 1144019866925006912) (lf 8120639513) (lf 8120639513)) (node (lf 57731273498665) (lf 8781650052977196253192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244315) (lf 8707908134668730171440) (lf 3244315) (lf 3244315))) (node (node (lf 125905424130211) (lf 1035911484695953432) (lf 125905424130211) (lf 125905424130211)) (node (lf 103915996946589) (lf 76973800243212) (lf 103915996946589) (lf 103915996946589)) (node (lf 140203773452463) (lf 8707754992490189996044) (lf 140203773452463) (lf 140203773452463)) (lf 3211609))) (node (node (node (lf 10268778631) (lf 878307490923020316) (lf 10268778631) (lf 10268778631)) (node (lf 26941055082509) (lf 7822194198753371848744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 1044933531652653104) (lf 14698602707) (lf 14698602707)) (node (lf 141303956185273) (lf 1044919782924959770) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7822230220957683957892) (lf 963877535123947578) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 837768494254080052) (lf 33538661720085) (lf 33538661720085)) (node (lf 1144036915530088606) (lf 693629115311538184) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841393) (lf 846773490995822634) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 4093878285) (lf 756688307798474776) (lf 4093878285) (lf 4093878285)) (node (lf 34638576050203) (lf 9150621013826612281444) (lf 34638576050203) (lf 34638576050203)) (node (lf 16712016101) (lf 8781316788803793485836) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 8781650081564498575420) (lf 3162411) (lf 3162411))) (node (node (lf 8412526040113556504708) (lf 8486258964412544385052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 1044933529236733964) (lf 4228341791) (lf 4228341791)) (node (lf 111225898279995991999184944) (lf 9445795892225754628108) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 8486285986010308657180) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 1112479278249050138) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728691) (lf 999880487445282836) (lf 1728691) (lf 1728691))) (node (node (lf 1425542) (lf 878300894658461736) (lf 1425542) (lf 1425542)) (node (lf 1062952877965025444) (lf 8412670153098246389800) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232775721031) (lf 135805256138840) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 8707863086577828479002) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 116561319690324) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516135) (lf 9298023806540972556346) (lf 516135) (lf 516135)) (node (lf 130307497681061) (lf 999873890375516168) (lf 130307497681061) (lf 130307497681061)) (node (lf 17249018049) (lf 140746079010858) (lf 17249018049) (lf 17249018049))) (node (node (lf 999903581552459926) (lf 8412553050711841521688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860061) (lf 806234502379896840) (lf 68723570860061) (lf 68723570860061)) (node (lf 68726792478765) (lf 8781388846397831544844) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178813) (lf 1153049056546455640) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 7822284264148849655836) (lf 128104447385737) (lf 128104447385737)) (node (lf 178127595274244) (lf 1112511164757819428) (lf 178127595274244) (lf 178127595274244)) (node (lf 16712114357) (lf 8707709960891962720276) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 1026927928967725100) (lf 14161240211) (lf 14161240211)) (node (lf 3288719405) (lf 9297969755648862617644) (lf 3288719405) (lf 3288719405)) (node (lf 778331) (lf 5682227753418909384712) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 8707655926492527198244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102815008792731) (lf 126456924340326) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 9371900858127027437632) (lf 2023575) (lf 2023575)) (node (lf 131407277777123) (lf 8781496930589865377800) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293453) (lf 8560181059691454447664) (lf 3293453) (lf 3293453))) (node (node (lf 29139809902627) (lf 9298113859841822457880) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 1112518859460280328) (lf 103916399665325) (lf 103916399665325)) (node (lf 138554371817644) (lf 8707655913298387664908) (lf 138554371817644) (lf 138554371817644)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 1026927927625547800) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 1116978477548830748) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972554) (lf 127555362160682) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2023639) (lf 9445795896623801139220) (lf 2023639) (lf 2023639))) (node (node (lf 117110136283283) (lf 878304193998700596) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409704) (lf 1026915280557473836) (lf 97318457409704) (lf 97318457409704)) (node (lf 69825364418639) (lf 6936642379230459625480) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 1062939679261392932) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33537051025421) (lf 8412417942723020161048) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 8412679184486756958292) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642341) (lf 8781713103371979554824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211553) (lf 9445795912016963928112) (lf 3211553) (lf 3211553))) (node (node (lf 99517413531813) (lf 1143997876692451352) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 792710508217499660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139654017630382) (lf 1044912086343942156) (lf 139654017630382) (lf 139654017630382)) (lf 3195229))) (node (node (node (lf 11342651529) (lf 1035935127148740636) (lf 11342651529) (lf 11342651529)) (node (lf 59926672416781) (lf 8412499016312405999656) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 1071955129416925232) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 6936768489915630878746) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838725143) (lf 1116999922454822970) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 864790092018352180) (lf 103916265447589) (lf 103916265447589)) (node (lf 6913040483) (lf 8781343808202534502408) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743041) (lf 1044931877552914474) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 103914386137229) (lf 7084324427007554584600) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393243) (lf 9298276031209849946212) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117020816129425576) (lf 6493947545257412608012) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309867) (lf 8781713131959281877052) (lf 3309867) (lf 3309867))) (node (node (lf 6912548903) (lf 9371702679952213475356) (lf 6912548903) (lf 6912548903)) (node (lf 12953575611) (lf 1062926485860220940) (lf 12953575611) (lf 12953575611)) (node (lf 958563) (lf 6936669407425293664276) (lf 958563) (lf 958563)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 7822194192156302082076) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 1153057303689166860) (lf 12819325087) (lf 12819325087)) (node (lf 2007251) (lf 6936714443421567451156) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 878294296917508126) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 9297969753449839362088) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973385237) (lf 1044938479656304700) (lf 5973385237) (lf 5973385237)) (node (lf 8523833403) (lf 9445525683944693301274) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546515) (lf 1026927930309902400) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 9150611980239078457396) (lf 103915996881045) (lf 103915996881045)) (node (lf 15772475619) (lf 7305649318299359805448) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421401664) (lf 999902477677985834) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 103364630315148) (lf 9371720692151699734552) (lf 103364630315148) (lf 103364630315148)) (node (lf 1126004372998078618) (lf 9372081032898448162936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181459499) (lf 8559982881516640485388) (lf 7181459499) (lf 7181459499)) (node (lf 3375413) (lf 1071965570348023878) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 6862999529118679597084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602264933595545776) (lf 98416626171930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131093) (lf 6936768486617095995412) (lf 8121131093) (lf 8121131093))) (node (node (lf 401421) (lf 1026927928699289640) (lf 401421) (lf 401421)) (node (lf 1433647) (lf 1026913081534218280) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 140754065293400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889492541) (lf 891802890870800420) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101165338640532) (lf 1035945575126450262) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515687) (lf 9371972912422530613306) (lf 1515687) (lf 1515687)) (node (lf 1099008067021611234) (lf 6936768480020026228744) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3252619) (lf 1153049056546455594) (lf 3252619) (lf 3252619))) (node (node (lf 532511) (lf 7822284261949826400280) (lf 532511) (lf 532511)) (node (lf 68723839311917) (lf 806241099449761800) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429788193594314408036) (lf 76971719868428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 8781713150650979549278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 8486457122796149047324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229558850871302) (lf 1071955128611618852) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16443547829) (lf 8707754996888236507156) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 1144021519279570988) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 9150449846254446313516) (lf 3288703017) (lf 3288703017)) (node (lf 14967070875) (lf 7305541231908302716936) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054703804) (lf 8191201135623248773156) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 981871590655615122) (lf 138551552344176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 1026926275673751616) (lf 3825639449) (lf 3825639449)) (node (lf 9076870068535266394278) (lf 9445624753240890982408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195157) (lf 1044931877553242160) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 9298122867041077215256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021021) (lf 1112470481216372748) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129856897071) (lf 8560136003903971360780) (lf 62129856897071) (lf 62129856897071)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 9372080982320913285148) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 135805658841130) (lf 6375989319) (lf 6375989319)) (node (lf 113643749955258445950943320) (lf 8707601877799440515098) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117110136316053) (lf 1035935128759353396) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 1135001672419770412) (lf 483379) (lf 483379)) (node (lf 14967070935) (lf 8707529810309797806088) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106334) (lf 8781650068370359042084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237589) (lf 7822131139562495524888) (lf 237589) (lf 237589)) (node (lf 16711622825) (lf 1144030862041284692) (lf 16711622825) (lf 16711622825)) (node (lf 13282196226605860028456) (lf 6493920523659648335884) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309861) (lf 999902477678215228) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 8412426952121298173980) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 1112497969007476748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856913457) (lf 8707863078881247084556) (lf 62129856913457) (lf 62129856913457)) (lf 3162463)))) (node (node (node (node (lf 9518673074317735018500) (lf 3285391) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15503581351) (lf 9150359765465805717532) (lf 15503581351) (lf 15503581351)) (node (lf 17114325151) (lf 806241100255068180) (lf 17114325151) (lf 17114325151)) (node (lf 2023635) (lf 8560027921910960783380) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1035935127282958366) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812916909) (lf 9297996775047603634216) (lf 130304812916909) (lf 130304812916909)) (node (lf 16376307922) (lf 1112519962461585468) (lf 16376307922) (lf 16376307922)) (node (lf 16980598971) (lf 8707709964190497603610) (lf 16980598971) (lf 16980598971))) (node (node (lf 7895918115861830975622) (lf 1135012667535654923) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 1116991671688364084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 1153024867290284074) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6375596059) (lf 8486313005409049673752) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026781) (lf 630578722608611336) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 738667307521572876) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 9445795924111591833670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73733) (lf 3506553) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 9150395794262824747036) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 806241101328810020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8389566517) (lf 8560081965106489327636) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 1135014319756378152) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 9150620980841263448104) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1112519965414375528) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 1062939679261016100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 1144031966183538774) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9298276008120105762874) (lf 1466535) (lf 1466535)) (node (lf 1099008066820260004) (lf 8781442887394336833544) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3514795) (lf 846773492874969136) (lf 3514795) (lf 3514795))) (node (node (lf 1297071879068287000) (lf 9150449835259330035736) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 68723570810909) (lf 98415418212360) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314358828) (lf 1071933684510441484) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 9445804952201567518828) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 878296495538143256) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 9371900838335818137628) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630345) (lf 96765009592362) (lf 1630345) (lf 1630345)) (node (lf 991351) (lf 1062930883168370708) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371656237074) (lf 963877534318641198) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446953) (lf 9150539918246993887276) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389353501) (lf 8707493781512778776584) (lf 8389353501) (lf 8389353501)) (node (lf 70927023726687) (lf 891802892078989348) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1946378261) (lf 1144052856904466556) (lf 1946378261) (lf 1946378261)) (node (lf 8120705081) (lf 9298194946625347829824) (lf 8120705081) (lf 8120705081)) (node (lf 1908841) (lf 1071931485487562760) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 8560289146082511536176) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414894044227608580) (lf 9150611964845915668504) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557073053) (lf 1112479277309526028) (lf 106115557073053) (lf 106115557073053)) (node (lf 110621361578709332567638062) (lf 891789697939456012) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342667))) (node (node (node (lf 2751668233) (lf 878297595318222876) (lf 2751668233) (lf 2751668233)) (node (lf 59927477723179) (lf 9297996769550045495326) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470404365078758055954) (lf 98418102566960) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303956283625) (lf 846761396367867930) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7822122132367603810436) (lf 1144021519816441908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 9150395804158429397038) (lf 1466531) (lf 1466531)) (node (lf 14967038111) (lf 6493947543058389352456) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 8781713118765142343716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33537050976269) (lf 7822176175558769311768) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399019) (lf 1035945569556414550) (lf 34638710399019) (lf 34638710399019)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103)) (node (lf 3424553) (lf 1153024867290513468) (lf 3424553) (lf 3424553))) (node (node (lf 8412526040113757855906) (lf 7084306414808068325404) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 135799081992204) (lf 4362592287) (lf 4362592287)) (node (lf 70926084186161) (lf 8781695091172493295628) (lf 70926084186161) (lf 70926084186161)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 7822203199355556839452) (lf 26940786647049) (lf 26940786647049)) (node (lf 8657575985) (lf 1062947928283119636) (lf 8657575985) (lf 8657575985)) (node (lf 2056371) (lf 846758097832984596) (lf 2056371) (lf 2056371))) (node (node (lf 11544002701) (lf 1144021518340046878) (lf 11544002701) (lf 11544002701)) (node (lf 130303739076749) (lf 864783494948585512) (lf 130303739076749) (lf 130303739076749)) (node (lf 16376307860) (lf 1062958375723958342) (lf 16376307860) (lf 16376307860)) (node (lf 16846250171) (lf 1062934181703254042) (lf 16846250171) (lf 16846250171))) (node (node (lf 5972893717) (lf 1026937269984591883) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 9372062981116543303732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7315693605) (lf 846751500763217928) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 127550328864810) (lf 17249050873) (lf 17249050873))) (node (node (lf 14966579355) (lf 9371756720948718764056) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860085) (lf 806229004821676040) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 8191093036038052151308) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 1153043558988234840) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 8412553052910864777244) (lf 128104984289445) (lf 128104984289445)) (node (lf 21744091220) (lf 1112497970618089508) (lf 21744091220) (lf 21744091220)) (node (lf 16980582645) (lf 846758099712180244) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 878307491996762156) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9298275998224501112872) (lf 16040583343) (lf 16040583343)) (node (lf 1549287205854937112) (lf 1153051255569834092) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 141304224719085) (lf 792723700276658212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957989897477251082) (lf 1135032458745249803) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 954868681635692608) (lf 2023615) (lf 2023615)) (node (lf 61029808365639) (lf 8191201120230085984264) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178765) (lf 9445579739234849751088) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 8486457120597125791768) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 1062924286098300936) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104127590573) (lf 792710506137124876) (lf 139104127590573) (lf 139104127590573)) (lf 3293509))) (node (node (node (lf 1122439) (lf 878307490654584856) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9371972895929856196636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876623) (lf 12013207594) (lf 876623) (lf 876623)) (node (lf 2040055) (lf 8781695095570539806740) (lf 2040055) (lf 2040055))) (node (node (lf 86321931657363) (lf 1116999921649516590) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 9150548925446248644652) (lf 106114751783085) (lf 106114751783085)) (node (lf 1567320846086340636) (lf 6051198663690790535176) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 115457138711704186634616894) (lf 9445624768634053771300) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 7084252369413516525592) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 9298276011418640646208) (lf 12953526453) (lf 12953526453)) (node (lf 66528037642343) (lf 8707908112678497615880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277083) (lf 8781695110963702595632) (lf 3277083) (lf 3277083))) (node (node (lf 99517413499043) (lf 9150620972045170425880) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 135799081615372) (lf 139100905971885) (lf 139100905971885)) (node (lf 139654017663206) (lf 8781541968785162420236) (lf 139654017663206) (lf 139654017663206)) (lf 3227993))) (node (node (node (lf 11342520455) (lf 954870333855924252) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416805) (lf 8412490009113151242280) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 1112516663121346608) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284712) (lf 1062934181702877210) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7822230220957885309060) (lf 1026927929907249210) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 9297996781644673400884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2105567) (lf 8191047997842755108872) (lf 2105567) (lf 2105567)) (node (lf 70927023841345) (lf 891809487940616234) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86322065875085) (lf 9297915701458217795608) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 9298194966416557129828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904835899561) (lf 9445399575458545303564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195179) (lf 9445732868219250393148) (lf 3195179) (lf 3195179))) (node (node (lf 8412526040113757855876) (lf 756690506821730332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1112516660705427468) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161132323209264) (lf 9445804899425009385484) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 783712104586002460) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 98416625795098) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224480056518695862450) (lf 1044916484390076436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1425566) (lf 878304193193394216) (lf 1425566) (lf 1425566)) (node (lf 1062946280693858444) (lf 954855487496159272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 129754385449048) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926889607277) (lf 8707908122574102265882) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 84122774184073) (lf 1117009268907638868) (lf 84122774184073) (lf 84122774184073)) (node (lf 319511) (lf 9298113878533520130106) (lf 319511) (lf 319511)) (node (lf 134706081112293) (lf 1044909887320309768) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564759124410560) (lf 1044957166320730154) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 2080612377) (lf 8486340027006813945880) (lf 2080612377) (lf 2080612377)) (node (lf 35738221977645) (lf 738665113665699848) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930661) (lf 9445471633052583362572) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309885) (lf 1071986461069115480) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 864776897878818844) (lf 101716705222793) (lf 101716705222793)) (node (lf 178127595274244) (lf 1044933530847346724) (lf 178127595274244) (lf 178127595274244)) (node (lf 16980549861) (lf 8781496937186935144468) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1035935128222482476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 7084387488397454164012) (lf 3288719401) (lf 3288719401)) (node (lf 745499) (lf 6051162634893771505672) (lf 745499) (lf 745499)) (node (lf 1153060609606975724) (lf 8781442902787499622436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120407194837147) (lf 1117019164512288870) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361316282518) (lf 8412679173491640680512) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 128108608643239) (lf 9445579717244617195528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326221) (lf 8707755012281399296048) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 9371900836136794882072) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 1071931485487259656) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135037413930598572) (lf 9445525676248111906828) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227975))) (node (node (node (lf 1237127) (lf 1035935126880305176) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1134992876326748188) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794243) (lf 135805256138794) (lf 1794243) (lf 1794243)) (node (lf 2039929) (lf 9445804903823055896596) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 878307492533633076) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995961004) (lf 9298185928430976794668) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418591) (lf 7305577260705321746440) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 1071946878650351652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1946378253) (lf 702645112269930520) (lf 1946378253) (lf 1946378253)) (node (lf 12953526441) (lf 8486529211176512684116) (lf 12953526441) (lf 12953526441)) (node (lf 62129454227497) (lf 9445795890026731372552) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277089) (lf 891816086218522684) (lf 3277089) (lf 3277089))) (node (node (lf 95119098552453) (lf 9298275989428408090648) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697964) (lf 1112485874379390988) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129856946281) (lf 1062926485121859596) (lf 62129856946281) (lf 62129856946281)) (lf 3244381))) (node (node (node (lf 756688309476966532) (lf 107212853608476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124849165) (lf 7084360464600666636328) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973385299) (lf 1112519961656279088) (lf 5973385299) (lf 5973385299)) (node (lf 1153058410315186360) (lf 792718202718519322) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447573) (lf 9298023803242437673012) (lf 103916265447573) (lf 103916265447573)) (node (lf 7181492323) (lf 9445426594857286320136) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590897) (lf 1062946276330831914) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 846763051944411276) (lf 7822194189957278826520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844221082) (lf 1117019159479058534) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1925227) (lf 6936669403027247153164) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 9445795918614033694780) (lf 3326251) (lf 3326251))) (node (node (lf 6912598055) (lf 6420241642551826022428) (lf 6912598055) (lf 6912598055)) (node (lf 12953575599) (lf 1112518859728715788) (lf 12953575599) (lf 12953575599)) (node (lf 111830139851395718072385586) (lf 693635712381304852) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p33100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd421647b1906a1ec27efc57b1fbd41d639f87a30f711e2e415878aa0e7031c17c4799907e1e62838c2070a9141be28d861ea0db413417c506b8cae15dc33c5069880210b2827c64f0692413a833c6150d85419620685d88fa7193c31384a10cda41743e950638c860c52830c1751c750be617282f88e5f196434486e6823b1cbc08e505f85d60f341ab86430625417641f8824a0ab0d4c3279054a0b7414c1124771902e1dc282cc1551af5415e3d48829905620a2417c63f0d851cbe397882e862f0bac18b5055844a19b4829c771102e20b2828c3530c9e0b9431481bf209f19b417b904d8f12209a3d5c15f1bf91cc639887aaa097195c31c9049064e19e240dc6570c7a0d7433c47338e66206c2ff50498a021522823c7a70f1320ec3c450458d2a1baa3c7c7330f1e0c823b7c82b0edd1fde41f87f6902b205c40a50438c2e0cfa820c6890c3d1d3e32383148e5f1cbc3a7503f85da196434a861e86230bac188431585d60c5281ed03b1dfe0a0c6d0503b84d209ac6de5039850a3bd21bbc2e706ed40de75e8d9104e23a9281ac2710b0616aa819c83f0fa540c634486e8842706d4109502f8f6a1d2e407874a8d930bb41c0860b067d0c3e175830e8d8b1b2430186c4a05b0bb4347838494ff0d3c1a48a7ea05719740828471094d40a632b86391fb9409e31f86c70c2614a2812c2ed06fd408e32b90229f1326b44d5859f13612a4632086c68a63195c7c4452b8cb6082c2848546885f2a6454984ad152104b629586050a6104960968329024910ae21783250855408e1b3863b0cf940861b2812b0672092a80fc3250666092a5c0cb5117021bdc5c1501d8c8a149a80dc71508061baa80cc3650499405e07190158086024a809c3610255402e211841d067d1ff680885110acb1edc2b2872d8e5a1ff27ffc2971ffb011404a480190021ece41187b28fab0d8c33f47938f6220d43ea4785855a0c843c2882b0f253f7e1b3867e892f14442f58b78892312443038496849f180c30a848e84930924193824e9fbb0d9c33e4fd581ce124a7d1c3690cfd3e261b4867c8efb27844e484ad137d1c9e31c86768e4717b480741d583aa3e847ea8ffd1f4616043918d510efa3e2422690131f3a1ecc2ef87271002403a12ac08504a91df67fe8fa308d207547d085811faa06c400d8f1d010a3f7412a877d0e5a1f3422e8fdf01351eee41987748e4707547d08ffd1f4616047ea8451089e3e747c485df0a6a11a4288900f0ffe200439187270f761ecc223800108753ff60ea8fa11faa06c478e80850b063ff47ff82a704aa1dd439187af0ffe402c6a8901501523d3280ac2b31ffd404e0ea8fa1089a3e74808c511005e10ea805c1d51f423f542288f9d0a22403c21d85ed006a3d348058de2a01f14442d4500d86ae10a2805c01520130a2404a50078e76401640787e09ffb3c747fe8ca5037208247ff50038a2e10ea7ffc01b01393ff60ea8fa10b0602147ea81b1036e16442848ee11ffa1c8c3ba8255054e17627fec1d51f421ebc7f0c517007610ea7cbc63f0c3d1ca6396877c83ab1ca40ea8f969fb3162c2324f978046006c65284650a1606e4104809c8e531ca46f18fd908c60754770803b036232947cb85b90b7a143c282829108763d3478e81b90f5e021410582090e4617643ba8ff31f453e5e3948de303aa00547cb85b701293e5e34684631dc232942dd829105323d3478e86c30c0a18dc0dc820b040208242be85d91f3a3e8c28a8219055229f2394c46303aa3b8401d801f002a02047f0869d1f2e1f7c3f087270e521ecc39d843b0872143c23e848d1ca616ec12e808d029a05d407a83d71edd3f860ea8ee108c63ff4040803b0b72143c7f0843a9ffb09742de4ff7807610ec0e68fe38f6e1d9e3f787669f2f12ec0b584d483ab008c7fb8de3006a3f8c14581d50b7616f428781db0d3a10ec3d987270fbe119425d801f002a134426a847d091a053407a8e5283ab3f8c1458ff71bc600d478e81b5036e06c4011801b194a329c231857f0b1e162c7ee8fff1ede400c11b81d5046a3f042e084530d3a3ff435e844b0c3e128c21c8f970f6612f441187df09a1400e00d82dd05c60ffc20f84f9067e40060cc809a9fff021413682550eea1c8c39b816901193ff623e828b036e008c00f8015194a329c35e861f091a11ec729830703ee03cc11a8233020a04aa7fdc40b067d3f8e7fb8fe31bc53fe62c585ba9fef00547fb4777906a1dda7fbc29701293fd626384649fe7161415482549fe318dc33d4fef8076086428a81ca9fc31ecc39387391fc13fb61b0842c9fd720ec40e4fe990661eea7f3c5830b513f961908787107e1e3a7f1c0a71e993f860b5808c9fbf12f425f8f97032e3a6a7eec01b1fb70a9c04e4fd1881e1a247e84fd984ba005404a4fd790661d427eac25d002a3f5404a8de29fab09c478e4fd3900a1fbc39e476390461d8a250c46d09413f4632c84f10e1a1baa7e7c0d701be00927e6c65b040e0cfa7e5c6310b423efa7e4c1d503ca00927e3c361024d3f1632c85d51f87083c2a64aaf9f862dfc2af8aae9f8715442aa8ab09f83081c2a34fbf8aa213f428c4fbd86860b940e2839f05ed3eee08284a69f730904118833e9f6f01942254fb586860e2c20c4fb389fa14ea0efc1d103be0092333c64f0ccd3ec61a1834d1325) (ReplayFast.packedGroup 6 0x453c8ac515b86b20c428acc4690a6a110a8abd075087545562c6861ea2a703b4077864906214546323831681a3007c05681ed05e603428a7c7bf0fbd453624e8444a29716143e251498f8a1fa28a3c619094d44862349120a28b0d7433d40f7817211ea078c0f7002603c28a1c4c90c3d45063fc87d90a3144fe11b82dca27b10143d1513b891a03323bbc4890871002e2e6880910161ddc3df87f50016111a89cc48d087144de34486eea26b102434a86eea0df147c83751338a02151a3e4c5190fe61f22898c05f067d44be23884a6a25b00f404a512b8eae1172894c4bf0271449e25e84d2a243145489051259fd21eba891c5150875448621d85350f5e3fa4223511f8a4216ea88ec4e322371fb43e05111a222445a88cc517036616b48518254a20b00e48825117815e056c09a5115867e444e083810b004916be35285ef0b5d1676322852e8b37123401c859d0b36135c3f09094a22342f484a510f83660952886c6190a5d017602e8024a2171a942f785aaa213440c12a51078fb6134a882c5a910024252881c77f0f9d4406377871ea1ff1e6c3d350fd8af61c7a87dc4bd0f9d43e62418438a15b06d4012403182e200c40465095891a10fa845c8110b99421e25f872aa09f12fc0578138a07714d42234ff3888e1f0e2e688110f853f56020823500fd3ed605b81469f670acc04e48499f720b8241fc2b3013d20ee03180a090730974171422f845e08fc19f483580c6026a419c23705c5208e13d8da2904318a482747d3895a1f4a40fc6532115207612f903a902f19247ea4253810a094a12cc08504b1203e3298fb28a77194c29d425b810a096a12bc08504ad1fd60428ff289431954250466b8c9e19aa334c64f0cd119b6327866c8daf194436b46d38ca21b4a36ac6510da904ce04181328273020c09c4137810604da09ac08302690bde17282f685f70b9417d47ad87d63ed2046c08101191e8e17690ac8ee71eb43b947a18f461e823bfc7a30efd1da63d187688eb71e8c3ad474d8f461d323e2c8350f891fce40b87f48e87205c3a147ef907620723f3c83b10711f6641d87f28f3720ec3cd4781907e1e023ebc7ef10911e7e3f7879e8fa3203c3ec472590461c923e6c8230fad1efe41187be88df20cc237472b90661caa390c8330e411f2e41987e68bff20842ff47c9903e17fa237c7d108dd11763e5845c8f8f1f2422e47c58f8e11723cac7cd08b91cae3e2845c86431e54190400f8e56003a392c725001d1c86390800ea10b1444017909ea0ff195c83f507187f24212835c65b20e1412e23b9086a0631964818504986ce41aa2b4c569209540a632d9048a037196480d4a7f86a629fa393c6570e4d1f5632b87d49fbb195c7ee444b8862112a7dbc4311f6d1b9e32c86e69f630d3c7d8438785da0e1a1c2c2ed07091bbe32c86ee8dd31964374447b886611ea33ec6570cf919e632b86788cef195c33b46ed8cb21bb205fc2f1017d0c4e17583128a93196c2a44fc38cb63f0a2a6c65b0a99151632d85449f7b18cc7de4fc18cb63f022a3c65b0a8d152e32d854a8a1b10d428641b985de06e27ddc65d1f75129632e84a4894f197425344ab8cba12aa308c611212920362bb90288b9f173c272880d0fdb203c3f650f7846e07c287ac49d08ba11143e388350f7943ce157833e90231fbc408405b8566176202cc05900b60cfa84fc43b100216a239ac7a30e693fae35684d48f230c842ff8feb0f21116622c8455213d07de11d833e83df07dc00a81eea1e3018415a809ca1df18fc36350ed88e61332875c193067d43a61b0835701e5439e39487588f2f0c843d687968ea720d43a950e5803e03ca871c2a103ed437e263819721bd43860b581551afd368e13e82651b451f863f0880f0f69437e8648146a1bb120c7c950db8d261baa85dc6ad0b551dd685d8774a1b3015c01f807ea1af1b7c15b85daa1ab0d84861812287070bb420383829f47195c7d150c586e24312869c0a91abd1d46176838287030bb41c047458ea2033441987449057029c66844a98cba12a23fdc82b0ff5434611c812100fd433e33a871e903b20742ff50c588b2115486250cd808605dc05b80f4a197006c0f850c98032026a863ca71034626c2862c3b3026e3f5c3ce4747906a1d1a861c335084943060809012a17f080c15c474990461d2285ec751217720cc3d750b98f621d7285bc057013942d623285918b26164430f509fa13e0dc43bd8757026d42ce0f98301067d42c630286130d8d42be36e85daa15b1a3c1c050ab886a187a854c3710765429e1b08424a13f116422b909ea14b103415c50a38f761ffa39fc7a30e7d1d7e407875e8fbb20d43ee50a1a00a135284fc37104ad42760b684d4a137015c04d5099816e131c0a350978cba196427a5095865e186c2a345658aca10ea396c72d0f6d1d5e4078756a1271acc35c861ea12316ac847c8050fc5423617882ef00493f4e7e985aaa11707f47d948058fde2012844c3650255421e08484a6a08b196420490448dd7196437550858d06194437a85c90da9420e17580e106b60c4a1bfc2ed06fd1f3e3e7845c86ff101c1bf505d8806109a33dc6570cf53f7e32b8fde8cff195c33f483da0ba20f27f8c6571fe1420682382f8a0ff0da47f8507d8b720a7a1bcc2e702620de283dc2e706f141e641f883ca0ef)) (q (ReplayFast.packedGroup 6 0x19b2943c1c3250b087c90382faa507158482a5281886211924aac2f512a949fe1b08428a4fb0414254527b866a0c9409552798fb2209a8b7c01122dd49de00f81f2a4eb13c420786ec874b0e941d5839915e52ae655c8abb14020e2c5024abb95720e3c1ca8abaa4e749cc79282851e1149ce138826d1ef12afe253844a9573280c55c83a1157d49c660782f5185d49be136827920723bfa774d0391b6609bc6d04ac19dd236d255ed26f15922af41c58ac0a4df49bc55f8397157549be1c883a3157140e61389038a4db03f43e940ff820603fc012526ba0ea02327f1cfe3039d49a639e808ca4cf150c2255265820e0092931cd990a2e37b2930c59f1421497e23185b8a36b18a48da525d9052204a92dc55b14b1496623192558cb619642eb523b808e03b291cc56f0cf948ce2b59028a3d7011c07880ef05d647aa774cdb9093a36da75dc15f097e04d23e2c0850f8934360a680ec8f3f48ec3cf8e0f1dd23aec0548d0d1db646c48dd8e6523563b8a774d2330f3e383c91d92551dd248e4686803d012a3b6c146848722723b243da86ad24af401426c5239a4661e7c707923b0056045491c809501260a340c1917f23763b8a8bfc19722fe494e00e809aa4731e7c707923b0022494c91c5255a4661e7c707923b0522494404a8d0d0022009c91c811524a71ed424691bb0e963b8c04d80cd032e02bc7325251807a469a919cd990102028c6868057013a0acc7568eeb0b0a426c3cf8e0f089e3b4423492328f4705243d18146a49f0a3404b524d8eb21ca412b524b8f961eba7e9cfd30119135e82780d3072e135a922c6ad09ad445e25f9116a327121c89347a18fc2135a3cfc7a11a1a49147719193008648ec9258ee9202a469c04a817d02ee3aec12e8ec91cca3ab420984bf248e0dc409b87590f3e0ecc35484f71dd949261b89248a497464c2cb87a11a1a49147718043188230fc02b91c7013606648cc8095202a05f414e52478312426a3d0d193008648ec04a901504ba05f40bb8ec91cca02a425f8ebb05223ba475686ad06e2491c09b81a7076613543d087e4a48b491476d5249826e491e26a875b0fc949168c9901502ee399491d91cea327310461f8d990146029c6868ebb00ae426c04e840b0566466477581930332113c7328ee31db63b442359192a4871cdc046524188ce464e24e9192a47f10e43f084d2a47748ec0b58d98a47b064c8cc523ba476053480a523b829a383c91d8d9902ca3b2404b8093051a00f475d80a91a1948ee0b18e0ea473010c89c8e0ea46f160c12c523580a21112919d1390f5e1cac84384bd1cca065c771523180ae3eca7eec57b1fb948be1078546a45b1a2480dc4ed203548ae012908d04120cfa7fdc6170c16083c7fd52298d161a34232522786d204aa912c3f90da9488e008801b03e94886314866ca43f1a1c83d521d879610a290dc0630139486634186d487b30f648414383827a0e0a90bc58b0b79485634486eaa42712f426a46dd8dba1772908c40f0ddd483e23d9154a41b1cac905c7ff0b5540260229008a413162c2dc52078ee21e328d6d1ad1f69480e10f92030a311e8e20387a2a40b118c2dd52038fb21db2900c05f201547fe3349057083147f625f84d2a3f7117480284d0a3f3195c2be51558b8216ec3459154a3ef18642ca4807854e027a3b4c769100d47d670b82691c0d47ce3d1814a839706cc0e551f181ee164285ac4312169400e01d8775200547be01d85151fde3f8c21d51ed8a2217b484f5099832e42628e5c647239547ae05a833ea3d3466416a810121b1479e3bc8763039547968458794a3c7452427151e1890646e28efc68f0ea146f604185830f9e1d6c3bf91bca3bb3f8c0e5472384ca1c8a8edc02f23b3120c8d087e10871452e234914aa3af400487951d58f6210ea8ded1bd0269474e01d8517087d47462c1872aa39f120c8dc8003220d1f1e3df87c6a39b010c0bb8092a39707a418847c58b061f128e4d09b081642da8e3c19b213547162c1826504a9470e2c18254a383191430f51bf8306024a8dcd1b9087146f60068254a377123489c91b98fc2449a8dbc6a509b146d61a48668a3671dd421d51b1815e46be01c9168a2f302bc8bc44098d2a102437451ad880e052289cc039227146ae0cb909aa3531f9c35751a7852202528d2c411035d45fe0cb84c70136027c2328019056245fc0a551a3a00a11728d0c48309a5467e3d98438a333015c879822f2331467639f808ca3370cfc8ccc12121b1465e08684aa8f2710e43c984b6a20f12fc8bc8fd7220d1c8e2c18722a32b11ac395518580ae46147ea519382a213040c784e30fd21fac3a987bf026a002422250f3813643cc04e519188f6187a8c7c35b062545a62449169205e10e28c6d15701191d363a687e4a31710141c05189856a0adc19f4fd580ae3f528c3c19903360cfa8c2c09b013a048408f90f3881643ca23bc4770951460e05b8148a30311940a4917f8d2e0e028bec1db004945ee192819ca2f3063c2608134a2ef161412a517580be45ce030833ea07711a481d50eb832a43aa8b8c4090d2a0e028b7c01b03e545a62449168a2db019c19f516b815e03328b4c1170199459e2c58ff4a2cb00f4049400f8e52003a8b1c291012d45863a48754a28b18f48a25159893a45628afc0ed0c9203ba8aec49d224e) (ReplayFast.packedGroup 6 0x4dfe803808ca003017c800537d897e057c26a537b88c616f29bcc06121e54dde158809ea6eb196c32e937380c6112a9b8c16f09124dbe046936da0ea10e29b4d3691d9609b4758536ba27242f488b536984fe09a47865367891a383a9b2c48d090630429b1d13920ea00c29b0c51526bf06cc88e535da4ca486c15882af106a10c402b803f26364364846812123324d1432d844aa4cb01ec11f824324360ac41578835086248c402b908d268a112c32d852b24c945de0d99176a32b12f42c29194a6b7014481d534d84664d329acc05723ad4d5e260818f026d4d5617882ed02911e0604d819321e50ab63b5878105594d4e0cb809aa6a302dc0bc8047060e03d28a1c4cb22851f0e29a87c2a69f005c01181eca69b0bf40f7534b816e052a9a4c64706214d1e30186130a594d1632e810d067d4d061ef813d07cd47e632d91f8a66f0b7416f835f0495499602b822f00f64992934c72924d14cb631f852ca657107c171531b823e4362986c10121e54c260808126a3bb0c1c0f7511d80764772888c039222144661359118a10f020c8434abb88ce44721d2c3a51575452e042914aa24300ec890510782aa441a8d8c14f2361166e22d859aa60f0d2498d52b9897e4ae297bc6ff26194bbe01790f8a4df0e24937503984fa40e290ec3572439448e01d9122a56b00b4891511f8516447a84ac039212920861728820a55f100493f480f8aa2203a91cc349261148861f892f6a43f0fdc97751bb8c524aba8b4c63b247144a61a49220a0ff0414913506587ee487a827c15b209d207e2aa881ea0970f3498350498e2e41fa1ecc64307b13e0632e904a9ef718e48244f778b0a09627b7c7ff0b593d9625e84e29e6f09a48844f0f8c8e149a174c2e905ce44a2749d0650bad15b6280856d1f81390602392b49b9b059c8dd4d3f85320252649c58b0bb132469958dcd006a4cdc7bd8f0f1a7e113c7b78f65192239042448163254245a43d780a700123fa47c04c91a65a3a4c64884bd1eed32467878d3f265637346498c912136066c0cc91991e6d3b3629a85cc9d273c3c69f844f1eca3dbc7668e9326821ebc3e5934323563dda9a1c49d08ce138a9a0cf6f2656373499fc48325413b367878d3f2656373401a93371ef6324c648933f22463b348c28f37814e3cda99fcf0f1a7e113c7b2932b1b9a054499b8f7b0f5e3f5c7f481350012029c7c0d03b1f014cf624491d2a677426c85b933988160ae299bcf0f08a234fa99ac3690cf54cce3d88808a66314d42b24f819e6e48c47c0532b9ede120c9958e9326621f6c3ef8fd70f6610e4001932d254d4cc67878d3f1ede45940a6932b1d264cbe25f91a0a65b3c3c9238d3ea6573c3c69f91651e1e34fc8d58f77029a05dc8dd8e40a653120c893526181b200928d2cfb905c53c3e78780a31b9942ae9308a0c9eff10cc8554f0f805e02a479b90091d9a3c3c0d993291f020acc7d9883f002206240498095029a09741488f7f0a2e3f848ee87b5042a01bc3af91a505c14ca60548f371e1e402476693291efe0a4404b8095029a0044021809b1c823dbc8d88e93032e13e2994c585036600bc28b826b1fc2427c3db87af0bbe1ca47f48f7b238611342e3929f1ec945e60a79178a64f05dc84c516b829e45aa992c4bd08ce1caa991c5d90bba103c2c984f10dd547768ee843aa643010c048531f897a465298ec3c522794c6e984904d236942b605b814480cf10c403390aca29b119c8a653198ba61192342c62b0d0a167c35753178c660be2870c16d21c1463e32480e7231d203e0ff85c7101d4c56312856126270d4c33453118b861b52987c63b1fb94c3631185630cd14c2e31782f8a61318a417b530786ae4c1632183109fe31c641b18ff0a04301f4810530382024c06070812682ff03840bf52ff8c6e19da97ec5c90dfa1a1c91252fb9b6237d41358d9ea5f3103437652f78dee4bd634186d6a5e710141c352f18f4a41e436a42578f763f5c12b825308b6003409c52ef8d0e1b5a96fc26325bd4bb61ac864703c60c52973c63d25cd4bae2008428a5d30d7418952e786ba19f2972c35d0c7a0c42971c2a705c14b8635d85bca5bf09f478c52dd84e2023296dc431086649f282ec3630e26417296cc33905714b5e7ef8fa300fd4b561e7842aa5a7010417e823903d9013e0d987f4809b0134027423b85fa08ec0f652cd808a4b32968c04505260252967c04501254a8e25f83712572003495152cd85260242965c35b061d4b2624384b6a58f118401252c58566486a961c27f01194b0631e9082a1970044865529f88d24a7a3e1c4690f864a7a95fc5010a894af60088094a5771ca412c52b986e2058409c52b786b20c3a95ac30703d94ace0bc9098a563149428e861e8b9f026c04e8189054e173a957c34905f54ab617383f50f2d4aae1e886c4a46f0c2430f445d8106160c137837108ba1e543ab87290272003491b52a98532025a88ec051093a447422252a7897e055409a52a582da12f47f552a39fae1eec09b82530312201a950c03508714a7e0288446a53b10e43f084d0a5370ffc15c529982d6476a238c471252f043425352958a421702949c0bd08f54a463ef87b3086d4a3e35d85c0a2db107c11982e280cb01948b6528d832e052a027c04f0f1d005600f801501e5439602390e503e94a2e10f9289a0a6))) (q (q (ReplayFast.packedGroup 6 0x347c5d28ba31a2e08dc89f82e3271645b415982af08420cfc6918d2500be40042c085e10f023474676846b09821b3c2e7544da6c65132a37c035290a10ea855c3cb215546ce143946f054e00d48d9513f84ba44fca235453856651faa23c0a3006a511ca298fe1290b1ee439f9484a8a7028ca23803502d6023439c87b328a610e2a43cfb905b952160b5808ca907086c0e5548180c20b8420090b2a8ff486c2295477a3f251da12bc23723f20ac41578035010e5124859809b28fe13e4a4083290202064c0b58185011a47ac12b8738a90308dc8fc82af056242cc04d8047278e43cc0ce8675016e15f4a1b8fc2a8ff13dc800823723f20ac41578035010e011ca2490b3278e45fc0b58185013643cc04684eb06021ce4a3f825701e951fe00f802103e611948a2857d0a0e3f0a859c047278e006c02f90b2a8fb107c170547b80be51e680582e0a8ef07cca17c2eb285d51d602383072892390400f81b7203a03d28d9ce41289206c428791b3238551be14382dca8b741e436b421380c2084a795c71722893bb601a907508761edc3948f2b28b651cc776545b8506516a9f0c6010c1619649f04f2b9de64ebc7954eed9dda51bc79354738b0214442ef909ea8e313342325243a32a05d4921546f9fc251b63ba91769d9b11a47665333a66640428ced19d08754a2e1a9928aa8d7145ca0350758a2e14447764031806241d484a4eeb8a2e144477554698906353a971c7290ece145c97153e78d4a4f9aa33c7b50e960352a32c5170f3d33969b18ce48b3714441388d2519b217ac35281710b35518e2418d4aa8c312cc336545f8b0217842d3545d8b02177c2d3545b84e23acaa2cc6590bb9515e28b85110f3d166e2cd85a6a8ab4d8c70a545389063422a28c4bd1a6d513e9b18cdca89b50046705371806a4dc2971d3af25c6072a9f3c5e127cd512ea248d16a75b17849d65449850e47728cec7b9029a4672842c5810bbe4212267c0810f6e1ebc3dc88050e561cfc2d684cf0119511e14182711a0151168a1814aa80300d4241817526dd095e3d9940082bb0dc40ae825724854b8e10a92e2a8871a9426a5441891a33a29cdc3072735034600980d0a2af023428791568b23118c23d8590a87f0dc412b543d9f32145476e500f8b02177c807543b8a2200d42ef9330a48b123425e9244a7db02d49f654398d4a3f4aa1bc435036e0092a1ac2eb01e529462b08a50a867160c2d65431907a1b52a17c357067d50b628a911ca8571ecc8914ef784e23bda757c27504c63aba888c4bf222150a690d820f2671509e24187a125dd50963f09328a8434bbc25f94208eef00e43bb54238232056c06640b98172123aa10d3ff0f5d507e2ea857ca83b44e43f0941b897e12340ad84d2a8330c040785417854e400aa0ac2a72145504e154858503664422a08c2ff06d5503e28a825f26bd474604291d0a81b1ab40b084d4a8170d8c2be470f8e1e40c248ac49d122950267c0844a884f0ffc21340cb805e045417a816501963fdaa03c43b280b20042d6540380a24532a00c47d0871032e00680ca8a7b14f42eb53ff8b0211a439553fd891245aa9fdc4bf23b54fe689c902f22754a8e0b092a2a7ef0a9c9d78d14a77712749dd53f5a27212340b39257a4ae1ed29f9c69707094fc60a9837126ad4fbe0fe9140a7db02dc0ce53eb829a03c22d5c58304ca16aa8cac08523294f3608d93cc8fdf094c12a83730b0e1fba9e2c04527894fa601c91eca7cf16042d546738ce615f29f2c0f5003e07d28c1c1772305450627e91410a754f8e6e393511b0d4f86363871ea7bf0b4448553dd897a4d0a9edcfe70f6d400e80193aea14717b485153d9832e20d28a4c08322914ece09093b2a29313048a484e2a777045c9dd53d780063f5c95352d9866a4b629eac51722394f4e20083cf08494f4630c8526a79f12749e6c4830f2544662c19118a49b0e8c9834133a49a04ca9e5d0530cd14f262418ea8a78f0bac17781f2a78b0a4c9dc53c385e20bac0798c0ea783077c9dfc85d035a241a9dec1dd06b20f54187504da09a46ea9ddc03909121e4a9ccc53527314ee60be8090a38b0bac17786090c36149c0f9422b847208ac19f50d182f205220ccc19921a247129dbc49d09c54ed6080833ea7670c0491d53b19fd240ea9d7c58304d6443a851c5110b0609948518005213d4eb62c0909ea75712fc0aa91a0a38b4c6c0ce50a38e46428c8e253a9880a0ae20ccc04100ae06649d450d18082015c86890eaa73316149cc53a9a1a20cfa7f3c277100a160c9d48fe6a27705540178115015e44ea864c1972192052a7f3c2651fcd4ea6394876703960b0488753a3897e4e8a9d3c58303961da42d6520d8b02178c90653a5860e0f7a9d1c15509a51d1699285418fb64a920fbc22d03ed02ee05d814a84271504109414f822a45e40a780af0e894e8640285ac89c7063c26084e2a1234a94356909088bb054c22e539f82ce449a9cec6cf16a94e6e05b81792475449e2469126a3c712f48f1534b898e4d2a99cc8352672486a9ccc2a90b994e5e2008424a72b062441d539382f606729c8ce0f1c12382c70691591c254e3e02b804121194e3602b806308a54e2e158809f08020b7a8bec1eb22f94e260f7905f05c54e1e17582ef03e94e167e1844d0a8d4e0e0c3934b03094e0601a815f26fa) (ReplayFast.packedGroup 6 0x171434e93f51cad055e01a816b011a1ce43d984390876021c0c082a702ae3804a2a93670bca283452c82d50aaa27da700ce011d32380a70ec4f920c23874406c4212912483c35d880d268e440270ec0351c023a640b58e1d23c2386a830c03502d6023439b87391fd21ecc89c93909d33380474c91771c7e50047284e99806a1de439487b30e7a448c830808c9c033a6470054979dca09a479051319faa08d4898548d806a3a449b491f502c65234a49d4931d8a52561368ea8a92712243bb8117235e1ebc3da80091fd21d2c3af903b01aa06bc1cf8ec2a91b09fc1348f051e0e4eec781544f84fe09a4a23cf05236239ba934cfd5046a0a2c898c1011f8e0b8a700c0351c021ddc8918f9a9d3300d4700877724d250d2700c7b90e7e44c20abc03502ae380471f4157806a055c046873d0e721ca43d987771d325232a1ad17722463c5aa15c7370e7250aca27536d806a511c046848326d93b26631826d19153ab670782691c3d3a46a1a8ead04da3b22701ce032246387a0abc16f02ae3a42833c60720cd524674a94771cc52afe30e8611157d3806711815d1c01523e33a836b062e180c32191008f5705d43d54e999e36057474c548d9d8a3c148bb8f6ca3374c6c8cd4f25a2463c948bb8faaa91732ac8918c4298c331841348c428eeb1dd48915489851e166aa40c10103391b260c986c9029151dea369122a8eb13bc253526982c649a2a31c14b028e0ee41e182e29913322414182711d4d410e3059042a8a718142ca544f9f563e948ca8f24a7cb0c1c02393e4a89b191424786190a59512e1ea80f2a88f4d8c7274e219c2209a4710543b86b2418a114c23304520cfa9f2c43b0872143c23e93e4a84b3b747729425267d50d6134827f1e114eb619c8327024d4e26004914c841b48ac106833ea3eb47d4136827f1c053c4e789826d04fe34023e4c26d1a4916262c487c8a6e31bdc51e534d8d7613e298fd28108a54c362e085bb1ff20b8c16e858d1fe24b4e7e1857ca4e718dc36141398272003412c523d851e170435e9154a15700d4855520f851e4a3a8d9c3fd05c142aea42933ea1171aa426c4f139a0a09a468b4ed3841e15f2733cc6304d23112646d205241d322678982691da5321e73b82691ccd0bf6307848e84af00d412b82fd211648c485b909b0562321c288947308761ee439f808d02c605440b48e3f1d223234647923c990f095c85b82a72136422c8558035190e32240b4808d0e7a1ce439487b3087610e47f0850f26ce010411a8fd50202049c1ad81f30362470c70f93711e2d3226643908b21560bf401a8e3b02c6023439c87b30eee3da2643c257216e0ac415782a72136422c85582fd006a00fc6438169011a1ce43d9843b0a1e515c11a93c703324cfc64e4c879912321c784918520063b22845d0ab05fa095c2cb8035050a09c491890b7054e49cc786844f0a2216042ef8f03087611a429a908b0f6d467615390b69ddb467407a4add8806176a561c2f128690bf62cb82fd158642ac12b823522ae0a1c7ea909b020245b40934ac3a156095c91882fd0b2e00d409690b721360a9c15792d308761edc3dc87290e7e02340b181a903562b7456182d505ae2d1c54a844f0a962d142ac879f275e387a561c98323662b0a56ec2fd25a600d412b90ab08761ee439f808d03561edc39490b705620abc1538597025a015c918803f26ba152c56e82d505ae4c6c86c8907168e2d1454a8121211a156419f879f275e317a56ed0ab04ae48c485b82af26ba152c01f82fd25a600d421d87b90e7e02340d581a905620a9c84d8597025a015c45e898315862b6c846807d0202108453b919915ba3bb42ac85e1195d4b4e8559456a367107c9845157850e00d4a3a9449227f05348ab513182c60232872c1791f6942ae22882568b37108417142fd84ae165c12e859b1faa42dc84d84510562040417e8bb3808208d467294491c8246142828bb285fb049c96982fd083e4d3428285270c0618fc9a08d39870e0f7a68cc33d0656049a672c2eb05de07b2419c4211065166e12b923104e20a0c01a8eb10b0242dc15384511d5a14442ef843b0f6e20442278ecd1d4d095e01a80a304ae153c288843b0f721cfc2cd8ce528e602340b494531a7933962cd80a3050a09c468b459b84ae1444a379447050e00d412b851108761edc40280a304e233942cd8ba5174633642108dcd22da4e2c16f8d1d055e400419f4ce584e2511c143803504ae144421d87b5200a1ebc2a780a3174a2e8c0b58ce5042a08cc1148d191a463ecc9c591309a332e8c5d280810b0250ec98f8d191a3a461c41a4ce5850e165ca3a817919da12fc8d08d1a976718042934257814600d489f8bb304ae34e40b4808d0e721ecca31843884af2ecc89f80a304ae5134a274bb580be1004a3b4257a88e44fc01a816b011a1ce43d9843b0a1e2ed41598256976b08dc8fc8bb484af511c01a913f02d6023439c87b30876143c2268256976b027ca40809c976744fca2380a3006a0a1c8558bb5176633940b58307011a1ce43d9843b0872143c23e934d24464394986809aa157511c143913f006a08dc17191b302d642aa8d9d447050e08dc16e82b305c610841c480a3227e00d48d9944b1a4a4eb469150ab811a1ce43d9843b0a1e4e2485581eea75b143c9d6513fa88e028c12e828504e2)) (q (ReplayFast.packedGroup 6 0x321c65091991c024d1404285850cae2fbc5f384690a6a2a8424e8bf3032e13dc5e58c07097e17948f24aa195422dbc2b18b70938708bc01f935d216e0ac4157805701361b2412e925102ae48c40dd84510a961594523908d19424664300860d0c1e2fdc5f78be70a5a123c28a853509062d7a2b2c43508c216f499685ba845f159402b809b216e0ac415786c904ba49440ab923108a232246cc8d631b3a2f3c5e6844f1b2a152c6c991b1022e14d46bc91ab03261e046cb84ab045e12741718361138520365e6804119c9159602b809b216e0ac415786c924a2055c918803b08a2203480081971842306c10a823f24ca38046298515183a14d42b285e515c530766018c01045d306e0ab86c9216e0abc1588451101a400402b809b032e308412e925124620b8c275844f183a1edc4088ae31766306c85b82a700ae026c2f28c33083e4c2403f801708ca15fc7668c5397ce2f949ac4c33a55e01fc00b84650afe3b346d282671b812ece5d98d86984306ec12e925118420b6469c8e031c1208ba610c25d29120b8c7018e0920152b8629a86630bca2dfa406d0b71b964994228803b03760ac4364925102ae48c4619880d18a61ebc57091951841372e27c803b0d9249440ab923129122b846e58c330f5e113c8ca8c529a73483c35d92ed268e34e26e5cdaf04ce372a60dcc1b1b1538265e9826717c1380e5eb826717c52b8e6f18d7723623632570cda904ce371253cc51526611b2692881570d9242dc84d8451054e0ac453c8215046a08fc5238c871942322c70081b322ee00ec28a91e6948f00fc92892312002064c4068a4694f342dc15792310d924d74228854b054e49440ab90d9263604846438ca11c0229e4a3b8c8a94f3494498d8ca1007e4d741458ce5230a195c5f3853515c629e42b18ae09c03015c5fa8bf721e5328685b82b12462300c6009198991742dc1588bcf179a4662643d0b705622f5c5e9919898c318340dc4775893a452221fc7b3087d1b269288157246242dc22882a7089e322463091ab0eba1b243ba819898c330846298c61190e358a644d2692135321e6c98d9727763652630d46d1839314e6b28da71b4a4eec6d44c33887244e42418d6c984335d46e68de8983f358c6e68d96983b00ec21c91231ae212246ee47759766448c3db872922ee306a364cd870eea1b2260dcde1236235d25d9cd71236237723aecd791ac646c46ca46c99af645dc6c541999aca46c46d3415da24614547f1415784ae11440ab803f02ba066411a86c904ba2ecc6728ec923091b260cc823502ba055c01f845104ae00d48ab816b011a1ce43d9843b0a1e4f1c8c28ca12802322a0ccc15d02ae42dc1588257033240043648c611cce4662364c25702ba48c485b82a708a206640b5900102ae0ac401a808d0e7a1ce439487b329163c94364419984ae42dc0ae815726ba0ac484d819919123184733919902d6064ca128c8704d23c849208f18833348c412b845102ba0662364cc452331066601a816b011a50aca12415d82ae00fc84d8189216e0ac4157803502ba09743648fd5046a3394088812103320b8c300860f0822123c3ae92eb060e5124720850f003e10ec07a87b5029a1d7c0d7475d82ba0974364823505c6104484d8fd50222062401a871b0b8205ac0d7850f23aa1d72364c157216e0ac401a86c92356400460f816b183612fc91f8483187630e48cc4c1ba16e0ac460e8c1b2331307e0ae815726ba114484d8189006a48c4134816b183e382425f87af0f6a3f5c8028ebb09a600242418f111e2e448478d4c1fa00246ac85b82b1183e30848cc46c982ba055c01f935d08a242dc158909b010e48c44068e9126d2291c0c9816b0d9230cc1368ea91d4e3aac241915c986742dc1588c3318624662364c27f04d23144629919882bb055c01f90b705620abc84d803502ba3f5411a828b19ca0404090819905c61804307848f0d9213dc975830728923904287801f1dd91b2601a93ed09f20674210871b26f6170489f86c882bb114485b82b1006a48c40ae828f101a46ac700816b011a1ce43d9843b0872143c24185c11c06398a700d231216e0ac4228815d101a46ac14782a7006a38040b5808d0e721ecc704c4392246120c78b4e01806a521421d84392246143c2418e010b825244701c69d2701057685b82a7006a380c70491ab02d6023439c87b30872120c7628e6302ba3aa2704c035246205ac04687390f6610e42418ec51db23b7c9218ea89c07114485b82a7006a48c40b5808d0e7a1ce439487b30872448c7008483286938062418f9a948f4fb40ce8185065204048a9415782ae426c12b8a4704ba44c484d81891c4237349b58c872356525a523c15704ae05ac9b64157a13649a42488451246242dc157844f0a96426c0c482b1010e055c700880d235613dc0c0816b1c0609a470c8ead1c1638245238e129c3338748d88e191cd138769b58e629c3346c42448e6b1cca17945244e0382d6021c0c084911c063ab47118e1b1c32291e2418a469c0738748d88e031cf138769b58e729c0746c42448e711cea291e29a8a46901b203427c4e01a136062401a8e9126d247d4a4681632356513ca49415788a248c485b82af089e152c15882a7213600d40438e1d235613dc278818102d6023439c87b30876143c0ab828f1416283450985c10aa2) (q (ReplayFast.packedGroup 6 0x28ce24880b7049e457c9cd848f08e6321a17ec60105f90e9655c83a51466289c1c68a2894670e7c1c98a329d9b011c18381f49d970404081809a9d9335a40ad8d7e8a1b16342864ebb813a102c04d4eb182ce05ac6b84ead8d0e0dda755c4e908c93a9e31d867a8eb743c4159947b013904e63ad877f02713a6620183fd0d353a4602b832f065a39e615c809c83df0a2c11b852103dd39d610c940e9ce30bbc175804703e539a610d8219174d387617682eb051e3872616c6bb053509d613a8c2f04d2313213ac27504c630b2733c29507bd399641491b498a304fc0c242799cca098c13c8c509ccb0cbc196832306621b241308be09cb723a41c588fa847b00f430d860905de0bac14981f503da08f42934e578b6e14ba711c413116d38861d1839115e9387e01e805c9c3b1aec1ef4e19822a046c6084c319c3230b41368c309c3309a413f8c5099270acc649405d85de0bc4218805c9c1f131c8644e0d868638261c58e03a1021eb2700c6090c3a123a520ca41072e28ca6e5cc0f00864f0a6d7c323066204aa6cec0ef06b603d26ccc26d248535d604291e29ac702dc1be90d096e305b45b84d39850e4e92659c4a7196318548fb4cad8a0e151a650c6470c3d325e90382f6991708dca244c89a8e6403c00093b10ffd2a860218aa0990f0e040a44c67846e14849864c65898244ac9ab4c63851a45fa62fd00b05c53176a33843898a7065c04f443f887e1ce2624c729238520ce1438832988f099c6604c45932a167c4c64c418f821fb42704c2184ce308261fc4c7032e051a61ac197269530ce05b90d096df2dbc6f14c2186e208ba60fc4bd0f8e500a60ed011183744949ad4c018d4a517a5e7c28d02f6025a5e4c353043d2ece0b98b718d5a1362065cfe10f6a1d2c28b828101952dbea018dea96bf46543ed9212968b190c18b4ad1800245324e1c4bf08b900ce01992c2916702142c281b31e6d20e629581b9228e112a405cb4b035a27523aed0870fb5183e03f832726110a2645981c3117908fe08284aa845f06cc7bb4199851e4caa0abd23102ae08bc0cc823f046a1d744058b450c02182c3078c031966328c9e282890d8e123c6478c6709061ab41378ad090174024600475d833208fc7ea8121023e08d401f935d045e055c9188451216e40241578e010a9647145a286010c1a2ffc5f38527107108fe0cc803f26ba08bc918875d1016270c7588eef1892311c76a80850b062d1411f93591dce4c943ed92a51d962a8614693b89387202c11780572462270c5508cb318ce2b8e7ed9002938732c4632919d2005072e13581ca90171d740cc803f26ba08bc02b9231138611440968ae310162a8432d8c41107230da405c611187e30d4846851110152a86550875c968b066402b90d9263604848794ae3833200fc01d8ae3154242dc89682a704ba400ca398c5e95c700ec04a90b704ba0a9ca39900318b92a860cc90b7213644b415891e893871d740cc822f216e426c228912d055e0ac409682d513863114621919a938706649ae9231055e152c12e82b1054e00fc1178057138647a463194771959270e6558c97211a1454405c53512611d7691881570eba015c6ce822f1be6270c04e475d8eba06649ae923108a242dc157854b045e04b415381571016364c6cc88398a6a14442ef8b72901716047f090030f6e36946d5881108d214d42ef85cc8ebb06649ae923108a242dc157854b045e04b415881571b362fec5ff8dd51bda466c29a851505b201f45a289ca89c712740c784e30982054c09ac7e90fd61d4c3df9389026906660cc90090eba055c9188d75089e375c6f091b11b1646ac9dd8de8833306643ae822f02ae48c46ce8eef1c2600e47588583101611448968eeb051a501c3568eca901700f412e80948ebb066411784510eba40248969165089e097414681832356202c2c088391c1e381c70685df212120e601c94731da23b6c9dd8ee2901738446e68ee48ebb42dc15782a708a2426c117815724621d747ea8235089e04042a5930906d22a842c088391ae235ac28885df08d214d42e6880910161ec43df843b000240ea41cc157045e11443ae8235089e426c7ea8101216e0abc918854b26120da4550836106b601040c482b1007220e48d58bb30a2251cc21d825d0f6e07bc0f688050a0a149ca2e86030c7e0e1c1ef936b0d5a35fa41cc03915c620e4a394ae39bba374c9dd8de4954335cc6ea8ddf1bda14d48d88d892356379c255849d15411d760cc8157183e46ac3ae419995c606641179231225a459485b828d054e060c8d58b5f1fc2400c3da8f0d1e4640149524b5f9cb637347d34ae3833200f401d822f00ae44b48b290b708a2097416a828d029a0a9c03f8111030646ac5718fe128e6400c3da8e1f1e2e3c7c802919295c700ec571848d16be44e25a2c1ad16892d7e3db87b50e521d2c8bb80d505ea3c2a571ce4f23c23952523c5831b5d270ea0b8dae833342dc153822f02ae291c4e191ab0331291e52390031b9a3592523cdcd1ae5270e6f390031b51066652381992006270a523cd89200635ea4e1cd732362377a406cbcb17920cfa364cbd717a60cfa117d25102ae015c85b809b056208bc4e184510d9208d45238c8a8d9342dc1579231045e4d74228854b13860ac4153805701361b2412e925102ae436498d880d0242) (ReplayFast.packedGroup 6 0x29a637882bb08ca16542e18fb322e6153c9c6484187d618fc32186370c0a18843789009057634ec5958b0709ee1c3420e8b1715de2104423879b0e62419420c83411f62063c5348101161b055c0954aef87d61a1c97e86d515de170c2ef85c528ca2c342268fc296570d0c7014b0f8d8a1bc481682bb236618fc31b864316f22cac8238b0ea3671b143638717128a48a28d6c6c7233b184c29750478686411a8cdc57120d5411e3d6838b208e4c5a8ccc5c522e5464e8b991858b863f0a704c34f0c5238228bfc5c922e71b542fb916d902a21128aec5f710261fec414853b0bfa19a2873cc911d420dc47934f53a04a10148d94509841614240dc4f4d83861e7a780c1c303fa4a12081c3690cfe19ec228860502560ce408181b91f9d3a1e0be8f009c6740941c080b7099646026dfc333064a0912698c1390fc905760ae8e331b7e439c0a681771d0e3d4c6988f4d22af491c81c4f5382ba38cc6df90e702ee3a1c25f814d1ea5439e0ae8e33202a36fa7a9d1db1e9936fe6df816b1eb23d4c7a6933f0f6a401405191a11a6212fc8ae4f5d8bb6175c10785489eb3136c27c4f43a4f652022a0c4bd27fe1502760c9b912de158c4dd415da1ce057489c87b5200a1f448ab8fe902ce1234896844f04ba3d0c2288f4d1eb246bc8d08117001a002422a845b0972111c2ad85530aae50b48828ec1052e3d728abc7af227105760ae816722d905768738f5d1a6244e43da90050fa21d2c24680390182506c7a68491024a3a1c08b816716e2057406a84b912b2455c983516d9a62439c89c87b5200a12340608fff1d82506c7a68491024a3a1c08b915712b110fe141843ea1cf36fc873916d1ea63d349dd844f1e8545b67a691b122bb46ac743515b8a2e4442873c0a31a613c0614c93209ddf439c129415d9dde3d747ff815d04363b02777d01102ba1ed410d90051d824b3c0bb817b1c6632442468b7082bb05747608fff008a3bbc7ae809519224044288825d0f6e3c043568805286505768e68e33005e455c04b825d02ba4aa47808f5d03664f520aec25d19220bd40ae5157805e05340bd8c91091a0bd408a8c5c856b0ad487540b18ff6204a026d25d0bed003e32981fd043e08943c7802d221e06cc02680b1001d454e1ac9304a0eb41d47d6514785d60d6419f5137881a44da899c56b226544260ee92e4a10f1aa43528d3aa0db41b41c983ad075628ea836d06d144e0ec457b506d87360e645185057875a0e6c579503d8c5241b48da50378832415c8da4f7da07a40da5c0c38d074e0e7c57b4b55845a2e045c28b549ed70c9c19c812a9ec7085c10e879e9e6349bc798422d8d96421a109c22d0425053e015814e9e6b0a1c8b64f0b841e4e12027c25f009d143628e850c9d5b02dc8d64ab98c6a2ae2747c3f71d5938762108e1c88ef0d4c97b4109821211da2e7c46b0b9d38f604291088f8f16143e3935a9b931a442324d3b9e163cd469d80a71b9134ee7b58f7d1a7645940a6909b0312113c7b190391d1e46ac8e68b67277638f281cc483097e468491f93d70fb53df678580a91e693de62338f649e173dac8a38d3b20724bbc24187af0f6a1f4408d84b900c63ecc785844d1efa3de48ca866322932d9c27b8c90a28f113c81cd03902ae34ea81ccf6b1ec6451c5b3802f2071451e7b5913fa8061ef43d892eea07345fc7478f75890612fc0aa923e9ee71b642eb4f71a6a6060a7b3c1571cf93cc681c8f0b04c63cd2783c13f08c93b1e21d87e109a914360db85430a1937167d9805f05664e2ca434d379f6643c49004b6796ce37140548d369b8b2d9c85b82a7014e37142288f711e6200ec7638fff1ee6428c7834f3196ce029c6e28f67090611447b89165029a44b412e90b7054e48fc21c845b0f6e47b43948f731ffe3b1c8878f069c730a5c2dd4c858bae3a4c86d4c83882e32425b3cf31083b10747b98b671b8a402492891a705223b1c7838d370022009c02180971c7205342469139022a31743db87b50f721ca43a58735013a3ecc06682a71eea00248bb81bf00e1107620e8ec7201244fa20ec03b09f23c1c1358c851906400c7f082a70f6e4b8c211841d013e02740859172a27f37145b3c0a3014e2d9a898c53516fd2dae0e9915a96cf3cc40ab8d3696cb1afc37f89bc967b2d945b38b3d0e062daa5b3c6f50dfa2cea5b2cb65166e1bdc5b34eaf84fa3aba895c2cd1545449630c848ea2433aec15c511b85fa380411550d1a8ae50f2864cb85170242465c29090a10f43245c08b85210d432637c86fd0dea2d5a848c703170d2e1638286fb1709421e37c86f316a52e163808b84a10312347295061891a38aa81dc3310c3a129a563c6f90dfa2b1a573cac515ce1bdc574443f806a10fa807d00f24c510fe21f808ca01f144428a8d9a9fc717441078cac9ecb127499f924b1ec9358e2658d629fab453488d93429f3705ec86f4f7782fa405279bd353032e383c03093a9013d3c9635d92169e4700f469f4eef82f64b32776c20b0a121522775c25f28253b9e2b191b4820b0414224812b08ee152403a807904160092771c3630c723b6e38e867a85f320b441387710f12089417c80691dab03040924ed18e024932643c2f7240e088a55cc347018e0bea519c491016e4ecc17e8e01049e010402c8a3301ce047c19f822b036a07cc01286451efd))))) (q (q (q (ReplayFast.packedGroup 6 0x13a40de9319034e225217cc94f020606b44f141bd881a1ba43018691049e19ec7558369004203ca07dc6f1162223b437e80fb1631003e15d854f08a215d42b781bd06e6003c54790471555003e1a181fd001e0fac17c43739652411c5bb400f868607f400782f9964a18cc943400f83fa0d0c172838b0f5a2cac3d487a50bfa17ec31987fb0ede1e641bb89370a7641ec2c2800e837b069c0d68a6b132a0404913406d80d62a8402191cd012a0b547a982d70d16024c8d39009057603040368b2f037a0be458a80e1035a277a17cc38b16561884319863516fa2da4892852e837b252c378822d170e03ee20684f91d561a442e986e880db010c04a82d500d62a848e68f530d16024c15d80c101f601b459689470eb62c4470486f1170a4be420686e90d223aaa036c0c1057601ac3828043239a024c04a825d0d160b545508f5305f238241f580fb069e193c2a781ad037a189c2a08669104a20b44188771102a1cc42fc841906e621040368a8701c225da036c06d0076089a1b9c44d2012143c54184fb0a2e4f24173837106e6398c23f873290831604a0342f98e0a0d3c2a780c1151e0be457b8629236a150441688270ee21e248dd81c3164a15ac59481fd0b8a0894598806f081a26940d38a6f0fdf0404278819c85f303840d689a481f701ac5508043239a025416a8f530a9e1a2c04982bb0b8603ec59685410c52189c57b80eb163d03ee2e1806b0a9e1a2c02180930576030417c8541128e03ec7048b110eb703840d689da81f71bc45c280fb09f115061a7870500990be634586290c4e06b40dec043012606f458180e1137906f60218093202e03ac4ca406b9542010c8e6809505aa3d4c16b844d0a9e1a2c12e8093234e402415d8b53163a2a6c3ad8b5706a6114403585c3037a0134314862715fe03ac59d41bd92221bc437c84f916b603ee2e98eaa80d72a6c5ab83530c9e0b9c48782a70a9e21045a7857d03fa143c536852f0c0e1884322864716762bfc53489b124fa2d0c256846d22524154416882705f201b40358771043e06f421d87b70f5e1ca439087ef01f63c6c7888f190a821f4a536c3530c9e244430c86050a0a123c59d8a691362038493e8fcf15fe2d0c2569129013220c453880fd255929a6313806f09664152420c54f01823f0c2b586190c0a2d242478b3b10822bfc07089b100de12cc6a685171a112106312835303860bec3c48827090644a23adc68b0086025416b82d515362a8480482bb01824b9457f83450a9e15d42b78b49169e18cc780468b8086469c55090b10d16210436284f7012a47348048a6905ae0b543ad8a6d056648bc38b8b4c94db409c53682bb14fe0acc36286f1205a44dc38b8b59163617145454a7f8ab2154454a4a6d8d8a1c5c5a8475b8eb61b12534caa10086469c36284f7239a02548048a690eb71c5c3ad4a69a012010c8d38aa10d8a473427b8157013e0274085871b033a407c17047438ab22aa2345caa10086469c36284f7012a4734804808714d2409c3458a6d0d8e181c31086050c8613342ca92810a8a2bc437882bb05ae0b545568a7f0cd220b43a180ab15eb01a42294aad95ea2bf4553855315592bf62b0855b16e529b65348a6c8d1729a432f88411542010c8d386c5012a402438d870d27c22bf436386150c2e184c346868b216a3d7257ec6c50e36170c81386f1057618843218afd05aa055ca3f4afd94fe2c145a38afd152e2c2e2b08f4c960b01342b1855d15290136026866895eb158c2ab855d154929a68048043234e2a8404a91cd0d8a13dc32f875b8d8a113438d870d27c229a430386090c06181431f84cd0eb616545418af188ca2bbe00e809c95170fdc343917294d31b1438686c70d1629a415985da94d31b1c309844d245246b400e8aee90832a8402191a70d8a13dc4208a691542010c8d386c5089a104432f93e1239a40b404a900901821c3454586c7235a184c914801d013a3ecc5414a8b8a9e0d3c37886070c12188430186050c7e190c2668669105a205454585950eb70acc3ad85730bb92a2e226854f0cbe0aec54584650bee00742e18aef813a2a0e16a92d294d32a8402191a714d21b1c536c15714d929a602190091542469c30186430c0a1884303902710821b1437891cd205a0aec06084f70e1a13345418aef14d22c147048b2294d32bc42b1855714d22c845448fc1271a3eca578c34f0de20aec334882d102a17dc2e185c90b8a29a4578922f164129a61f886f10576382434388e514d12a0e3038603239a2a8402191a70d8a13dc26690090c8618143108841069e1bc481682bb01822a0c2ca8a8b0aba2bd4583d25d0cd12a2e5458e0911d2119257ad4570bf12a2e47d846495072a8402191a70d8a1c3480486430c421bc48e6902d057603042e18a83104a20b483c8815035a2c2c3cf85f7160e2bd40e18a8a961715742b08a8b160f0fac7048b130d0e1b52541c34f0cd24c542ae81ad15163824541902113212a2e545902113412bbe5858e09164d29b6346868b263d21065508043234e473406088410d8e29b45508043234e1c5c3624a6d9542010c8d386c509ee47340d381ad2452007444988631d765202420d02d0d8a18dc42081a7035a29b44d184f7020206740ab927a9083190c31b86050c06181c58786c510820e2c38688eb07d62c5c27b8687099a) (ReplayFast.packedGroup 6 0x1d661ad87588f570d6c5864171836a07c20b7c16f02e21eaa0b7c16f1d91243e0fd8bc906a6189c944484194be298c37c8a668b2316442ed483f907e21044fa855713ed21062b1925a907f27e452e855914b51f1623d869b0c3d1e6e32c8403285d1e0e03a812a8eb3038409147438a1e1d643a1478181c23f1a0b7c16f02e605846b0416f82de1eaa05fc3130c0e02fa3baca55146e0e6c50446a384161a8a3acc5610aba22aa3a1c8ad128a157c49a4721955a2abc5bc874316e91a8e10882e88a7705b414086ad0a7501661fe835b05d61a8c39083810c1601641fe8381204a182c1ad842505d60d6c3c0405980b24302351c6a321051d5e0b5816d17c51c8639083fd0eae3ed4812475788be38ca3a9c06101351c861ad83fd06261a8e30183808d431ab40b9848d14990ba60729260840b081417443778d0e1e6483c8e8f05524892155c3f3057a094415583770f361e0a272d329229e4532255c02b090e508a09ac4e516ce12ac09a8d2689cb1a846d984e5202a437c713941d1cf913963508db30e423ffc75a803b1e5e05348ec86a11b6612fc2728e7d1ee2007435147219e5e120c27b8c910d4236cc2cc825d1dea34ec14e85830d4a0114049814d236e1f8c3ef88050f6616b497785111a4e114479946ab8b6a1b122e9c46309ea174c20684f70dd11a8e9a981971c1e131c030809f275210141c085938b261192350c16b0146349c84d91ab031239f481c8f2e8b33025c04a801100863dc2272c4bd097e2d9c9938e7c89c71a9464844ab9e5e00bc05191e11b9a36cc0a690151c4d04d62278f2d16ce3cbc09a8db309561ef43d8933e826b45940a681351cfa47346e68e2689573cbc8a6804b0136119c79781891ec9115e2c590f10566324c919809f0bb63f442dc443f8cee1c9c31b85b886eb07748a942e98402009212cc6250aba19a2129c6910dcd08be2c192ba839f127425a41cd8a2e10fa0e4c03502ea4632061c0c31a76469c0218cdd0522025c0088f711b9a2d9a061cd170392073c3db87af0f6a1d9c394875f06ea402466e8d05006e06cc1358517275e072c0e682a7042a027404f82e10022012c0c4841101261c840a680c3035d073e1ba900919ba341499e8d348393021468b418d906a026c02f84aa83170f4c36241378c5246d48d488268217073c00281c88167093c876400f801e0dd43568043234e4734049814d001e0dd405986a91d4613dc74e8e97097a055c8ed8cfa8167010c8d391cd012605340078375012a138c22b84e50b3206cc1b8825d0d5212fc35586a3016604dc3ac8729045e094c12c82a70afe027c578809d021613ac0ce8fa721ae3ea2059c4bf06e209740c4818b031a055c04f809b107e0a9c15882af00be094c3bc877b0f7e1d5c95c82e901661a8465b8cb9196a357c7d7833f253e0d0429b85390f211a8627b8d5323b63e4a2ccc4e3097e16640c486a9106a3e3c27b8f8a8b330dc409b8fd70fb61aa42cc90dd09a5166627b90391f4113968048ee50d5213dc778445786ea010c8d391cd01260534007809504ba138c9f88fd70fb64ca49f887530fd21d6439484c1031e0dc48048edd0366166412c86cb08ae13922cccedd036608bc12982591f3e0a9c2bf85da89c739dc3548f2909ee3c840c790391e31107623384e286eb2a8402191cd001e469c69d8775121e1664049814d012a097415d86a50d42324427b841d1082063c25f80831ed23c1422685831ebe4c9423387ff0f8a31948de85a90fd20dd48bf84e490832a8402191cd001e469c69d87751082243e15d8e8d1cde113435280850b063a2464884f71d1610742338c1f1ece33c23bac043234e2a8469d800f012605348e690090eea1a9464884f7083a398401d91e11d151dd602191a7154234ec0078093029a243c3ba808320121a9464884f7083a3b147828f5f0b06448c99287ae921f010c8d39009154234ec04a825d121e113c7628f051a6a06cc10d93d4921f010c8d38aa11a76003c420c093029a1dd63528c9109ee473c20e41358982063c2338135276d166602191a7154234ec2888043234e2a8469d800f0b324734804851728ca398422686a51d86324427b8ec5083a119c3ba475b8b920132345c43108a5141628281b88bfb186430984cc88bb00b4a41400f801e010c80491cd02ae11722a0c4832522136222ec4530862486c15882af271a20d417c93ed037a009217cd21b055e4e3441a82b309de13ac2258cad2501003e0218093029a025412e91cd1542469c804800f05f213dc228809f031213ac578857f0a8213ec22e8e6b19d639843458e6288bb40e425f8ec51dc23aa422e84152189150604f8d3b031215042fe8ea31d2e1a2e20a811b25de42e40d745fda07212fc9248f188a83353481c8cfa8a773f8427d87b508b6428227dc03b28d511fe301919c86e71c7427c42f9a39a1a2c007809f013a042c27c819d0802103c87e82e080d701ac86341bd804606e430c86130a1651c2081c6190c0a123a07dc9df137a12b44e3406d8de213e2035c1a7035a25a2007d009154201b4972806b0086473404a82d51ea60a9c345825d0182003c37884f90d1601ac8048aa100da4b940608043239a025412e8093054e0b547a9800f01f61bc42288575037a0be437e8ab3165a251c5bd838b0206070c68289db02363b120ded2e509e2)) (q (ReplayFast.packedGroup 6 0x175c3858678839731340e58c791cd20cbc0dd8323048a2a9c2a78ba704a2097422e87610f760e5414d85290b7215fc2c58cad221e31f42e38aa48a532a9c30483230d760f4433c815d152a1c14554439585d62a041768a8904a206ec14c8c6906e249c41ca8c2302ee27ca0e5ce69174e00b462681cb0ece1edc80842518376186c304832f06461f1463a824704a231e429485130f3639a44228a768f371f1430d832f13ca182419187c503760cbc123861b04a214a463a82758cfa1c82128c1bb0f8a31d430d860904a22f6c13a893713ce113c29685bb0a2a162c3cd8ada93cf186c19789e5889e152249bc1bb04a22f6c13a87c518ea39a419181bb065e1f141238c750c36182429688798a2a29da128cc4d0f8a31d48968e6903660c8c0dd832f048e186c304832d05da14542968a89223a16ec128858b057229f23e2c7c510f22f6a3e2c93713ca1a748968ba7012e02540a680170f8a162c23284bb284e31ba4f2c937242e1f163e28094926f31e40dd861b0c120cbc1918331189a09ac43c8bdb225a2e9c122852f0a2e29dc04a804300de04a44c1487988a2028c5d3484584d6313241bc13f03391f16197832d002239e23d5c51118e91e6e63e853518d51e0e0228293270d1dd60dd829c8d4710d4230841a8b23114429640758d363dfa02cc35b024e01d4323805907920f341ad830702561644342c451025916462de84510a0614b229fc16b20b205546bc826b1b11106e2de852e85571a1c15542bd8dea2992141c4030e2610b2073c16b050501d607380748507059c0aa8d6081b33df413b80d883b70a0c9c0419188020ffc0ed407586b601d49738451025503960e0879e8123515c75e407586b604ac048807502ae0d6c75d842c81230d6c095807d00ea024206cc2651b1d024602c83c907960d6c09380e50122036420d84210de21c5429f86a30e42064422f809d07ea48aa0c8c059079a0f241ad81270a7e0c1c351872107960394048830b01b206441da838905d630cc160878300460fd434285911efa27fc50882bd141116463cf87751d5e16423c1d2c70d3600947bf8879126d1a8e02c830b01b203941da83cd05d6196ca17820b0f024b1c34d8f7f0d4514fe02c830b01b203941da83cd05d615f48fc942f0a7e082c3c092c70f8a4b6c351478188be0092342c3ff2455164613b8dec87eb31dc0538bf686f33abc7be43779b7e10b2160c15502d6361a0c8c059079a0f242e040e786b6039c093417f8572027a082c33b26f102fe6618dbb0436364202cc35b0f560164199842480e70fd41bc405980e6153c97380730f5601642a7807d203101665558aad0f0205fc039883f0a9e0d6c02c83110c0a1e0c2a4843114b501665558aad0f0205fc039883f0a9e0d6c02c83130c0a1524227812880b30644039854f155a02fc537833714da1e6c02c918f06b61e0c18680e506b60bac5389437004614ac082859083231eac0c8423f8b920b148b940738f56064403941db80ae02820e9c5c92449064638d842a80e70d6c03991cb155a1e040bf8aab14de10041f48a6d0f361eac02c918f08561bc438e81d30322285c4f28a251442286c50f863106ee27b4989882520f24bd490c84db09be171450c8a1d089208fa0c8c35b231e0fa48e581d303b628dc4f38a57148a294c550819113e6077403e8dbe83b70d6c8c783e92396074c31581db14ba28e44f48a6103220ddc4fb419185ce193c0fd83532626209483c878f03224bd20edc35b231e0fa48e581d30c560d6c0ed8a6506ee27f40fd835326260b044168771044a15c6034812a86ef077414d41db8b3e17248388845102a0b142fa41d39476299c5118a4d14aa297c53186870c62172436a884310524c4c4fd807d025501ce556878102fe2aac536879b0f5601640ed850f00e628540e9842b0b821bc41bb8a3b1422297c12885a11dfd0dde15e85a51e6236f215eca13141a1724838859f22da17d20e9c05914da2aac556878102fe1eac3cd81db00e6285415e81db00b22aac556878102fe1eac3cd8a6d00e628541628a0c80e7143c09a807303a628445098a0313fe283c3798377106e1a1450641d38b8204d46d18d3a80e704d428780731b46170469d4073a5ca06ec1ad863d0626463c5088a07142621b44ff862d057e27ac0e982e900e609342b88a0b141a17140ff859f2281076e556878102fe2aac536879b0f5601640ed8135161a4b9458781e316062bf44ff4b0d826a463c1ad8b0d161f286c15e8a08961b4d240f187751607368c69d85211b8e098c78447759422281c5098a0313fe283c4f5862d0de60ddc412931283b72ab43c0817f155601643ba835b2692191c18981db16052c162ba92e69607463c02c8a6f066e1e6c1ad812b00ea29c257ec9eb0582283250aca1514460e6c4ff4aa18c4e18b453147818f022a8257bc56326252abe69d8dbd04c236b2556c35b26020164537840106b62ab2555ca6f080201641ad814d15562ab68568126955743840a68aa194de459493d4a8ba39616f2541c16d1a7529c618680d901ca0bac174943708be118496d87c494df0d6c3d5842494db1eac1ad8a6b87fe109252dc35b25960c441748605037127d6200819c93bf055c22940bf86b6036405f497790821bfc3798a6090f321dc96d8879095a3b6c44049698afa114a49bd1f91939) (q (ReplayFast.packedGroup 6 0x254a3e7c2e507de3f9424947ab87fa1c6c1dd84288e171c2c90a479b89e243c489a467986c619e230bc3630e3a3a9a205c40b2229125e20593b4892718bc1d182f6872b18ec99a42f98c7a4ba20f7c13d06fd058e31e835d0629053e3f9878c82530f1c8ef412381de03cc183818480ef04a41ca8323066204ac0a78163005e01dc5f58bc50906048c5f886090c3a0bac24780f1029a46e2091c12906620e54191812b00ee2fac0a78bc502c6046c24186090c3a0bac24780f125de1ed43e884f70972125c602407780ba003c9b2805d0246053c0078c170522058c70c90091816182430e849306620e54191812b05d6262c4bf81bf038a25bc4da857900ed058e094839500ba2e4c0078b8c829f0cc41ca8323025604a4091805d0c120cbc30e82eb0182124c0a78bb9175e2e341488489022e40244bf898b173a06fc0e2896f136a15e4125414f8c121874060849306620e54191812b0252048c02e814f091204640f782f91372182419184f70cf6058c60242f98c120c8c27b867b13760be41488097092e08f49fc8c2a892f26e430b86090dfe1c144de89a707a61b0a17cc9b90c2e18245b28cb483df0cc41ca83230256017409181290c1218740608493029e0464175848913160be480481ef18860bd469d828d092d0be66e68bf083df0174091812906620e54191812b0c1218740608493029e122408c82eb13160bb44cc80390522469c04b897f00220e4c0a6832d0662026c0ce817b23722d9a0a7c0c1193e2fac1488115012e07bc64c9365022a0bb4175897f1332262c0a78393184e05ec64041ef8182182419184f726ca19ec65289b902c726ec37f93f482530e5404382f926ca07bc3d581630146182430e849306620c8c1ca8129175e045c4ac823d030107be17c839503de30445c98c15097a4a620f7c2f926ca1e6c02e803505d6058c27c80771c3a4a840f78c3124d51eae0518b928f37048c1ca80a317710be617c83950c120c8c30e833105d604ac24780f085f31e6c023814d002e00441ca809d01360a9c17c823d0f5600d4241923f097e028c5cb47ab81462eba17cc14d006a0cb4198819d02f204fc6188465011a15fc39e87390e521ecc95084831872443c62b4077872a017422982f900ed1e6e1ca86090646187419882eb05e204ac24780f28d9302142c284690f9d1b065ae84b116c5048e02e81230c3618242cb90090a5e003c1ca83230c3a0cc43608b93173a145c0958baf0926122408b89b48d8301740918331072a186c3048597201214bc00783230c3a04ac24993650d820a3470c89b5137216844bf46c19c32165c30b860926ca1b1c4da89b90b3e26f224bc61b0c2e0cb41988097012a004400b809b1f6606742ca8f068247048c226805d04ae2f9402e8257072a2e3436485970c2e1824191861d066204ac5f5848f0236120c89f897f13722fc42d184f70d7e26f2177c46b1ae9048e36086090b2e186c29386c917ea14440918be10b2e185c30482ed05d61b1c3568adf16120e4c592412397ea18242cb861b0a4e1b2402e832305da0bac09183df084219e460284970cc62faa091c395171a144401786c90c120c8c177861d06621a745e98583280e09ac5e68ecd02462f1424a8115091a26d2364c05d0c3618242cb86c90a5e0a1c287825d072a095c5c68bd317c200bc3c1c5830f351b263c1825d065e0cb41918331108a515c3d580a3179a2fd410d911d03661b223d5c3950f560172422c783072a01743d580a3005e0a1c12e8bd317c22fd42c185110f371ab4a03478380ba1e0c11b82871ce20e5402e879b0f57095c5c6479b8f36028c5f5479b86620c8c1ca812300ba182430e825709262f845e2811b02ca12240c389588f071b045e68517072a2e3430483230c3a0cc40958beb091e046c24189b48d83095c02e44fb84de08be0d985170b063f8427d8ff70f6e0e5c11745298aae01321cac15700b909d638685b8847b0bb417884c72519072e25e8fd480ef0cc40318fb3157d017613a8ba7039630bc020805d18d6186c19782ef05e211442a48c6f00ee2f6c02b909b258e062474885d709e23de4639407784ea2e9c22881cb185e010430d8609065a0c8c1788fff225a08f463c8527238a10943d5807700fa4f0213ac1cb185e09d463c8fff0f3509d63cd859700d2072c617804504a2113463581cb185e01a42cb804504a2185c3048323066231bc13a85790f0631a4294812b1c0205743608dcb0d4e046424489bc84eb072c617804518de00bc17782eb03da4f1c12e82930a1e313463485830a52501c353815c84a30cbc191824d2389072e0e5844f04a20cbc30d854d03761824191839518ea091c13a439588a2072a128c2510b16072c0dd861b0c120cbc19184510b22113c63a82470a920e542dc4251908a09440dd829e908b072c70f81bb0c361824197832308a231d4123854904eb14b413a47c5845a43245ad452989ee44fc63941cb866218740e58c75089a12a46378c6b174e0cbc0dd8323048a094430d8609065a0bac2948e010f8a303c0948119091221644d9898b093a070c63989b509ee14bc2db85b302ba10b47558b3c8f8b2e9c1918331018204ac0518dcb17b51e6e0518bda8a5331bc5d3860906461874198848f0256120c08d896e839706ec30d86090a9e14b428a81ca872b153c30483230e42) (ReplayFast.packedGroup 6 0x38c24846e3a25a09748b28461086a005c218800f2012469c228812d146e0b5483593bd0bb228ec5208a2f0dc63b5a520ce5d1c92322472f4a37803a005c228838900fe3e8c50c8a3b146e397470a822f1c4928ee7d6879f045e3c9a51bc12d145e3bc4a2b8a339266229c2b18934945f0bd428a88e4945b02a40ae4a09802e02541e7809290b70aec648842b0826242a41dc4610a4238e2371cef119123bca370c5151de11b6e230828f146d1ad61a98b308cd72444476838b11fd199e31386668cbb37646698df11bee30746fa44d782b200e426b461d802e007496b45938c7e149a273c4832101128e25684b310b50dee262859283cf09ac9d341d783ae079c012411d81f20d54258811d0cd508ae194907683d728bc51686ff1461079652080bd87160e8c51d40bb8042051c1e1814a815b143c29081e51ae202b46f290950f6a40149cf40ad8a4202ec6c381eb17ee143c292851d03ca02b405e8bf51efe4ac46b8909502ce1ed4802822b08aa0dea115cd71212a1ebc7f484c3032e426c4ff8ccd0456374c028844509320df6248847a86f746846ee40bb8a4207946b880bb0312426c9fc8ccc8457128c2e9883a8177148428781e5222235c2056c2951ae200e45fb8bf50b1e1ad41bd848d212a1ed43a59005273e3794262869b0db61b84371941b1b0e3ac493a94450176004c00f80ad019a034c08a82f3199a08ac0f6437b9ae20db41be8a091b0d07ae2908dc703ca35c40b2850f091a42543da9005273e422c1bd8de483cb14846ee84830a4a143c21b87b5200a07946ee8483086e1ed480281eb029a05e499485411b8e3794354837b89ee37c20f5c0b7025e377424180c12132379499484bd02da13446e38a8927c61a74183829507ca123c1f3837b08e628cc8608146817303c405c80ec83cb361c16091fc817b0bc405e92b080632dcc53a850f0c7e16dc2d885210062139c35d81eb008e07940228011250219742258aa9030e196c30e8a5f20592dce290804108a529d638d84e694bf1a3452f44e789f2010400b80110a4216c42db863f0a1e00c453a846508a6139c2254b65841e40a42eb47198f42425233cc7190cf129d632d80170b62119491484c3256127f626292b0814b152410792be8063011c020804500ee02945c68ba300622e4a30ec3a505c624dc09a403184c600c213cc3330a923a4a052c06905761874191832f1ffe09346728047014a2fd45e2821d13fa09e435d8495180a12342f88a9e93fb2f1430e8495091a29d232ec65d0d1a27f25aec1551b191b9637285da96b74b9c81180f296af14b41458526969f32fc12b8d0e969b11a47f94a7986ca29e211fc3f9047d2d261a48258968f031c1a34b4382ce359a554c16b15512cc69e58226965f3d1c0ab8d4a96573d240ab8d4c96531914593c473091d2c9620083ff013d2c8e313946084470d44111920715712c861ff82d908592c7e2d08d3a829f0bdc0a78fbe96370ff48534b198e060b3c20c4b17821a51d258ac3430386124a589c60727a12c3e23f8b0d8b6e43ba1ebc8150bf104a609e840702510dd61eb837496130f0c0f74b0383ba4ada57ec35f05b6109256fc3ed08312b6e1ab83c908492afe08d8115209a19b22ccc361214e10b41c485988163171c40780b10bed0196032844a955b45d40504347868e4c2a43dc86b10e2070c43d4aab818a4c2a107c5d7041e176a554c16702da35a2552c28d22592a867768549086a0092544cd871b8e4e6c6b84a818b16175a40ec08328410de685b82032675036606c83791b5a20746cd4a01872e280206cc37901b129f6676804f19f929e6101849694e3029c6774a6f860e0a541f34a6d843229e20e7c663039d299e2d8846494cb0c94194813d0339298ea2580ee94c3110429a92bf16fd297e26492b094b70d5c1af81f294af0a4c5224a5588c20a6451b45a98b0609ac2d447a38f4640b2522c017012928fe1a4903c9473118421a84330a4615ac7b9861e946f28842de4a258c82123a358c6b10d6e3dfa511c6f51215288635a86bd1efd135e05784bf091a44e43d787b51fae1d2c80284d6943f0ccc192824c943b16f42dd869d0a1e3b1a279c4f3252d286e3129282943303849654a15897a11ac8fd443f8b1610fa507c11709711666378930689c716b40078e0702ce00e42cc8d0524a234ec8f08b6727ea13dc2714599801e283c7308e0702ce476c25e8b6718c61662507ce0702ce04bc25f818322ca476c68244ab815e12aa2d6c5ad141e370a2d6ca151a7640247628517001e38dc84a87b70f5e20143b38a1922ca025c69a825d1e0a02142c1845d0b5a3da4843844d19223d7c27b932516cd28660078e37142a34ec8048ec50a2e42543da9005091a053450c8b6709ee46dc6484a19829a003c71b8a151a7640247628517212a1ed48029126942b28545078dc3142f469c0088291012e003c7b84a1596ce283c6e1800f1b9a38da507c157014634d24a9c44d12a5283611482e094171c4c3744a09a09e42f484a49ff898611924fec475256127ee75d819c93df198c55849ed8d5a4bbc241925693d303fc09349e78b0609bc85d49e58bb6141c2a444578566486c22b415f806a057c25f923e92a70a2c63342138566084c11b8fb3013e0b84008801b176924de49b82d1059a28fa49bc9f705a627ba422c9eb00de)))) (q (q (ReplayFast.packedGroup 6 0x309e05d841109cd308e3248494983f247406488e89447288c488416382c64b3417c4a3388be00840a48a33028d306e3208433091d305e256885725b6241260ac4351e1d30462bd81f296eb10cc2188b74981f139c05d4c0b886a06fc0e088ed12723016323852e97eb1fdc2f0881e97e318ec2474be5886a18e42974be1886a149c2978577269d2f6e4a289490de6251a149c023002e18fc1494bd3879a403250dc06f0962286a56ec46107fe2b7245ec59f117905de0bb817908524bac1fe9382979b005c0494bc5918a230c37f88c0946713c482245a5926616944a347438e8628ca184c4350046005c0968527061207b2552c43508620c9c1af854915492f0e37c8934863723a447586f911dd089e48f891d0df2248a110c22706360882144c289037e07044724bb58aea139a5d7ca2512392e9e3479272974715cc2ec4b93881e40c25c3c8cd05a623525c2c8ab0df23fc44564b7b96fa2dec4574b7d91560d7c4854b7b8dfe22b25bcc4350862242483588a096ef10d4218893120d6229a5bac4ed09492dce49f855d126109e62308435086209e251bc1e1048d156e51b855b12892dbe2a8855511552d7632c86891efd124e1a18492964318e42964af1927e1be44a14aa5928a24f42adc55b1155295e23085bd05ae139a522c43508664d3c2969154944349fc19a81268e03118422f83631d3210a2273c4e7128e2514380890a91b7220c43f86ff110121d646388c10df2230a2b2c5650dfa1c144a647c98df2236a3d1c5751295197632e86fd0e06253a32ec9490dee251a2b2c9130df22432273c4e712221bfc48644e78e0a1c0c4a5436fa4ea026a117d37f09a902ee3e484e70a9e197405d822f08c210cc6028c071bea16ec2de852120de28846cf86810d1e1a246488db104ce291446088b5118e0aec2b5836f233222fa273c4e7045e1f24669802f1be219746fa8c07180a10c43d180bb08c210cc2dd85bd0aca143c958868916ca37dc60d843a8f9321d415d807714ae028c32e84e71786357c36d87c91921295e15d807709ce197405d846101462f0c6af85bb0db6143c0e48c908cbb295c12b8a57017608bc01180170cba143c28885171be243dc6cf465d845e139c669802f14ae007421d8fb3045e139c2cb84310cba1ebc7f4822f0f46139c6698c07180a295c05d801d1bc62dbc6e293531bee20746c64a5789ce08bc0ae88750152334a43ac0a702b9139e43a84e7045e378a522c15d0176291464844e790ea139a522c42b1c4521d6053815702b920ee1af8b2089cf08bc52291ab09f102ee11784e71076378c43a8cd3148a02ec27c4a459b1a2d748ab4875886208bc41d8dd91bc6139c00e913f1bd6026c05d818910b736345ae90388177065c22f80ba9077029c051815d09ce0a3c0ab82571abd1d6622f92db09e91ce683785b889cf20ec42d8aef086a295c2188fc305aa21d43ac815709ce028c6ad44e78eb2216c577825d006a32440b4808d0e721ecc950847d0876143c21a8a5708623f0c16a822f08c2008c00b80210afa45140f982a30b72412407984e690eb153c21a8a451152157c2b1893110ea24fa53ac07f0d15297e1598aee94af007404e82b310b5291621a85570ab215444568875114d28de2ab855911591d6642d8157045e216c41d8c91086a00742188a45146e027404d8fb31f8649d46fb81ad0356295c2e2887d10be2c2476588f90eb20e2c4734a57803a026c442886716123b2c4808759071623ba522c85b1483118422f82d715e128de117885b107610d400e8431013a026c7d98fc31bee49d448485c5122521d631c8b5690b720ec0ae82d3014e10ac0ae822f0152334c2288a411be120ee41d885b02b920ee648801d013a055c04d82d7121606b40d5886110fe3b2c58487591cb51e8e11784311bb2029c051815d02ae351a370c2070a990a4e32181f2845f08bc37082930dc7005c04a8093234e4b52370c22f148a0a4414c815d08263242149c22f052620ec3708461003a291414886e3114236fc2bc8573013a026c2dc82031fa22a0415c46e3845e291414888748527005c04a822f0dc20a4414b815d049222847b186e31ab508be52f86e1045e28dc14987a3114221d69ef815c8f471b841178a370526057453a8a5f14ae324413d88b703ba237c3d188f1072e1b1448847a3992200743d181ef01351e8e22f802110ea0ebc3d1891094af295c51b429388c2117c011801708564b3414983cb07720f4c9a781f506be10b419b832d0806287c34d85231efd0dde1af837695130a7404a422fa01208ba53aca75045e1b845168d5e94eb1b846af90091459297e51b8a5f25a2324252fd0090826057251bc22f02ba1b8451b90d30076145c7f087b71fce02a46924a378dc202a4689422f8dc2005c007809501260974146814d192208bc6898ef113da3b82117cc91024a08bc72e8d5f1f42045417a848910a621643248316845f08bc69280cb1c491b8e10e82191a251b8600b912d04ba1b8c6488aa51a7e0a4c7bb815d146e114452f812d14ea515c3704a758922139c48c4a5f9e4e3eb483a8e590b060b4c8824a378dc632445048f77146d1b8e896916507121b8c0ae92d508a2104c520909b03de23c487391cd146d290621a843110b60b4430e88a1121a41ac2ab89089477237c1cb88f0946f12442738902945f) (ReplayFast.packedGroup 6 0x23b41ad9348828f22bc4a3856300e61bc407282bb08c210d446285bd0342051c20d812d0c4207aa0a3c073115e11842de88c50342251c2b186f101ca0aec9a78c15028e248431381eba62620b43b88bc90ad607f44a041478446124c43281a9110501ce07288af06a6197c15d84350866007421880bb01f2044c03b8911129e1964201814705ae3f144a38a57118a25042b181fd03422f243b587730f3220c40f5934f0c8e487430f903f11061a0447f839900e6197444a41eb88c210d423f841b20361884322892d0cda12b449041a18376302a0a3c8d90226253c52f840911fe0fcc17380f91222100c37486030dda22bc0fd80e506a6193c15d8435128e0b7493a84ed16ae225449680fd0f0a171c2b5894081cb22bc1a9864f0cbe0aec49c856101ca23640fd8147017603e452f81131222253c20186ed0812136c47f82e707e649d42768895125a03f450d83210fa621943b88921179228bc11181a1038607aa0a3c8af01ca23640fd89390ac20d4c15d86f1262a20b43b88bc9044a06ec0e1806f11da2194170845f0042108402c8a190202051c5e690e11105039645789390ac2197c15d8435086203943789315105a20544b481f903fa25042a68fc50b86251c38f85f505ae16844624969927222bc32f856101ca1bc498a882d0ee20d4c15d843508622f2411281c100d2231416b871f1f8a25a2072c939115e10d40118017086203e40898911129e0b5c7e2857d118a07c407249ff82e6491203ac40300e9234e31c8be0817b0e8405e437982ae0de245ac43313fd21ce14792e08187055c0614855874e415a27ec41109f9206e37e90908ff3119c9db419f822e067a3f8c03508751f3e1aa8b228f8f0d84984418b8e36062a33cc5ad1e5d13ce31b867888eb11d4279470f88061c3a02dc69d00b51e1e192948e8e6702143e347019fae4a8a36dc0851dd5195601c8c5c8ca7018485944fd845a4322167c15520710a0e32b93e0833f00e49fe4131886a10c48cd40c5838624ea02dc05b09fa044c05d801d0506100c5ba80c50dfe24a4329865511d20b3c90e88fb11b628cc5e6813110c2067c448865d9f6649d2098cb751252088c3f7891d112212b40b581311b05195605d80c50dfe044c02d82830cba21845ba892909fa194c32a84030852196415d80770db61c0439984ad123a28bc51987ef1122068446d473386920e2489488270f124c2c0608ecb024d1c06230845f0a9e4c7c03e874306120a1c096465d818a0d2405d811300b60a0c5ba86ff1252194c27e84030caa10a41c484b10cba1e2441391290d4f153c34fc46108be055c98f465da6162d1c06084911239195606280bb0226016c1418b750dfe24a432984fd06c20d5c20f886111d212c42d6839722e223ea329c0bb0dfe13f4089805b0506100c07c842b085a0e241a0836106ae2df443088e90962194c8289129178a209c96a87891556236a329c54f15490dbe21a84310a9e156c2a4893e818b2bbc02d80bb02260a0c00e80c51f660dba328c06900de218c1a3c361065b3b2c09540c580b613f405d81130506100c07c842d06be0d845bd886300de016c27e80bb02260a0c201842d06ae23ac3178431086a3f1449f80f906be2dec0fe836110c6156c1a0842b0712251464381bf178a4b5444080c5068e1e343b882d104490a0e4a686ff1291016e27e83630cae044c21a843100b61c04214832d0666100c1fe8add1efe451447789010a9a188431c83971fbe18c202dc4fd06c6044c23083890c3a3f7c2b78575228a19ec31086030c62100c141805b14150a2614488a7113a071444c4631929222c44a1893b11de167c1a281c3029d14660fd81fd11a513f660780f90a32237c31780bb121618747ef85750a9e15bc450890712120d140e181fd0b3e13f490185e9228114668a28c0e892710cc0758c2288db227c037885485f70bec436839d11690bee1d8839b10e5044e05d86cb022606945ed42cf86ae0ff41da842880eb118422f833707fa01d2111c433102d069637c86f51295044e05d8023002e06945f88223228a0b3c476863502250b3e05d8bf1044618b40d28023002e044e3ea8ee30a9e3f7c2b781f30225088e49086f51239044e36584610bae02ec0898939128e23b44578941068a070c2e2881f1dbe1fe4244878905f5044e36584610bae194437a868311d224cc455893d05ca0d140e184fd03fa044c96d892908da1ccc3c387f105ee1a9c28c411391d20d14172847d0ca2005c01080f310c2031c55c82231c26382c3c386d102261e3a0d2c0f9144602ea07ccc2701f215d430e40f981f202ec49c894717e22484318861d1fbe153c2b788af228a25041a582cf03fa23b427e81c3043e480c5fa876a81f306946138bf101f202ec38184350862197448e893316ea3f143168929127a3f7c32a846d16de13f4455914511d20b940e184930f0e1e3439987f30d3e146207cc0bb0e06104421a843308623dec31c8569266a197448e88ab10c224f45ba903f0c5a0d2c32981fd125223ec07c82e707d60e443c7878720e623a45da881a834b309c05d81a50cba49d430e856f2645069661380bb0e06197446a889116ea24a432a80fd0f9e24cc31c9335034a21823e7c0bb0e063f7c4559145069607ec47481c30f9d2fc62198bf098570f0c8b847ef881e1fba30ec61d0d15)) (q (ReplayFast.packedGroup 6 0x2424058890688db10c421a8073065a08c42a68017012a0a3416d82d508c20c642dc8d3b0642016c378809305760e442bd871f185623ec47b80b111f10c8602d88cd07460e4446488cb22120c82196c073003a11b418c84610b72005c04a832d09db13b446288bd118113b62d285a30b4224e2196cded02ae028c6ab431980e60074196831908db0b5404e431988c216f418c432d8af201ca18cc12d046a1a2a173c4350c4218ac311852f126901ce039805b065a0b9c34f854f0de20aec21a8017003a10c4276807f0e3a1c5427b831900de2184431886706a6188c0268683047e170c2e288511f86217a18cc4310866129402d86f10b7e1a0c18c8929128a11b443045bf886210cc252805b0de2219c4a6892f08db188c258811d1b9a352218cc05b0de20aec21a8431047e0c648cc91730b7e170c421882908ee235c7e1893e8633016c37882bb06320c74236822511ae1dcc16b88191186168c2fc45bf80b61bc421a84310daa466436b85c30b7e3c2c2a688d703f211b22dfc05b0de224fc42f89270c46373408e44ed8d3e0cb422884ec88db0d4c23644eda182494a26fc5c712850d4602d86f1125225144a488910c464c4c34183fb09be516c412432d85ce01cc02d869f0a9e1bc415d843508620b8c170845109ee13b42df835124f60cb438f890d1f8a0d4c3118477009a15f4484882d0b8607f43b888150dde2f242fc86030376165c29743518a9e016c21a843110ae01bc1a8871f1f8a10221a8c85706a2153c37887110aea15bc48989090b8a19ea2dfc2bb00e61a7c02d82e705c60b8422884f709da153c37885bf0c5a1c442ba856f0d2a06b442f4695869619ec2e281ad10cd19ee0fe85f710261fec3b7881f044a01bc42e462d8696153c02d86f1086a10c438f862d1f8a07f431d91350b864574336c1ad10c518ee1cc841a8b7f0aec039869f00b60b9c17182e108a213dc276854f065a18b40fe85be8c5b0d2c02d86f1086a10c438f8fc5127e188c23b804d1062170c398913506de23e22dfc69f086614cc2df848f0c8a18ec2be45bf8d3e01cc02d8451024a003c93d8daf05ce0d2c15d82e305c210cc27b84ed086a18b433685bf0c42188c30f8657123d19b602d832d0e3e247c34a84770cf623ca316c69f00e6016c2288125001e49ec6d782e706960aec17182e1086210cc27b84a509da18b42df832d0cda1c7c495869508ee23d433dc8310e620dba2dfc435086616fc38f86570cde187a2dfc5330182153c37882bb086a005c21980210cb21c44377861f0afa170c51c851f0c8e457415180f5078616fa336c69f003a1144039805b1ed604946d782e1065a1c7c04d86950c1618b4060805b0de20aec3f784971ac60d6c2df84ad0b5a19761d1839111b916fe47e8e0d11d50cb633a832c89db153c02d890b09da19d40d6832d10c115860d6886089db242c1a5805b0de210d4218871f128a3f143119313127a20b441881fd0ee21cc4112806f10c2049406084ed076223ea276d17107120ef451f88e888370d2c1f987a906de106c47e846d844a414c23b436f86960dba20dc34b063a07f458c839111f11026486890906a611dc0fe905a87e720a43b78477044a07f449f439980de215c431834b08ee20c4398846d06df0fac1c88b1885cf01cc34f82e706de228402d88ab0a9e1bc415d84f7073222b438f8623069e19a402688310b861cc489a889f07630fac1c884188733153c02d86f10e2215bc45888a90d060fc48cc436f80b61c544588683084222ac2a786f1003a08fc44d82d71132168c69d839b0762026c44f81ef10d50b9e039805b0d3e11842de85b92912447c455854f05760dbc45082e7035621aa1b7c05b0de20aec211871d0e2a0b5c8e588ad1162226c44e862306921d6a173c2e7035a2132190d1710e3d0b9e5178a19114622741d192db0cf215d445284ad1159070644e83a31141068621a8b2081cb0dbc2ad8563127901ce45780e5127206840e080730f3e157c4a340738382039449c8073129622bc0e192e711d907060d080e5127222bc230801705ce231404a85bf0382251c2d08d9b02ae028c5a742e78342039449c80731296195c457846108be10d421982e7038623b4175863d25ca451430f83bd0e221a6a173c1a101ca24e4039894b115e0b9c47692e5228a0f54210888303562442173c2bb068a07ac3b5876d0ede1fdc3ec87a90c660aec21a84330ade251c4a0880f1f7e207c46c85e10b8a0b5c05d894f122219bc81f87ad11fd07ae2a7821f03fa15bc4a041a180e6252c01180e5002e07cc31e835d03e24f1c0d0867b0de2153c32b84350866187c34082bb128e07ac48882e10e22253c21a843107e245cc8cc85c31f8625020f5c6f105760b5c38988d9129e0fe48bf41a180e6252c01180e5002e4b9c0f940e580e6252c23084350c7203945ab81478b7a149a072c7a300e722bc15d835301ca01cc378814711b207ec4a382e105ba158c2108423239623b4773882d0ee2205411280690d1615ac4a085c70bed051e03988af06a6197c15d84350862251c2b1814705ae244438f8fc5081a25040fe81eb105a1dc45e48225037606820f5c8af128e158c3788353086619a43108627091e24820d0c8af03fa158c03986f101ca0d4c15d806900de219427b915d024a170c06086ef226a11fc47f94891c12) (q (ReplayFast.packedGroup 6 0x18940d085b903ea22bc4a388ed127207ac16881c3012107d62308625034216e432b811d00e610d4219843100b61c4438e865d00ba04d431781f50c3e1884337868b00d219b42a286310c66229c4548b6f0b3e3d52319c69f1212237c53f86328d3f1a0c02d86f106960fc458c87a50f4e41e43f392190d5e17142cf89308cdb118400b801d004210c41078aa10bad07d6039846108be005c0fa869a834315d40d0462f80b61bc445588e91292242c1a2862f0d060fc420c87a90f4e1e2c3f382f70d5e070c2cb8be51265197632e88ab059a242a32ec2d105a62282319c6330c5e0d1402d893103fa1c4438e82250c62241c3b783f10f522c62319c1c30b3e3af20f5c11d115e251c476893905a20d1431981c3192e07aa312c11d0046005c0f98639003a1894345853100fd189608e8023002e15d40f942fba0d60bea2f9c8c1075a23a22d2c01d224115861ff824288db10d460242db886a10cc1758ca08463005c0fac3c303bb024c14f414f8cba28ea098c6570cb21c7a08ec13100b62bbc00e843108da0474229857b0e3e19640a78daf14f2026a0a7c46d0ac204c457782030c4a11b402d8431023a114c2a785790af607d416d81bb09ee16940ee814f0461169623085b9086210cc2528073002e025417382d30b4a34b2173c90d120a215c45b84b105963d220a7c62b00b61bc40a78909121a237c7df92791691053e3158fb105ce24fc47583a3029d0b9e315805b0de219a4768882d11ce1fcc7df42db837613b40ee82db0b3e08c20fac46d0ac210c408e84530af611b43368aef040601cc08e8245068204c402d843108a615ec23085790b720b9c236871f081a153c27b86f10cd220b440a81f5049e1bbc2e1804d0be6167c169890683eb209c3f3882d102a2bbc1018073023a09141ac83230262016c21884530af611842bc85b905ce11b438f86590a9e1bc421a84330c9640fc30f8681277e167c2fc86af05a628ea08ec46d086210cc098805b09ee129457782030c4a1bc4039806908a201f40fa8247064a0d041b383590e3e0c6434f8685268e51342cb86ef0b861b5c336811d160e17ca336c66d121904762ab892711ce246c08e885e8daf2514494886111d2047448e469f95de080c039845103ea091c1b3807d08da1894098805b09ee11842dc869f0aef15dc17d89448d3f10c421984a50f3e1a7c36b8933120e1a9c1698f468daf167c2b0c56112151a9e49a885d0962249234fc431086612947c68fa51f3200ec24e84830f2606b448242fb8aee24f42a9893283eb01f4228846d15de080c312813100b613dc0398461086a005c00e8021267649542eb86d901361c440c482fb25a21a7c2de81f503c640741f39341024606020fac4350046005c21981f5270e48da34fc1bb086207740f0829505b615dc118859f1f1a37b47d28f791f310bee11c81bb08a211b457782030c4a04c402d807308c2007438f8659081a42fc04d818905f607740f085b905b615dc118859f19563e6415a82cf1d3d0bee577801d00e6103404d90bf22e2196403e813108c2117c00b8021012a16f434f814905f6438443f469f8472005c0c2818703260ad488d8ac285f7117c01082fb029234ec87085a310d90b6e49e890b128a24cc16d88e88aef2dcc2a88557126911b6098805b15de080c312807308c20ffc38a85d70571051e16585a31e920b3c742413195de251c0a382d3122204c438a857682632bbc2308131040618942eb414788c204c42e1894715de080c31285d708da15dc49c81a50af2051c4324625886a10c4312446d886a10c47e289410aa215dc37887110e2a252c23689108aef20ec07c413195de10d42188fc31282251c09885c5129e15dc2f482d301761c544884577803a01cc577843508623f0c4a08947026217144a7809b0cb2017453c886524ea069638a81ad122104c6577843508623f0c4a0894700e60694098894b0aae15dc0d2894715de080c03982cb05a6231448881e106be15e412341a5928e2bbc1018073034a0b4c94d8910834b2bbc21a84311f8625044a389390aa211842dc820300e63d6c7ab84ed0a2e4ea475f88ff03ba23b42bd894b034a42944a741a5834a0fdc343943123691a5638e81128aef15e47ab41318aee04c233dc43508621b82103c2070c4b15cc2a442c3970e0b0c162890a8b8f4b440c145bf874628fa1f6c3290672093208ec0c702390cb6101929a863318bc31188ea85b7154c76842439412429a11bd121013908c649c8907126a3b4447240f981f2016c488411380b6044c4a7414780fa1a2a039c6a700e504c62308435034218e40f0814680e701cc18c824309da0b5416d832d046208dc23085b9057604c402d86f109ee15ec2b9871f05ce176489a83ed0b3e241c468893512620d3c2e3804c87db016c378890b11aa251447d83ed069e0e448ff424380e60074121832185b20272121c32100e60cb41218461063216e42bd84e701760aec00e843109ee026c0c485a5199e350c5958f791aa516960518dd51bbe44fc6f3432180e60cb4118846106320aec00b809505b60b541908131928e24e448888d901f21bc409880b1128104c607c86f1086a10c4098854d1296170c236c625069e0132190cba300e6005c04a828d05b60b5423083190b7234ec190805b0de20cb411882bb086a10c42a6846d1216) (ReplayFast.packedGroup 6 0x10c40f6894d0bae1a0c2e28f410ca20fcc697884300fe1b4c96d8f4b093a24aa0f6c0910342252c38a805a83430544072854f012201cc1a981a1017607b418c9313105a20c43b88731041e01bc112831d03fa0d1c38a81f902a2039403984610461083e072854f00e602440a881a103da0c6498988310e6220b43b88353041e089418e81fd05820d1e2b5890911ce24f41d18b18858303942a7835300e602440a881a103da0c64989882d0ee2083c11281f90176118438a82318ad6175c2d28518841f083c072854f00e602440a881a103da0c64989882d102a0d4c0a781bb00d20d1c18c80bb0a9e1c7c05d84f7024a49ec060823111d216fc48542318bf201342cb85c308fe1bba107c0e50a9e01cc0488151034207b418c9313105a20543b880bb06a6053c0dd811d086a10cc4298861037e15ac427885f03fa089410787150732215c81f83a30a3e08c409a420f90be218443385c50bed07b6039809101ca05440d08353029e06ec2a7894711da3b9c314856b105a25043b8881503fa0894034806f10ca02ec27b85f9009a49ec2cb85c30b8a11fc377894e8343153c37884e700b6044c476840316ea18a42b5892d128207f47f6886500de12c482a414f82a203942a78091023a01cc0a788af11da252c2b5894103fa2f243b687730f1220c491c91b507121bc421584e6829f05440728091023a07b402d86f1029e03942a78091023a068445588ad236a07761eb882c8343016c37880910632053c0a880e50a9e06848da882d0ee220545e481fd0a9e15ac2fc893c83430d1402d86f10a9e25142b5893f03fa087c3b687730f12206417b85f507120e5c2e288fd22e225320a7c11d012203940a8814f03da0684378807303b907b62a7889d11d223b44758477105a15ac3b888e703fa2f220eec0690a9e0774456894b00de0d1418c88630ad624fc09281fd01824a120eec0690a9e4c1c8da862906920e2441688270ee21e248dd80c103ba070486a8abf10990776034854f00de2f240fe81250ad6217a0d0c0e50a9e024408e807300b603e408988af11da252c201806f0b3221920a7c0e5029e01cc00b814d012611440b58cc2829f0544287807301ca053c09a8451023a01cc01180171a0607b4968825d041d053e1c480730342165c0a8807300ba03942a78091023a005c00e86f103ba148c0a7807f058208843b9883106a223b48da894a86a30e2418c86b511d60e5c1d188fd16362432160c389038201d4853414f8b2e053a107c6311985053e08e8023002e07b41c4809100e60a84049814f00e62ea408e8023002e07b40a8805d01ca007451c8aef0b4a026c19393d283bb054403986851a05054608e807308c2008c00b85b903e6077414e815100e604740ee809101ca15f421a801d08620f3c07c871f03eb3f1404e415180e604740ee8017012605420eec023002e07cc23085b90c5d0546011801703e6118483e40e58122047403984610046005c07285b90e8607cc3cf828903ba039408e807301221d0c0a88023002e07cc3cf84610b723d5428b88a7126a24e4499847710621cc4144820f03ea241c09a836f078623da107c0730122047407287430046005c0f9879f08c216e4107828882a3047407280910e86008c00b81f30f3e0a2423085b900e619740a8820f879e0a720a8c11d002e197407280910e86008c0f9879f051211842dc807308be0084049887b05420edc0a482c081cb024408e8461086a10c4072865d0612016c0a886330a92151438a820e8613047445782d1128d0546072809102a2047432e8017003a1a2c03f836100e610cc1848425272e0ffc20187591f7619bc4558351128d19be16882c511350c261e78308848721ac168887e82a3005c049811d003a0394345807f09ee4b6c21880a71bca374c6ee849d114a0b4449440e5812201cc00b80e50126090c3378151006a1894088869e8cdf024408e8435086219ba121c11d00e610d421886ae81cb0474121830900e601742878091086a10c40a683cf01f204c40728a550d2a1abe3378dba8d2b097431840e58122090c08e8309079e03e438f83c3029a0974287807308be10d400e8021086204b429392d10c061a540a584f1242202748788fc501ca18c46dd4695812203e4312871f003a1fbc04d4631806a4632184c4610b7a0c220a8c0bb0226236c51981511d05090e03981a1048601cc02e8091023a189408886310d2a18cc6dd80350d3f10c479e84f71e8e4f3c7a7469588c210d400b8433004210c432d85490a8a0ce4193820f024e1b648e080f48c63024408e8435086218c4337c6330a9243c42a241c1838222ba335c1a7112518ce2ad88a9127a158c49f4631848601cc6dd8035029a028c27b8b2f23c23d3a121c073026a024400b801d012602540d0814f0c4a3aec1214625823a005c00e8a74829f1c7c615814f0cd50396072855b1151068621580f88123047404881a10c72005c00e807f0aea14c20d0c0910aea1a2a048c0910712047403984610046005c2dc81f303421894152862f89da0a2475e462580e60474011801703e611842dc809107122a220f5c1eb038623a42cf88ec83eb24e447283a3120d07ae457859f1155068608e8091071201cc32e905d0d29024608e807308c202442de934f11a613b41448ebd0cba1c7402d81eb0c39024608e807308c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x854168871b00ee13cc0d280bb02a206820d2c435086618cc3a1865b019218fc82041a180b61c6c279807701761e7c1498b5d129a19b40648af10b8a3d5c8048def00b62d743368caf0e36007412b8fab1d7629045e98a4482a30b4410a85630c4e1be43cf829316ba032457881fd14d24a2c0a7c867095a4b6c49740c9886a10c43368544812310d421886810d1e08fc47e88d707ee464a03ac461086a10c403a86f1012203240a782d9040e17620a7cadd06be10b2064c6f100b61c3c064814f065a047400e8fda829f0074190411d8f922352064c01d0642032207cc0f909be252207cc5c90b9624f2064c32d00b603241e883bb071219ec38780f9128a24fc4a688d711fa230c2e281ff055503e67f8805a81930d7c00e84270139024602d809111623f44443922d114a03f420180750de2485426d86890cb210d421988ab17a63fc444e88ad06921f4c2f8874300ee3e5a048c075170a016a045c6b1053901d602d871b017501ce7a485171d6d01ae28a85171ea9016e03a80f90122016c08e8073086a10cc00e843109ee1294045806b0e3e03242cb814f0e8606940a88f4703ea15f20a8c151034207042cf892d095a252a0e0c945095a24a20d2c4330c92123a0d0c9210b3e24720a8c433126a249435384ad102e24620a7c1e908d90326045807501f213dc048805b00e6118421a8017086603241ea8093029e16e414a86470b22123c0898483028f240c0d58876822736dc0518d28819301cc02d809100ea03e427b806b0e3e022c12e846108be10d421981350192044c7a48f450b72373428786471c56072481f91831b6d044e064807300b6024403a80f909ee10c421984a508c2044c32386490b723cfc7a884831229044e03a80f900d61c7c219805b08be10d4010903f091e0524841848301c321640d68902819310c4039809100ea03e427b813500b6007408980c906520c940ce809a80d7022c03a80f909ee04c4048805b05d601cc230845f086a005c219843106ba18f458287110c3e16e434d83bd026a0c4c0708093239a4b041bf806b02273cfc7a48f51083a3a12035c0750d5a01aa070c4610b720a82045c07501f213dc048805b00e6118400b80950b7a022c38f8b0509da053a045c4610b7a005c04a807501f213dc048807302260384045890b035621fa045c1470b4636f47a48f51006a022c8f0414790da06ac45b40e1822601d407c871108c216f400b8095086210cc27b84a50de2024402d811d00e6124c07088991186230445d88b711720d2c3118563158212b40268f491e7211a42c0859f0fe200d426740e1823a024403a80f90e22044c23085bd086210cc27b84a500b601cc00e80e106b618940d081ad109a2184316809c81c3024403a80f90e22044c23085bd086210cc27b84a500b601cc22f815101c206840d683a710c204d41df8c33034e051a0d0c90b0b460b9a0a8c11d012201d407c8711022611842de8017012a016c039845f004600840c38181077e052c98480d90c4a07c42a7856b02a206b4450890b00de10220a8c84d10c218ec42b411380ea03e402d81a5122221940d581a706b6220c981889480eb016c039835700ea100c38a842c80eb118402d8075079216f41da802108be0f2c0a48a09012201cc21881130d3613dc0a784ed182a0b6c228925518fe30946388ba9103a31b20a7cdbd1e923d44072c03502d6478203ac05b06ae0bac08e8073086a10c42128335066601d456e80590c8e18f42a6857d0c4903262308a8b0b71024602d811d00e6197404888ab059619bc44c83ff15b5024602d811d0cba0d5c03982c705a20afc46088d5079229aa02dc11d003a053c18481a100b60ebc1cb824301220b442f9815111f5024608e814f0612068402d83af04860e5c1d6801d1132054444f405b823a053c0d0830900b61bc4072854f012207048da88270f1219740398435147e4c1c06081bb019228240f682d10cde15844268b47114607bc69d81eb0b3a229a0f7c461086616e428f849483db04740a7865d00e603942a78309012207040648a0900b61bc40d09307037646d44138789086a005c219801d11560afc10b81c311aa24cc2b0807f10c22eac5d68b47123a1914297861f0b2e1a0409b40c980b61bc40d09307037603240f688ab058e0a6c46041ed80b61bc498381bb05960b4414d88988343227416888e88193016c3788a3f260e06ec0d083b707720a2435182430c8a032460f82cb1171068602d86f1260e06ec23081a1079e16f406c889905a223020d0c1a10485070645682d112890686010845f0292016c3788a3f0182039a0a8cb090135053e0728091023a01cc0a788af113a22b40a881a107120ebc1cb886b113e0ff4853884d034607bc44341a1823a22ac45786ff0a9e28fc02d8073026a1c544588683026e059c2d1886b079e22620a8c0e50a9e0474048814f115a22ac45786ff113a0d2418c866910621cc402d807300ba04c438f81c1114240dc56f87ad07de06ac0d6889b113e221c435884d0f3613c45328496829f053c0a880e50a9e02440398431034225144a588eb00b606fc2b588c303da1c7c4868b75074624ac09a822500d201bc43184f7024a3ddc0518ac0844b106c1e1820f835622020f6c091034203940a8856b127e252c02d86f111d60d144a2854f023a01cc2308017003a) (ReplayFast.packedGroup 6 0x8e08e805b0e1a1bc421a8431004624f44a480c907e2153c0e288e90c5246d44128827106241e43c4873103920174176832f11f61534343931080bb016c474870d0cb604743788461086a10cc84986b10c3e18fc4998fbd118207b447d81a9263a176c33d805c8393047402d870d12920fc437880590d021a3c36a88fb0b861eb433d865c838b016c38680c90a9e04744a483f10cb60d3c3788059086a10cc21882eb0c86187c340868f11f60714412883120f21cc436a816f0b863f0c16141c58cd2189c127891c82df10641c781ad10fe0f644304023823a016c38686f1038a07c40f7816f0ae6008c477889d07e215ac4729315104a06ac0d3907910e222240e481290d0e2372011c56b0de246d441387890ae605bc0fa811d00b2008c00b81f303f202541718289260e46ec6c8839f26c507e60fa811d0de218a41a78435086201747e1808b8b86013202ec023002e07cc32d805b00b210d421982e100ba424c04541f585a604720e9c65d06ea053a0b7c05b0e1a047437881f5104a41e432d8643086a10cc175861f0d1e05bc3408431035606b40d381f907b2219c0e986d5230a21420fcc681110a212c43481d306b604047fd886e828f124c111884a81c3016402d814707b203820fac05b0cb6190c21a843305d6187c08e834f0de209643348627049e15ac48c41ef838a047402d870d0de207ba0f8c1c5023a016c38686f1019207be4a182d307e207bc47381ab035a21f41ec885e83df0d3c81b83a1071621f447c8129034e223a0e2c11d00b61c3421a854f0aba158c0648b77115218fc293852d0b6e1a2c16981e30d7622fc11a88e7073e04d208ec05b0e2e0164485890d023a153c2ab856316f1047602c86f100b6242c386891303e21c5c48681f5086a10cc0e2861f0d1e23c408e8843105207bc33387cf182d071602c805b0e1a244c38b890d12161bc4320863f0c86240c48388df1692209441687f720f21fcc08e88f103f2242440788cd263a22dc0e28fca83f31bc402c805b0e2e2434485864311be18fc4838b49104e1e241a4855d0c82240c31081f90cba22840e18b31157246ec0348ed510ad07e602d870d0ae603220fac2eb05da237c47883490c520474421882915ee19a42a7855716f1047634383f7086a10c40e986d5023a23320f8c05900b61c34489890b08c2196c92a89090b8a328c02c805b090607be60d890283db0d0c1c587ad05ee0aec3ba41c9839223a20f4c2030b49072647781c1886a10c40e986d51192170c2e28fc311cd06a602c805b05860b4c98e88fa834323ac1cf88c282ef189c470416f87e20fac480414f85920b4c460411d8b8617147e1890880eb0cac19b842480b3016c38d801700ea024c02c805b004204740a8892310ee100c519814f0391047636580bb002e01d4049805900b6117c010811d0df205bc1e683bb029205dc30b904910ee03cc073417788662894113416f802e01d4049805900b6117c0108151123e21dc8248ba701de05240b741519836016a08ec05900b603162198bae80eb016c00b843300420f4c08e818b018a1b8c03a921d24fe2894079411d8e36016a03ac3d308be0ff4200938280b311f402d845f002e008438d805907a6062c06286e3030a43a40bb405988fa016c00b802100ea417c0a780ef066a016203ac01700ea11f401080f5023a054443f81a910c1054602d871b06c2288208ec01708fa008407a809300b6117c1dd814901ce01d443f40f991d206fc460407580b63fc403a40c580b61c6c1e9818b0dc6061a03ac1510a9e01d4168805b0e3601dc23e845f002e0084062811d034223ac1a280f903d6218c1b0927f03821eac50483d31fa2052c0f441eb80de2ae49038220838301d402d871b02a2153c1688077018a04740d088eb03820d1407c821508fa117c00b80211fda49fca318a0907a607a644081c981ea039a0e0c94d0382235c1a282d100ee02ec0e4878d0ee2087c11081f903fa01bc57888630cb60d8424b41c98c6a0bdc55c8389255e218a0e0c34505a207ec1fc85c9038103e621a843106660fa41ff8add0806235c2a681fb01f20706156821e8343016c00e8ebb029f1c6c5e9411d80b601d4168871b00ee05442a780c501760d4c37c81a10382190c5ae814f121e04741ff8bd283831c6c4778403242a3f4491684db0381068602d871b01761be403a82d100ee05442a780c5042a118421a8431034218fc149857d039209742dd818b03d23f140a78885075620820f4c01704ba025416e80d88393153c38d82150392100c3879215245a507c26d81e9095a128c45d836107a210a20f4c6272252243c9458825119e0c7c81984a0839302ec0a788c72252243c41381c90239068638d80bb0df2189c03b80c516ba053c894890f0342209c08e88c703931e241ff82d715723fb4433414f8966053a0d0cb5d0df210d4219928b104207f41c98af11202196c347861e818b1c6c05d84350376412c0d080c50c7e14bc5ae85b7063606fc43a41a1837610d447581c3037e24d4461863f1cad054603a82d100b61c6c03b80bb042a13cc0d281510376412c0d0863f018a23ac0e18934818b06ec825871b01760d4c37c80c5080648547e8922d09b607040e1888d24da24920e0c88924da238a062c0c5063506860dd843516ba14b418d81c3178624ea0a8c05b00ea)) (q (ReplayFast.packedGroup 6 0x4c93b42cb8b1e0b2a18dc155097e510a07cc0f915410c662438a0e8627055c668430982ae343a0acc1571a9d034e057815901a50bee0ab8d0a85ef1adc2dc42ed8e021f6a174c03d1a7e46fa173c15719ad0b9623c878085b750648f542cb898a074a163c6ad192105be0b0816e85870a548ee42c1852a4a3a15fc1151ad90ab60ab8d088557089c0ae841502690a4e84d90b723924b640ce407580ea04c2144c19115f909e61ab830e848b138c09a42438d5a427211fc0b71d5a078a11ac2f5090e045c0674231805e00ec68442278826320a112c16d02aa33c20a9c1532151075e143859a802f005c0eb4223802e0dea110c01714cd084600b9112841f005c205420d802e0832105c01713d1081600b820481ff005c07f4207802e0ba20ffc0171fb107ee00b916683f3005c75541f5802e45f20f8c017271d07be00b931883db005c84641eb802e48a20f4c0172455078e00b918083c3005c7fa41df802e3f220e9c01708c9072600b8fce838b005c0ef4025802e00920e1c2952529002e13082a90b0a002a0e0c48d09a504ce1b880af026506a600b909b1fb204fc8b241a58d320e120d0c03b14d905de120947c82df161425f837102721b220a8c65b28b1053e95e8fb2828f461c556412982ea3faa08ec359062903f610182d5048903562419060819f035400180ce81f3005c10582110049038600b90db1b921baa064c4bd21e9031e7b18f4f043a086c75c40c58c460d3c334883d244102ee2b186b481632f1c6e68bf28123080c2ec405d891a120c727405b8652430a02cc1151c9d008e6ff81531c6d00866fd8161026900766b98d6504ca359a00bc0590162242c02d805d012202c44a280c50a9e008c05d8059002e007401084310df625245ae8323065e01dc55082bb0cba053c51b8576818b153c21a84310c1218fc17d81a48163024402e854f004602ec02c805b086a10c42f8856500ee2d740d2863f20d615da048c05d0a9e008c30e405d80ba008c02c805b018a031c46f890701222fc4824890310ae3f7c32e80b11141024602c805d018e237c1728091004602ec02d84610aca24343448fd10c9e0d240a8888b12062dd448280fd0fa612b426d91290e5e1bac41283e9081a09e4749878f119a15cc0fd88a0818f0314048805d004602ec02d870505a601dc0638fd116ba18dc33540c785a6008c05d86fd00b2016c2b2893b11de2fc4824892310ce3f7c05888b0818b024402e80230176016402d8461086a005c219801d004210c431f80c500ee2d742b2865717e241242b48f7b0c3e03cc2eb807f0d1e032437e88ef1246219c4588901018e07ac037838b037606fc66d8cdd08fe0a3c46340c9802e0084079891311be240c42b89091142031c2e2806f19d1031602d863f00b210d432e82d3059622dc0f08e5681230164485805b004602ec04889450df625247e881a71121024602e88e90046016402d8bf120922474430809112663f7c32e88ab0163070c0f5409180b64124430802317e2247431b865700ba23a402c843508663dec32e88ab00ee07ac30f81bb01f216dc23f405d804602ec02c805b05d6190c5ae805d1216252437d8f2b1289017602d864305d62d7401180bb00b23cac2b2402380b61c5c01180910c8604a4064811d00ba0d3c37880b107e203140d581ad028e0384313816f0b8a01320b7c16f02ed04a629984350a9e156c2bb81e30a5903163d290790f5220a408e83f100ba0d3c011805b0de219a42fd86270daa171406240c98122047402d805903a502c6048811d00b61c340d581ad110a0f64433409180ba008c08e805b0e1a1bc4048894911de155c16991b510621cc43d6890101620fbc44b812903562212058d1b510621cc43d68901069e40dc1d081a7110a04a444b409180b6024402c865d0576118438680230a66175c0f482c281230244058811d00b603240bbc8fb0356069c43f81291121032602e8629023a0d3c01186f10b8a14a2058c11d00b623740d581a710e204a44444091823a0fc402e80230a66016c38b86f10d0e02c44748091038102c61a7843507161eb481b87a90a9e15dc3c5863f0a5a06ec91c4091869e210c42388290e621eb420c88e9071e06b42ab887110a619a4517817680bb008c08e805b0e1a1c5c3788945129a0b4c2e283f100ba23ac04888fd0d0e4bc43d64091823a016c38b805d0e1a253401189450b8a0b4c23085330bae1bc421a843305da1a3c06483c5263a235c048861f0c7e15dc058893481931a3c17688eb06860fc43788461086a10cc0d088c308321ea43d2878b20f23ef436a89350bf618fc17b861f037631fc64788730a5d017602d870d0e2e253401189450b8a047416986f1086a10cc175864300ba23f434783c10c3e024619b838080bb0fc434386d5108e1cc40d4834d10c60f641074023823a016c38687170de2008c4a2894d127e0b4c064854f012201720d4c419071e06b444083d910c5017602d8717004624fc32d84350866017447582eb0c86187a02ec05b0e2e008c49f865b023a2514169870d129a1bc421a843305e6017447e82ed21261ac430f863f126a06a498e81a1163e230a0d4c02300b61c5c31f8935023a2514169893f0e1a253402c84610bb6235c33d85c905260b8445681c31d7d01761f8843508621eb434387a520f24bf436a918511ad) (ReplayFast.packedGroup 6 0x4e72376c51128b9138e85884e28dd7145c84a45fb88c608fa261c4c31a69138e0f5859487c7123492b9094825305d409440db87c60f7c69c80e901b6138a2fac1190bf6500a094c1290be91b9e23488b28dcb25641f98a3c8dc709fca4a46e19d6e34a410d8f4682170bd4140821b02151b662c191d124151b5e0bd916484eb11447ff82748dab0fdc7fc4343997e333473a8cc0817f0d0c05f45018a02485a358c6b108711b4e28b81c08d931134a2b46b588be346a358c7e1236d09b613683ee8d5f33a468884ab1a7919063208b268d4f162c2b7857515023a4c38585b88d47451460842198cc608620d2d3f3034a074a34fc7e3100a16ac6604129a00e04a234dc607221917ae32782208b4f1a942f585a68c7f18fc0c242758b16074c2fe835109f209d47ae46998b161a5e27581d28c7f162c7fc83db0b71140631f85010a591a565b286eb0c5a0ccc814468f829a4762345c15502d6362a344c48308bd1296356816d09061292062c55301891176289826b08b91a1e08b811b19751a066738dcd1aa5169666a85a519fd19ee84791b68cdf200c802831a8cdb1ab435291488cd7092c390466782d62d0a32ed1a3234119468a192808c9f132426592b124090e6e5b8864b0fbe00148cf418b8316269a12ac7b70f6a1ca4802825504b60e6c26c464b96e209bc62487e28c93145c6004645a0de48f2321cd8509ee363231ec75d274518ee2d4908f13cd18d627b8cd28c6746543d741e78a2600b410d81e68c5f09c468a431da78e0c720c8c3cf0321086601d821889474944251423582e608d222cc05908b1118603484608c5b118c642440b88d2102a082c3270209189e264929287f307b41fc43538b060d4a064c4670191037630680dc8c4b1604523400b88d2002a0d0c5e7034118760f586be8c1f1ebc8ca8cc08bf712743e087d1259117d6142808c8be7046c08b8cd6819b045c066419fa67a40bc0cf45db8a2a159e01d811702ca0bd4244843d205e033a276c11709d9086610c85150ace1cb421e42c18a420b022ecd37517cd172e2418ddc8b9304d4354815c8b370a342cd44ab850212340b984aa8b7f12342418e0a8b53121c5d944b7890612da2d2c6a527e91676300860d0a5e47e22cccd7d04ca35ea2c8c71b05c516263b485a88b0f015c04d819b013a42fc30782b88aef09f477b456d9d9a15b4720413986e204e22b9d2d9075515a608d81151ca10f9e34e83e68acb12fc36d4563883e4692024c049004915868ca87db273d156e80591a48a8b09fc62345298b0647447b745238596065c7cd8e0f2316027a121c58304850e860318835075604341d0821081d703ac248451f829a055484c8d808a33134c6e1450989823f52282c991135a0e2c4d044f3822a046c705402b805a00ac70844ed85ea25ea273c1971c1e3e6c04f84050701090e0aa84bf04de090a271c5050049130e6cc8d1a85131a5c1444059823601621e0c3a50b6a07921c0c3810d2e0f02157c063243620d4157819310710b1e35282c68487130c12144dfa7461d348b544d3897e161404291031841133e14891a7012e010c0c144c386e234c2144c69903a5070625f81550381064602b8289032201fa255c6ad094b145c8e984a50f6e116c9d044a58f42474a251c0572356471c85b916505d20ae485f90d904120722085c5130215128601286190371125625f8d8481df457c59380ee892717bc5a9445f8076117a247c46b0db511b600084e488cb120c94e4461823634a408a8e2a88bf145c9ed91d28793059c1e4445999ce045c6a6406780c64ce4a14940900cd06368cb818c86873d8c1a1443588b2270a0dbc1b70955109e7c0842701e906460c890a688673f8c2254431823612da066c16512a9003600680cc884f40ac076441d85361702129c2530dce1a4c0e9441ba2ee365a20ccae50df62b1220ac58d0a990f061e081d2881f0adc37241f783ee017c0e2440b8bce4e62204c4690e650cd62908334818b1bec0624105865e0412201c5c314c1048e0238122814b1404052410586720412200c65f12ed0ffe30286130d850c7618e864b07f350dc8c843f7898627f2048ca1f06be02421f9c05b1f8d07960f28a2714620e4451443f1881e03821f7c03526dd052605b914302910fae55b8a8d072e2a121f4ce2116220e2c59643e596a2154c5a5409187da09347e6809087b341b45088a0114050d261a483d90ac629421ecca5d0abe294a1c9c3d7157a215457f8393163908b611687c516aa206c37f8b5887af10445c08abc87a31c6c38a8b6524bd0f361f283e306ae1d3a1e4c51503810f160b381c087831a641c043bd826a05cc66d43bb8d6e450a1dbc17306fd0bde17b9142876b4f346ed43ab93f6026a1d1c4bf23b10e86284844a838342543f081c08733123438c438f88ea112a1c2c28f083e0b7a1bfc48d007248fa1a1c34319990deea1f87da86eb14543184205840a091a1b7c5c1240a47ca1aec5050a1215f21a9c5870b110d469a385fd099a181c29643438686086465f434d8d121c3436142db816e0092103c03b23b107ce10d8ebc836f458488b40dd836e011c329943703e6081c06d80dd05b50d2e01791b8869327dc4f9855d13f10d1e20b8de2868b120c2468d6c86873d8c05f4335852a3fe2196c4830a2210da190c31b1b610c7e25f940c863b))) (q (q (ReplayFast.packedGroup 6 0x1034070407580ea163c0f585b900ea163c0e98693099607ac7ff82cb268e16f42ba856b0522175c1c784f900c21c7c592817e811f4bcc1c38407014101d603a808f0372285c10b8a170a463ffc0e341b98372023c7ff80750b162d9c25e8207026a091400780c322c605341a6831086fb1f343f5434d80aa4ad471f86331c2d0c461bf8e3a840f162c15d821701520aec25e8fff040e11ac68286db1a2d085e2c5872e840f1cbc69e41b9811e01d42c58217239a148c5b3844d08a23ffc0dc81350cf2030c8b1814d097a476a0dcc4a3097a06e41888167040d0c4671a913f19b906e60dc8f04842f11440478fff099e071e0e384bf02aa081c09a41c7826a02a467841b9897a123c7b641a9a4221bbc09bc40d013d023e03a858d0b16118c74392a91a7e05ec0098011013a026c04783ab06620cf408692d91e16112c09b837d0c8904de7918452811f01d469f8011013602742c6858b011e113491780fd89de112a047c0751a7e004404d92a902f6027497980131e463a1c2c5846301fa023c15d807709de1244229847b0c8a30a465191b1183103f669f8011013a01d42c6858b1f86026c0c492a902f64bcc75d80131e463a1c14c846301fa13dc27884ef024a1244229847b026e15e42e0869d057606a403b923c83534fd460982cf181104de2a784910b2e066417183d3243a1704287857503720aec188846f038e06a410b89db132227643418136842f17e42e2881313ae39944c741a988de085c0d443118236045470c8c1323ad085e0e385c50df2275a0e3c77d13c2261c8288996835306a4037872d13b906e615d807723ae2e640e08b9483532ad455886f3156503f669f80110b16023e11b833b065e023c69f80110136004c74382990b8213bc35e84911919023e2c58d3f002208dc193809b1d0e0a647ff85b10e9e13dc83483de80eb3ffc0e980750c0e186445a84c903522d9c2678135062203f42968ff90b72419c1a6871b1eba09d41d082490086023c49b8dcd02aa37f207ec6191ffe43c40dc81d308f211cc26488b5089a03f4833862d246616e207ecfff16ce114422686a70a9e04d40e984bb0de2071c80a8093012e004404e809b07560624194805b01fa24dc112862115761c2a0e3cfff16ce128c0e984bb029a060c0608043012a009412e804b00be1334270802d042e071c1798a3f01e6404c8448a9905a62ac20e3c1b3038e4d7c3b2850f200a16e434e84d489c334cc2728d34899b345c8ed8f0489473414762913f1d850c460e98075116a181c26481a9099e11e42398fff09460e3c00880610126060c0bf832524f60c44079438f8ae602720fcc063096d05fe11b805f033a05fa0d4c299269a16f203ac1d3035214f425184bb1ffe0e3c2268591026a01d42dc869d03f21bc427b8717229213342ff846b09c2065409f80930022027411b90bf1da5138604d809f0ea6006402593a9057205146df814d0afa14cc27087bd088e34cc8ed8f5e89c31f7426a41f9889a128c7ff84f90d860ffc2758637013e1d4c7e182b91b7e15f203ac1a903a614f43348591094616dc2ba8075192210ac27c81f9045901d609a84e100ea41ba334c59103a6025c04a85bb0b7a00444178ebb013a026c27b92d9106d164614885bb0b7a15e42c8882e871f074c0d484a30c3e19a414891a7020a114c00885bb22660e3c41a46699ffe14f409a866900c620d4a14838e8cd33b0c7b08e751e0518860548d328947426c8b2925100ae42dc251813f0ae5187e22084528bff02a469e453da55234fc0bd8011099a13ac04d44ff9c5e4dac74144b7a852112a0d4c1d303524aa469f817b0022133434c809a8353115c0e984bb1ffe04d40d484cd0d32026c84d801101260534103c0a91a0a081c69a41a988ae04d492a8fff03c206a48e68b6709c212dc2dc906f1b9a381c70b8e751c7512de0928b45096d13860548baa896f0784878845724aa12dc22984f90d6e1c3429e861e896f113441a824909f243ac38b871b06d512d62c58299052e2d148a885b884eb113c13a446f92f225cc2e28974888712244d343fb82ce476a1e4c083097e19721ccc7e10659056e0ad839886ab05e40784055897a0f22029c4bf02aa081a003c49d08ce120c25e87af0f6a3fa43e587d1200a453422193dd09c212d425b84d1000e0024029805507f61a0c3118355264a11bc3cb84ff0bfd11b625e846d247d137e0aa9107000648fa0eec95f25ca2d1418b915112c2258c310895d069219a42cf81dc8347068c26f467b8cf64f9a3adc33b18c1002e2f3853500151d661598fb3013e34dc02f81951419068e0d1936a895312a44c08ad709662b32254c4a912fe12c456744a9895e12b44c244a182121284254474d968226a42598b32806705a4019439187220e5c4c44743854e51e2202c405013d1cce00c801101d91b7687882b30dba4b1469b809f215e141c170918704821522396c9db0de62762119c10521d6064c27c823318bd0de624e8c4122990a4e02b8ebb216e00f41bc82b905261cb403f472f80ae00f485b83791d764b6403f82b909460eac396d1cd27591c7628b940523a51c664118ee88e272d141d247118dae347230ec61d03d6514a387cd090dd63382348d2b7061e0d5c17144c5898a1a440e9470b82da059c71b46ed8dda20048084705897e468c18d46ff8bd2) (ReplayFast.packedGroup 6 0x34661816b018700d48ec8d28801b021c0068133018634b403a8fff0712340c68a826701a6336c8e6822519de0c7c11840d3801a030c0998d2d1ffe340c03a82f501a633bc2918dcd1a55030e804800f018601d48b18291234e0e24092814d004e1a4450b815919c2478467141599b9a0bec68e8d4904ce13b2061c0c32012003c0998d0f19ce34846a6803b21f204cc3d787b5232a40146a984e72836117a061c00d2012003c099815908ae053c6878ce700ba116414681670caa0bd4061415982c21134804800f026635745e08bbf1a2251046a2815900ea00ec21c80070712285c6aa4161a012003c0998453258a35746888ce91ab205642ed807482670034099816119b63ddc8e680c319de090c68a4161801a04cc89c87b70f6a1ca48028161018627fc26b8d2b09ce33ba0b0c00d02664b44681851702c200449fb809c8267003400790090266030c5e7828d012a117c008809d01360a9c0c4936b19ae400c66c4133a012003c09983890d5e05d468082e7044e13dc2b082fa82eb160435683890b2e0a0438e848302e9089e68082e71a2609bc24681730cf504ce0068227018609547d9809d01363454153818904de04cc66d91cd19de089421a4133801a34542c180c304de062406083bd0956123468192cf008a04cc677813b004a06c43254255801a004412a8277044e030c69482c519b647341218cee858b1ddc3da90050b51095613b809504ba003411380c3001e402427d82e700721e0ca2b8d090be6095213bc00d044e030c68a800f2012336468085170ace346a113c00d25a2089c6808d150a2e3ecc00881608187030c09a4227801a4b441138d031f660a3495e42278a2e05840088ae282c33ddc006809501260a340bd8cdb038233ba006c00d1ffe058468480750bfe089c6758d0104c20c7a113cfff239a148c66b8dcd1a1500360068f77239a05d4021809504ba117c11282271a760c7c690422788be0aec13b822708561b1416382c50486124c69242c59a2e11cc648427788be05d427b82c504ee2d9a162c2431a3a09de0c782ce801b0ecc2448277259e060c27b8175001a339c66c8cdd0886486c1538483073500362448175090e045c13b92cf029a373468e8d5316ce18ec5d982c50fbe192c3a48005001912261d9812502c24b446848cd70be6059c243845b02f6117c057910709ee342a22dc49112b10ece0b083b325a2343c6848cd71a26059c24385ef0d4a46dc3f188050b5634021d9c1250576089c21586c5076605d66a681751a69110e6738cd919ba337c27380850b061d1467143b389220ecc6738cdd09061ab459d43b3822e110a13bc1611a1e342466b85f31a0209942c193e90f3e09562448039089a46c43c98d0719d612742738d0a82c3058415d82550076021c1188277239a139c34042779eea117a12ac2551eee09dc15d80870076145c7f087b70f6a20147f390050b5e349427b823109064e8c22f87111b9a336212ac2550a2e00ec7f087b71fce345a12ac2770576021c252823082c30aec0438161046206cc01d807504e617fc1d984f70906476421c91b908b612ec12a81ff055235522ffc16d00e90ece043823100ea0c7c22f852309f10c7e38087db265d05860b091cd0a4633646e68d1c82c30aec01d808700ea33b40b084bf23b208c66648d29063e353403a8d29063e353468d8fff04c20e2411885ff1a9e07fc25d83b719c2473467a822508261c041b8879d0f5e0ecc21d869d0a1e48222ffc31f1a9a346c7ff8d09036609848f78d4b089a350402787790f6605bc89c8cf5239a338218fc1751a6a4b447bb8d0919c2123435a427b82ea34d413d8257199109ee5e78f7719ea5074670417584f633240ba82571a5105d668d827b199205d414286ad0b0600d40468fd30e7617bc8028d5109ee4a946a4427b8d5a0c7c3ed85ff1a5209ec68d870119ea47349fa8ce08bff0c7c3ef87b3001e4024387431f82da1ab418f84d519ea12f42738d488baf04142b945d382d6059c28f8d6a8b8b360c241811b005e1e4a2d2c1050b23114c2b9c063106a13bc275844b195a4c7a2b5c02f0f4210e229ec6a50db113d65478a8707162a6a0f9cf6303e5139616682d1166d13862c19438899b18dc35f43fd87fa0ee41c04293822a046c729427582ae0a4c8e682748947029c665448f88c6174c26284f488f7029c667445f99ea120c22f8cfb08f632f47ff807519d60e240b6803b099e10e491f8cef0f6e12ec39481ff14f911ee67a848317322e5c0b5803525420fbc8dc87b5014e33dc8028cef09ee400420684d9020a33fc19f86a919da33c41348f3519d5117e22f847b1979117e22f8cef001e33542d28dcd09ee33da22fccf50906123c67c844d19e6117c1128cf108da2dc467b87e309ee20146768cff0bde279a22fccf525a23ddc675845f19a9123e67a832d0f6e20143918cec88f7095c538445f8912117c676447384ca160c337910a86730ce402f823688df259c0d389a6881b066c9bb43d1916a1ce21bcc483171e2e2c003846d21f205b401d8cc5038632fa1a6c00f051a060a188cf770086003c544421784e2160c81a8fd30ffe00143dd88072385081e003933e826f1ba40cd813681a702bc01c848d2572458406941c7864e08da0dcc46706f105fe2c583d081c34b6404c83ab046e04ec10480248143)) (q (ReplayFast.packedGroup 6 0x56427b8d4682b309c435285e127ce085c27087ff0312065c0018fd7254e117a046c0c3001a05640b08cc9011a353a0b0c6a50b060214006848304ae4fd46688227197611a433d865d079209bc25d8cbd198a065c872408d88d2178404641598186036e00684f704ae334a061c105000a353406d80c309ee357a06dd001081a04140028bb9177a0cfc0068ccf02d63ee4241826d07de34ec12e932a81871bc40028d5d1a9a350c2a58d570bca14d43318b7f0faa3e8c405408d82d6160c04286a50e0a085c0cb845e80670014690800d04ae3302002c00d000a33040b58005001a330401a80331a3a12f48ec8d1a806700140198d01000a003466081e102c1001606d8005011a0a2c06180a7000a02341458231052a02140068cd1199633146648585097a11ac0b6865c81b70014046828b09ee0952046c033001a32fc0b08033001a32fc002825d051e070c0468d0b09ee103468983810d52383c22f82ed26f902360198005051e003465f816b01190016019800501b64e2c0068cbf02d62e745cf8ba117360ab40ac879f089a341c069848307de081c25f8f131a16117c80090df1c1e0ee48d24159800a036c01982ad020a05a4688854f266e05d42e085bb1fc6056427c8d1325fe175c33185e52262341a0bac005006605a468880db055a153c0ac84f91a261c9c2eb86630bca100c68341598066003465f816b02d213dc173808d1a15036e0028033001a058465f400581b608c417a800d04fe0a046648227090605d400281590ef505d624881250d0e256479b8180800b00346648227000a1ed40acd005265e056465e4005846200340618175199a332417b8cc709060aa42c28439086e0014287825b0fea0db41308c35198a117c16182cf143e42fc9ca42f78bce0aa42c2853508162d3440480010f6243e217ac0db02c10a0606d82310502030a13fc0db0462030c006882b01b6030c2c2823102ea0214006827f097a158423587951022029c6668cbb0816011c0338cc684ff09fc0614281801a20aa13fc00d0945036e13f816903c200346648d4f1a9204140b58035232a12f42b084f912a602343d78a1d19c24e3435d920f0842036c9f2858f02f2023a13fc1e10576254c03b938d08a6026c9ba818904660b3c22f41e182d2254c2d241c380660a2c1478d04811b12f401a816923b2130c6a7403382d209fc01d8033001a074c22684bb011a0784275845f013e055415391d91992346c6a786e71a81023613f81d3097600cc0ba844d02d200ec0dd84f9038605ac06988731e2602346a48d1b1a9e465439b427f8afe00ec0198175057601dc0b4800d089a041413f8b8f17222e2c1898cc11992331c04290f908d21ebc003872b199612fc800840d197a0cfc7dc8e0f033204ca13fc58d006605d40828169089a153415d807702d60a04134827f28d20fba140c16b006605d4082803b057601dc0dd8ba51a3647842418d1d07de4004206825d1e26158c19f427f820a00ec1348631011a0fbc287873d0e6e120c39491951a922ec48bb9001081a0a9c19f8fb928160b82019c27f09ee0a040b0828104fe00cc0dd816905ce514406985ac85cf041435d828f10e6108417a9488850309fc01981bb001a33140b486bb0502332c173828f10e61084a44810505eb4e2c2c7824b06ce4402173c00d02d233442358cc10b0a0214061804f058b1dfc87d428189ee09fe01981bb001a0a0466284f9044e0b1412480bf058a003466980c3082e0954666816919a217944fb8a9707a609fc2e042c5801a3334669816919a217945c68b91020a4004206857319920cfc663854b0cc6066429a8fdf16fd0a0614085c309f2029c2d280c2850305a46ac816b1a4609a41ba427f801a334c666872713de33220b4c457046100ce1c481bb001a00cc6668169018608c412480bf04e633442f3829b14f505a60198457001a3344666938d013a0a9c660854528ed00ce13f80a70186115c229803302d2486c39e8375054e1ca46ac91771a3d095612a823102ea030c00681611992333466985f10cc6105c11382770cfe0c9c2c84227801a059c1138cba84ef2d4496a8a5c84ab09dc11880c3001a20ac0618417046205d412980a70bd200346648ccd1996095433186cf0faa2e0a13bc00d02c2334a12ac00d19a21bfc66542318186029c11884f7046207ec22f800d02aa05d46668cc90b16030c21f8cd3082e17c43318b5114ba10ac1e992d50b7908c606180a709f207fc0ba80c3001a3324665800d171a12ec2c592550906137c65e84cb099208c4662816d23b211b401d8cc7197e143495882f6846300347928295068505d62268174844b162c20a41c3801a08946634175801a0584663800d1992030c11284f702ea334c668841708d217a4118869d0d5233140e18cc102b232fc2b28cbc846311a4241800d17162e3c9fa8cbb044e13643f187db0fbe1f5c7f487b30e0e1c2487c86d10d9a19843328001088e111429b85390936127c3c84227801a05340aa9099197908960068cc90906332c27c837908da1aec0b68cc482eb07fc878858b001a2e345c88cc9059640040fd840f0d3222d41e88cbd067e026c837864123620064008863f1b3a32ea0b0c0a70185034e01a816b23b1030e06980c302b307ec79b40c39a560034661816b097a030a099c381032a1012069ccef097e) (q (ReplayFast.packedGroup 6 0x459489681570322426c800808b024e0da41b280db16822a4c57d8b0b167d036e278822d02ba0b4c895408ba136015c0ab807f1fbe1d3427881ad045a2714169815c80430a0411d8003024a008404d8011012602540c183cf069a046c24880a901aa11ba010c0030236047414080212552493c0498011012e13bc27884f709224b3c09280db06ee41a41ab92ab034e25bc193834106c6262c07d89bb137e26e476082370c521bcc168808a81b70a0408e8021255208ec0cd815909de13c427b84910552049406d877d037e06ac4d340db82c60f840f584cc804308ec140819b023a024c008809d012e13ac0e9815909e213dc24882a9259e049480084db0d56008426782d505ae3ecc54182b701b60c5c1b586770aea3e2405e914909062cf205ec3e9017a3112010c19b08560a7434c8075217e0ab40b28020823b0a0411d8183071201d40cd81250006400424884f709e213ac0e9818b01520354146811d057d06fe14084eb03a613bc1c48075033640040df81a7051a0afe04a80111f664cac15bc10520861654306861b21e5069e0d38002855b0ab44d682cd12e90ab616982d112d906fe27b828125a204940df811d01aa0ddc7ef89d905a626ba08ec281071201d4968823b051a056404a8011013a3ecc41d861d01b604741ef41bf89ee0a041c4807525a2049411d84db095a271437c81bf05760a340ac80951336004490f809d1f66211c41d861d0e6226a415689c6837f049406a837705a626a20c5c9bf09ee06fc1c4807525a226e47ef818b13760adc0ae837705a6269a15bc38900ea136c15d828d02b202544cc8011243e02747d988471076187439889a7137a0ab61a783b0837f0e2403a92d112de26e4168818b02ba0a344bf82e307960f4c4c589bd037e168c778418b8dea1bf40c589bc8553049414080930022027404b845b033608ec26d84f709de13ac4ad81d3095a25840ac81631fbe257c4a882d101aa493c15984cf05ae138c4ab81e512c61c0c8a4428189060a0427b900104760604073849104fe04940938fc706d20d940ab909b147a292c4f884f1059a293c143c6fb02b90a0627b823b0302039c08d800302ae426c27884ef0922120c52184b1149611447ef87d525fe24dc59e815c84ff1244241895882c3055c0b04087810e12440518003235605ac0c0909b031240048d581570906029c27b84f102ba293c13f811712b23f1c9b893f484ff0b3c6fd423d84f63cda11dc27b02123cda0fdcf310e322aba0d3c0a901a9042662993d9056e46ac00184f703f609ec2638197212e08f40e981ef091e042461f814b04fe0ff41c090e502f60f0c1df8125050240049a99189047625940d3897c8477006c00880d9244608ec393822d14590a060018461014e046c15f427f878e44f213dc27b271a4d4a13dd353098e065c84b823d0032017c0a5840d1f72518c099414f9f66003c0a7801104df0a348df426d8d32426a12dc45102d1095636b817b024a2562118c44f0005089e2288002842f144c2c4845c83d305b44f64129805204a20e1c1c3139a07864e58557139d070e36084b3095e2db20dcc06902c105a6054800282c3028c00140659d7607a404e403387324ca2006c6cf1391000e0328002800b101c0a1819c800700340018cc3000a333c6648033199a0cb43db88050e463302019c00d000a333c0198ccb17162e3c66080850b0603242268cc68193001c06490f881b7180ca2940338066000c006806509ee334c3528cc30bde332411384830d3e1362032c03300ca09f4001862e80cb029c00190ab1a5100ce00180051a5a003423d4003800a00340018ccf17722ef40198d5700ca354c0b58d4d09060fbc0af825d19f6371406d4065800a000c0068ccf006a05ac8f08d4c8067001400180331aa601946a1883527b235340c48160811b13dc08282b3011a027a032c003000a00cc6a98d4d00ca0acc04f8189032e05861678cfa811b4c8c27889e480cb11040464033800a000c5dd8bb7001a333c0198d5d258a05846a14033897a0014001854f00ca350c019914b0f7a45646a64161840e3532032c46b0b8612f400680050006333c0828081177a2ee4031883524363aec15380330b0a00d46cc88b31a760c241438f35268a01940b5865d0ac214ac2b68ce080070034001816902c24b14019825719963334668800d232a1ebc1968cc882c306e40b040c9800203220b0c003001a05820dcc169001a095c5c78b8b199a33246638175800e0cb20b4c257000600346658cc9097a05a466882b3258a3ecc04f8cc7009606247ea4169801a05a466484830006332c0ba86ad198a20cc65f860f23a505d62c0800d0906000c6658a15010a33020b4c003001a095c6658cd3097a05a466885810d9e17842e7804b00c6331c0dc8cc882d3003412b8cd30d4a000c66584bd17220aec03b92c51b8a331c019825d08ce14a42878517042632fa0b0c2571995000e12b800282b30a241c340dba7b20232001c00d0c6a00340018cc08187020c3824003820a1034800800d17222e3419f8003044e0034668827b090619ec137826b198a3cd465f400381b600cc082840d0566027c0cb845f031205442c1800d02aa0c6c12187e30fb61f944028fd70e7e4a9c00192dd171a33140a38f3502ee32fc66685130b4d0236019800d018602346638d450ba6) (ReplayFast.packedGroup 6 0x41422b8cad089612642bf845702ae000c05181448293037c13d828b0465051601783b523c2369c1778de081f7055c00180fb02c2172a07dc0a306963792074c45702ae0b9c70e94890d761084098822881bf00a4006883513bd00a61588195013d003613d844d031a115c0ab80030052026c0c980df0656196409580e9179e053c2bc948902c22fbc5f38bf31806301c24e811b001903a60b080e90052026c0c9815701be0cac0958657013a0a9c13d844d031a254c22b800305fa03ec0a4814b04ce12a41488144829701d45f1414998b644fc62a40fb987a44fc61b40e981be00a404e82a704f6254c2268457057619e464a8c59193630ec6518469010a161413382c522ed037e4a98029013602640c9827b08ae04140ab800305760cfc7dc8199026603ec27c814b201619d433c816506ba0b6c074836b01be08fc26581a903221c7a074c30501d217ec0a4851b0b72064634e80a31b4e376c6f0816d16bd05960928786829703ec014809b03260414226895301320cfc7dc8199013a0a9c13d845702ae000c27c900b234a09740518145a5de1edc39481451b52106c6f44145805e44fc8f0816d1b8103ee014809b0326041404c827b0522156c27c4099857601da014c2bb005201dc0a240298022469c0ab80030656180430581650266026412e802915fa47e428785b30eae074c25d802f23b218c407d40298656180430581650266026413d84f904ba055c00886590cae469c001871f0eae1a742da81d3097600a4a138bee813300640a585790b820dbc36180990e360b7a0a5c01905c60b7421480990e364dec0a5416584f6053c2bc948909f1053e147928f09f1051602f8105067e3ee40cc8133003209ec0ab800309f2402c17080990296051423184bb0992132c0a6906f0b721a74a13805f020a0cfc7dc81990266006413d84f920160b8404c814b0976053a014c029045d053e0b080fb8022469c02f827b12a6115c08282bb17d62fbc6d38ddb1bc2062c6ca8fb90b0a11ac0d981990cf2099c08284f90e8638f202ec29f01b227aa01bc2b305c1008e011803721be4b3c073808709224b3c03980fb091a017207dc07302ae426c0c4936b1b06029c73f40739ada028c053800302ae38aa02ec003024a04544ac403782c6139c2e34023810e03ec86f8023006e000c0ab916500e6029c02e4037810e03ec01b849121be008c0b280a300ba493c27b86c50b5a394c3508fa080bb377c6b68d950da6360a01bc08701f6437c011803700ba053ca0e8e0a829f021c01180fb21be00dc02e831b0fbe1ecc3f188050d4a1bac3248e5103b635b48b2814f032101763528dff1cc6059c28b83e2806f393c76e8e97006e393c02e81a281f7008c043816309ce060c07d84f7051a0254008809b0312069c0cf805d010e008c0b184e701f613dc0c1828d012a004404d8189034e067c04e82a70d4a16fc24691191c35069e7298ee11f42456c74d419f810e008c0b184e701f6055c001819f1c9e4fe474b419f81f6055c001802f029a1ac207dc02301f506460018165804602a403940238046058c291807501170e240c1402380462c9427b8087011605940c8811d085a000c19390b704da4a6a0c8cb252002055c082841f0006028c0c5cbef17d60cfa0b2d0df09ee022c07390011f8e2c94165808708561d44214827902ae115c2d6835f06c6000c0b282dd07b2211441783ff0dc60d24785857d1bb9059659284f708520d8c1af842b020a022c16b809f243613ac0e985b3044a0d242be81611bb9022e95491630855008e043818b0116148c03a8389034a060c50b8093012e004401181e5096a071c187402387120594011408b8116058e11d81808117062c16584f7010e437c0738191023a1244001826d026e022c5278a4d147a1bdc0b1815c833704d40538dc28323437c16584f70576103422b8387026e06442e085bd079a45441e086788323055c092800305760a3c33c81e516060c3c17c8341045a0a4c0ee418b859613dc80080870322062c0ab827b020a10340928181070e066c14785b5168a1b0c0e986010c1218dc275833f013e0b541b5419b85760b8c0cd943b07b9066e38986788323148c03a83890306024c04b80110b6a1a5c04d418b810e124427b811d0006426c8d5826d08a22e4c073818125fe022c5278a3d14960a1c0b1c0a7068d047605480a31b6d03ee04380730152000c8d590b7054e426c0c48451018a036c70d8e0b2006393a06dd0d1222103167318e97200639ca039c0871c56035475b8f4900e6059c0e681c11b6e139c73f40ab85a62a7a045c0d5014e02a41a28003007a161a043c02100ae0a04227803d200208ec8b2818325a2055c2c390f1094213dc174868508a2124489683db032242dc84d84db010e01fc7ef84f109d6074c11685d102ba022c055879f1f5a3a840cf8e588157070c1f285150bda3bc2045c1ad05a603ec3be89d513b203144e640878502008411d9165030644b41ed83d509224b44174803d0d0a055c2c384f700ae113c80090f1094206440458451029a426c0c490b700d2021c093836906ca036c05584f109d6074c27e85d102ba1c841699075154d02ae24882cd015603540ae87410f16047433184fe823b2c045b48b1516c5036e248842f01b62ce406a82d104ed036e2568af916162cd2045c03d08a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4122828d006e00441d5809b021a02747d980811f6e037c0148157024a000c2a784f90de210842cd857901f613cc0859307020503ee18a90630c0603ea085c9cf130a16844ec410392f626342d0899081bf055c1b984530af60b8a05ec005071206940ab800f024a40242cb800301be00dc0c18011012e02747d9809b05aa0b5c014830f08a613e42798081020615d438b8149017a26c2081c57d08fe2c3c07dc1a90e3d020678585070101037e00280cb820a018c22692c5106a486c1d5810d1f6e3c2c65680818bfa074a004c009001e008c0164037801e00141378094805b09ac0d9800520064f541538215013a0b8404f805f13e90026007800502ae000c0048df902aa12fc8ed8e1a8013055c0018005001e0454011802d201204147f080cb0f6a1ee43af8735288e493c146814d012a004404d8189005206bc20882e3042a092c038844d001201448d78f1080530ca48bd400d85fe0d52002c00d04f600140148f9302c2377c0078dcd1c9d00a60148037000a037c13d815700060aec0b08081001e2f3c80486790d5a03ec23384bd254a1f8c3ed876723a2386c0858ea881f73c540f38ed881030aec03b827b02ae000c5f78ddb1b4e119c25e80850b0610243958de10ec21d6422e8d94805300dc002827b02ae000c0148f911e2e02142c187450b5a028c0c94029857601dc06f80e90052041404082b302a2402c4244081806e001406f827b04ae020407d8ddb1b4e16048ca80850e8a1ebc2d68fe110663652040c2bb000a01dc06f827b01d200a40828157001e2f3c80481250cf2068c356853b067e4fd460640378576001403b80df04f603a401481050102040c2268f83192a3c448058fb9006e3e1c2b082571c86003c6e7410384ae06440078ddc8103001413d814502520204081812b097a3e0a095c27b000a05140948081020611542c085df057601dc0ab800300c6486c09582a7089614cc99985cc810302040428f151b4e003c6e68e1a828b0aec002807701be055c00192c5192a3c443ac8ecf03ce1ab42d680a3179e373a081c2bb00ee040a094cf9501f637340078e508207001413d80e9005204140ab80030576177c0a2810300c63254788833f042e3b3c8048f351b9e04a433c414582ae000c78a82171db2095c8048dda820716042ef800502ae000c15d8103179e19e435686ec82070274153809b031211ac8f291e30a66126422580a31b9d03760ab901321120b8204cc0dd013225cc2af89ca81bb27544ba8555139902662a8855912e101264ad8959095a2582002c27b032a0264031844d000a40ec308844a800b026400680e904f6037c0ca844d243620d49ba806300520414805833f0256112c7858fe30c0a184c0d4800506ce451c16a871f03a6051436340058132018c41a921b001a03a413d80df032a1134095844b1fc604149ba900b22663c2c309810305c6074c0a0852b0f02009c002813f04ba1814153815700060aec024800f179e402409286c7062e0374a2b814b029213d403789d0829709148018f0d28e63c220a4c1e507520ebc1ce8af281bb01642418d3b131626641cb89bc80930264031883524360034074827b01be0654226812b08963f8c0829375201600a419f91331e160b8c0e981410a561e040138005027e12ec02480dd05460bfc1f0869d08c9012604c8063106a486c13d80df032a1134095844b1fc6074c0a0852b0f02009c25d804903ae2aa48ec412b81d24dd4006827b094e1124303861902ca194204cc157013204ac0078124825702640ca80df04f603a4006815700064224095842305c20a9c0b08149227e36a46f3900303d2365c0eb8b668293375c0e08dd08133065406f827b01d20034014810502ae000c04c800f03860524051815700060aec03b8de71bd22fcc60e900b067e07a40a582410cea50445b341c3832a026400781570006070c0b0913f1bad070e0ab800301460264007815700060704a0187bd0f62055c97780028383055c00192ef0f5e46546d2409982ae000c08d8098837f127424189b2834f3e2c723819f897a0fea04cc27b01be02640ab800d08a606540748029020a067c5e790090346410c19f860d0b3a0a0c2ca82d915fa074c04f813f012d068e21182410f0d067e24882bb02c201dc24180b120160cfc7dc89a70cea0b8c1b581ab04fe0f540c3419581be03a4014810502ae4b1415981510132402c4248452829305247c54193979e37720b2c0631966112a0a5c2571bc9052612b8dd081f7095c6f040e980be064c04d40df84f613e2006c029001a09ec06f819301f603a427c4145827e00141ee413382ae187a07dc27b01f613e2024c157055e012207dc0df04f600a40068457020a055c229938d243604cc0e984bb027e11d40a09163089644cc29585bb0b72009416a869d0e2e009c07d816d08ca16b207dc34901f504ce0ab8029001a114c9ba938d0de204cc06f8193031209ec22b8597020a118c2c68cad089640ec7c084a7225e4d1480581e30c0e0d040a681490a5a0514007807505220c5c17185c11fba1a740ab81250006052c0c88165022a15a47258b5f1c3506467268dcd1f21052e0ab80030576046c282814b02ca17e4409882904b226ec4c989a3135e121c2428e0c82cb14140a5814f8aa215744eb414b930626341cf89aa828b05340ab8453271a) (ReplayFast.packedGroup 6 0x8fe0028bdc846700145ec422f800a3a02114c0051ea908960028f48842f00147a84215800a3d3a109c0051e8907ce0028f5683d300145ef41e7800a31ea0f2c00518ed078e0028c7083c3001471741dd800a38aa0edc0051c59075e0028f4a839b001415c41c7800a3a120e1c0051cd907060028e7e837f00146be41a9800a10920d3c0050855068e002842c833300141504195800a0a6a0c9c0050539064600282a4831f001414f418b800a3bea0bbc0051df905c60028ea482d300146274165800a312a0b0c0051e7105660028f3a82af00147144153800a091a0a8c0050499053e0028248829700146c84149800a3ada0a3c0051d7905160028eb882670014702412b800a36e2094c0051b4104760028d66822700146da410b800a36da082c0051b75040e0028f511e7e17d471840f7800a000c09284610131032e00280ca81bb00147b181f31ea9036e1b48496819705c48658236818b001419c40bd80c2080c04e40af800a05b409a40a1800a0c9c199842c811b0fc4050809e8117001408e4081867a0cdc0ce40599f4a3c7c325914880a300147fc8c2d241100de01b89d513b2154c4e64037829e0782015c0051685006e0028113000a000c7ff801b02d23d2409a86ad048639fc8e693f51c55006e00280a91df10046002800f1bba029c7a3400f80363e6400884e700463a547bb800f1ed100467c88011239a0642008c01b00223e6200dcfff00363e7427b81910086473413a83a108a5006e0028f4700ea3ffc3cf82731e2e104c354801b1f22139c74a81530e021e7200dc6f11eb100460028e951e8e063c0538ddd001e3da47bb936b1c99003e1218f1680133be4002c161000a003c7d98011006d001600d800f0566027c0c48fb30096115c9628151001204140028ddf1b122fec6ea91870a12379a00dc00f1f66017c00882b3013e115c0a88009000a0c8c19280290dba02344248177006e49fc6ef81290501003e00d8051011600ac0078009000a055c0018059024a00dc2488011013a026c1d5810d0102112c0d381bf1caa46c474e408b801e008a028c009000a01446c4801b02ae032c0014051803600140ab800300a2042c6c5405180a2006c082815701161644140800502ae000c2268d810a3e4fea045c01b000a11a4099808b17962f5c2c281550791022e15d807700a2006c06e840d09ee0b2c374800502b24004082833f1f72066404583ff0d8620bc785867281170614870828105960f442bf80af01160f246c640af830a43848a2836906c603c40f2847d0c7a35fa045c40110820af452e4051803600140ab800300a21134041808b01963612045c00502ae000ca01849d0f821fb43fc85c4810737446c0818f01f501460ab8453000a00b200dc01b00a2376c0418051020a001415d9001081a01dc6c18de117de369c0c5808b089a254c7dc8dcf1b2a066423485188117014404180051b0605546f08da70b0a04142069001031613dc6f18157000615cc6ee8dcf0a9614d42f287c314b20a9c1c28184810701440048dde80a300ac007801b0012008c7c9402b801e0014028401b800a006c007802b00a301d404591628057006c041800f0012055c0019009005600147c28edd1e323a5c72780510366021405787250eaa45e2041c01b2012003c0048005089a20d490d8189054e031406d8e4e8037006c26d80051b9e00b6031883524360204225810d0755006e6f08133057601dc233844109b600246ef818d12a636540048ddf1b4e055c001802f17de00146c182bb283a46542698d6d0f5e19e421d8439051e143c23e920501ee48f2004c0090206400420680bd09ee006c15d80770502020c095802d0b2e00140ab8003005e120c97787b70f6a201480293a30c86362c0f493e70d6235fc79a853e82570aec03b8105000a055c001833f101a176440e8c0281bb0a042069001020a001404f80dd031204a4167880c825302740828005065609040bb82e1030a50bc3994083881a40040828005056605447d9884901ba051ca17841f030a1cca00dc0bd089a002415d8077020610348008105000a055c0018bef1b9e360c6f1818b010612fc18d802f0fb61f7c9ff87b31bc210ec7f082b31f6621242878d950022006c52d40bd8012001405e88350312030c0958103200202f49ba8063057601dc879808d0252055c00190850dda00242cb86a5058e3cd497d412b89ee040a061cd87059e377205ec10309ee040c04681290b02002400280bd08d204ac6c380c31be104ae05e8103011a04a40ab8c1d000502f6081808d025200240ab8dd9017a374a07dc0fb1b010236962808c8253002400281570006362c6f0810b897e1a2c8ed4103805a00240028157000636146ed80cb82aa4fea016c00509b6032c004802d0206063c07d402d93be055c23381030982136c001913f02ae000c00493f90216369c01689c31b2a20cc6e1410b82ae000c0178083021610ec7f0850f0252160c4e18705192235dc6458d9e825336c46c780c304261892085c7af0f6a47448028320820700240028d8102ae000c89f8d8281f70b3c6e740bd8d4a1bb40014009801202f206fc06f132a26941c589b0817b40240078597020a00140ab82bb004602f4122828d006e004404e8fb301360eac0408029021a3edc06f80fb0f3e04b433540fb800a003c01182bb2012)) (q (ReplayFast.packedGroup 6 0x2cc2968b290c8e18e41a890cd027e096409280d51d820784066801081670244904869d002a486c2e892810976017c12e844d003200bc0348465002209ec9b08008813f11940a44091802a113400c809100d71b24035409180320054188844d2436174494084bb08921754034806f04b204940968069029e00bc4e989711382031c06e84dd08761ebc8e88177043605c202fc01524361744226806f003220d40c4809f01220c4404b9281029a04fc02f409f8a0216ea048c01500d20064226814f025a0364048945714ee028c05f4091825a01a40a78229028e037443c406b80d6051a00cc0150032024403784f88123005441a8091003713bc0fc401989ee024400c8015089a4dd403b850d03fe162c00d83bb013d024600a80631d76486c033824b008e024204fc015003211349ba80770a1a07fc2c59209003614948a14091803200542268fff0041006600a844d003243c400a80631d76486c41a806900ee01bc04884630ba2112c9a2810d1f0244bc2538b13013e011c1808d9d01e629948448f43230630cc13f409f80d2049400a883500c6112c086806f225e096406a89b9136e26d42a881e11b9a0852048c019002a486c0318835250211d422585d524ce01a4037937500ee006c07482b50ca2050c2648141027e13e43388303259e027c80980912476008204fc0770e3e424c09a81990749006e00a928100de005441a80630756041c034824d1e8612ec04f801b25a200840598122803700bc034868f0035027e00a883500c60eac0838069049a3d0c9678021008e03ba037c06f00e320d4275928080df486c41a80630ba203f202fc05f03ba4dac0e0405f805e47840ed81b7045d0086034849104b2049406a808b25de1ed43e884b90cbe3b0405181048033005441a81f908ea4a046588b16802f006405a83aa802b030401091cd002e005427b84bd097e08ba00ac0c100423ddc8e68043012a005400b84bb03a64fcc09a806902ba069c27c86ab2002012c0269145244e3f7c35480de809b08b40ae404b898a04da00bc01501820084021809504ba40540a68f77026a473401791d902c20704004816f03ad005606080210086025412e9015029a3ddc09a91cd005e43c457a801503fe162c7ff84bb009613e40c690d7037a005c02f80b501fe0844087404b83fe496425d858b026a01dc111869907a2027c34e82a723b213540e0837b0011005e0ce809f054e476410981c1001205249f8837103663bba00ac0c10042010c04a91cd00d20c4400a804b002e006402f804d20262c9412480f2809b01a401080c1239a010c04a8af50622005402580170032063427c90f11eee01dc141804d00de49ec86b80f308c60c348f8406f80be006403b81f7067e194c86781eb1619005e04d8ebb002d013602580c115ea008400a84f90622010c04a9015029a3ddc09a91cd005e01a436f804d0136005e7a193ed002e03ca026c0770032017c0fb819d0ca6027c28781ef097647640b38ec680970304010801509f2473412790ed009605640f786df013a027c02f819c8097030400a8021239a0bf423e83110086025480a814d1eee00bc02d8b2515fa0eac329850f087a1ed480284d901822bd423e802f0042010c04a8f77164a2bf417e8311239a005402d83ab0ca6143c21e87b90e6a093c87681d3202a27d404f85d121e201dc19f83410096185c07580e309f21bc40dd854f034a170c09a804d005e01c403785f7102620a43b78477043e07f44eb406f93420e5c4c8404d8182008402180951eee2c9457e8af505fa0c448e6801500b60eac329850f21e201dc19f83410c2e093c87681d30afe40540758a9109f21bc40c6854f034a170c12e8135005e01bc1f58623009a2a8c84f84b10449056601080c1202a2bd40758f77049e2a44071801509f20c440dd854f239a06942e18135219e1c7c8b4930f0aea037c0ac811b02cf1ab411241598a0a0e444ce899f12d618ac2cf93ee81bf037c27a4015818200841888af51eee47340d28135008601dc80084f702ba09b436281a702ae08b400a930f072a451427a806f13b6278c37e89b082af13a427881ef013d005611686570aea15bc35191450bba00541b491888183028c08980c1025644fc08540c18146055c08480c082af028c11e80c182160a449fd81be804303040ab81dd00d244fc01081da8207028c08540c1891a00bc0b3923f08aa030401182931b9a059c24681150caa44e4051812b02b24fd43da874b0fa21ebc7f48069246a12642488213024a095418c81350cbe19b411a83ad0952040c14b8144852744e43da90050e964e7c89d822e852305ac0aa81be851f07fc11b428d8a06164a145cb2506c606a202ec0231c950016002805c833700140cd41fb800a07ea070c00501c10a1e002838e83f300140fc4281800a12da11bc005046d09fe00290e284f700143704279800a1b9213bc00507e509d6002866684df00142cc426d800a1722135c0050aed099e002929a840b00141024259800a1182033c00500cd095e002841c812300140484251800a0aaa063c005018d01ae002806a803b001400e405b800a016a126c00507d9092e00290be8457001411540d9800a0362124c00515b5091e0028250817f001405f4245800a0fd209ac0050269090e00290a682bb00140ae40d5800a0352120c0051581) (q (ReplayFast.packedGroup 6 0x1649fa846d1c8901367fe804500ae026c068804f009a4b4496781a70d8a01bc0c18085231219fc32c822d018d02ce02b803d01363aec049809501a24e4a00ec1930039026610481c90005021604f80678132000a00cc019005f097400ec09500be00f200cc019003a09f4138800901b207ec033825d005e05a40b2823104d6081c0c580870212070a033c27d0019007600e80db0449007600c81fb01b2097400e81b9005f015c0278041046e01a4101820900063904105401d803200d400e802f021205ac05383a3038d00be10b82631e410076072801981b200640318dad010a2ff45fc8087005e36246f9823b0b0a379c0648dcd1baa00740238066805f00640318bff03f6036412e80871b1204246f380e9097a373400e8047060e4e6c0bc80b7015a00bc05983e708c902b602b809f00c9021e25f82cf02aa06248ed80570135006600c808504ca160c119823f00c6003402b809b03120b3c13793530256032405640198252036c1328019003a021c6d484bd033e089c6d58511078900661328bd117aa036c00c8227046236ac6d2832d000e1ed46d4900501bd00660fd80d9005e097406e93e50f6a401418380470906037c2138da9097a44fc2688da50b464dcc2268533003236aa06fc1fb25664eac13740dd83f605340bc83a304dd036e96f8062819b0a2404740c78126062404a814d21e2015c0278227018e01bc06883ab09b6008c0be80cd0cda0b3c2a085111d41034619481070202084400181d1040903360c483ab0d320b3c75140c7854e07b40ae801103aa329c78e8025041e428c09d80290d323e82060c0e921e20cfa055c4e5015610ba052c11d1b9a04aa002c491031e03640028a07140a0b3406a404980ae026c5548187032e3aec1138231092213e40c680bf03520a2c1af82430e361c541938003051e0104231937b04ae029412e850f107e00440248631022e35c205fc0570136065c118818d09222aa40c380b5017e029c06a40bf809e28f452482d3026a0fbc1d3838d149a44f451a40b589220d1451e8a4314920b4c12040b386c215c2056c2310225022e0058ddf0216178c1328085241a14f434e871f1bc501a619383250399018e045805b9b4e042c0058ddf044e0044a0a804f80ae0272005c10b0152002c6ca804f1bc2042c1138231002206846e7400b809e3784005810b17de0a540458057044e0104118809d1d7600446e782a70bce14d46d38237018a092c2c2840b064e08240018e41169a202403281111ada0d14000874701a1014612580ca809f002c5f58bef03fe162c25d804f1b2a0a5419a864f1e4a485c7fc8d830d3a1a3401886410a1e4ac41fb80510d2a11e46b68063046207d407a802f029a2872027cda7021602a408582271cea0042005cdc30016365401d8195009e37840ff858b097605b450e404f801636546d381b31b86042c139804f0ef21d8c7f7825b0021002e6e1810b1b4e09840058d6d09220d140b981870826281c51e827900b63f1c08a805700823aec57e80028017369c6e1810b00d237840568011001602a41188dce815b096c08540699b8605b402381bb03fe12ec034854f044e1134290802f1b9e482434e856b091612040858261010a2fb45f48ec709aa0d4c3ed87e5264a04e46ed81091b0501a60ff8dc302da042c5f58bef01524e34118809b013a314434c84f9002e05fc0778a79126d006e03481508007006c00140a3823e000a04fc1210005026611c800280fb01f4001407b80f6000a03cc079000500f601e8002807f00fc00140418082000a02bc057000502468b7831c80ff05b418f40718b6e17aa037c4e709f1005e05b80168097012c129406b8cae036a02fc0a9001901560b5921280a312fc0ad404d83e2091a00cc0190ff900b62d8828c80433ffc056401b80ae01fa00cc21d001900561af81a2801b0054010800d003620d2006c02d0042006400a80631d76486c41a8069009a04340ce844d021a129c34d86190c2a181c23884990312053c917805101ee1c84973907f0cfa0d8c866800d01e204d43638383032a0e4a028c22903e6004410a94570b02120c235891723c5013600a802103f100b600a802d089a486c41a806309de10cc038402d802a0084031802f005a084c241811b0f261264140402d809a0054010802d003201440a4805503ba47340814051802a008424192ef0f6a1f440fc84990861013600a844d005e004410a91e1014605b403a81048043005490d82a70032018c2268021106a112c23a81ff00a201a4037810d094e1a6c0a7804d0e4101463cf8229200605da026c01500c600842258069089a01bc41a810d094e181c2988ebb21e201dc9a28363003211d40ff804d0d36053c04c8051043606b454a4051802a018c226806f106a0084225810d094e181c29892e708e200640178149028a04648f093eb0265013600a844d00d5008600c801500de017c048818f0042014427c402180be006400a8091031e43c4031828f032a486c2ea854300d211340a788350a5a16dc59486470c72013486083cf01e20082026c71f0099024600a921b0ba2006401792810976024405980b524121a7404f40b58166024403a80152436174494084bb0a86113403780190a5a2ca43238351219a0edc09940b3812201d400a921b0ba24a042a18069003211340a7806f106a) (ReplayFast.packedGroup 6 0x30c02b809b1d76008c00284f7002e520407c80c701522d6c0d68036809b015c75d804c808710440028023005e0c1c023804500be015c02780851d7600c4021804d81820082021c04709ee05ac02b809b1d76006400b948101e611f41f7403180ae026c17e935109ee0202017c2c1271a0c1c35d8a6f02f20334733402d852a3c92011c00504a2008c95984f8804700141288f77003a002403180871b190036004885b00c5001602f805700460014006800e800b01dc0118231031a10440188005035602d2002c0570136008c002802d005e3aec0278411030204fc0ff828f04964eb40d682ac8063008c01680a7005f09d41f780a4805b01dc1648023014a4a843da90050e9609d404481ad04ba015c04d841102be46e426c822f03b61a7405f80cf05e64d02002c02d1a320012016c077092206b40d5802d00ae026c0468959030e060409e812f005e0f5400c897e805f06b44cc8411131600c40048389035a06ac4ac83db0e1a25fc4df82c920ca43fc3d64005835600b402b809b009e01142088a79000a3b2c093835b00ae026c0118ebb29021244016808d0822061c09f813b00f200ba018c18f07bd00be02b809b008a0094118818d0c4e063c9a090930a16074a016c02300ae026c75d804f011a011420881bb044e010424881ab035a01dc0178231031a00c476594810192049c035807d06b6010c0c3813f027a04ec01680250c061ae404881d907bd010e00481ab149627c451582cd0c5202ec524402d8046023402080570136013c118818d092210440c3813f027a04ec1fc86b307be00b401040318082015c04d804500ce000c4ac80bd21d60602017c0770922196c300860d0cae091468c8527137626dc2a989b4805b43c402080570136013c02283db038a000c03581ef0e3d008602b8ebb046e092c0648002803b0024053815c80371aec27b80c500d204c400b8064801b089c03d4009801a0024378825d0032485c02f8057046e028406e8093045a0026006825d0012006400d8061067643c405e8021036a007406540218012017c020401d83d6011401892b105ca088200dc01d001a006437880dd005e09740048ffd003600b4110851d004212ec02192550a8e195c06d85d918062f5c2348ae10115010e006801903d61bc412e8009003a006c0168045256201c402188b50131006e7fc801b046d010e022805909f100be02f80571d7600240208227009e1a74006825d0de2029c01787b50fe24a842878483002214441128ff900a100be0b58057013606243af900500aa4df426c847d091a120c0178111035e09440e0935100b900be02b809b0082011400180b3017a078c87581c080130024053802f00be015c04d8189044e010c3cf805b0462120c6c982cf00de35e411d8d9680870024006805f044e00bc12f8dab0be2016c2418218801300bc02f82270d3a00240a5810500761454085854108ca0a4425e823b02550026006803502d600240a4848324ae43e2004c22704d205dc28a8541001100be017800c802b003c0cc400d801a1bc4071804d002a01b402186ab03a613ac025c0e10135010e03680230de2012c02f86f1008608b2026c0e3001a025c036805f00ae026c27886f10086015c04d804f20020114026822d0d3200fc04e818f010a4622026c6f1008601341164043807e089c021404d80ae026c37884eb009a18740e9409d8c02182c35f40978de2023203bc0d5014e0d1200ac299001d0036378805f001a01dc00a8361000600fc046c02309f10036070809b001a13c403640438cfe0da41b38002801b037c565800d0356284a006c0df15960034070809b00da008c80084ef15b2010c576870315d1010e02f80e11d76027402181ad130d010e01f80452092027c51780d715d6083456984ad01b10036070809b01be1bc404a8097007a010c0068023011a03940d3822b02f627d2072cacb05a62ba206fc0df01c71bc403b801506c2017c0368003007e008a070c05f00ad037e37880df01c2038c31b80eb14f62b1416680e481d7037c071863701c21bc437e8a7305a2039633b800d044d038e3658ae70dea1bf456440e181be1bc47ef40df958e106206ec08d0097055c02540db86560cdc0d140d980c6029c0f140c984120b6c9d640c780ae04b40ef8041000502ce0208066815300fc0014093844e024c0274099a71a0a1a049c0690cfd006e03080572446432c1ac801a80f7027404d803d0126025407080d103fe04fc1d54077964a068a00acb25002900e62418077007235bc2368d6a80ef478424a91d880df4f741be81ce80b31b540ff4045808a053430d8609065e0cc4037805900ae07b404d803f0082058c1d5813f051e14bc118805703da009c30d8609065e0c8c113807b0cfa1524390801123c232a2037c05900ae00f40f640459c02186c304832f06460cc417582f1008a008c02c8057046207b41d58027007a01049aa84bb044e01ec33e85490a5a1c840088eb123b101660548076809b16d40e9404581e203d42b8803e801f003c00ec05f044d003e0078311003a008c02f80b2801f017c967804500ae013c04d8ebb001e038411b824b0132008a007cffd008a015c04d80d1009e0a9c75d8231259e0534968804d0de213dc0ce91cd027e04ec0f78025038a03e40d881d9000609dc98483690e3e1c8434e800f0906)))) (q (q (ReplayFast.packedGroup 5 0x17c038822709ee01ec00a800b0462044c11f82330256120c00381cb000210e200ac009009e017c27b80a7006a05ac00a801b2156021c8f0822f0042062c02082690289006e0708009009e017c00a80a709ee089c0f182131b9a077401f8017005e006c018802504ce0804054401581c2002402f816b014e00d411384f700f607fc2c584bb24b22874069923f06fe01cc23e803f002e00bc0188a62801b00b40104009801a00740048015001e018401b80510d12007a00ac05f01c2089c006801500f64d4c01e809504ba01d4011801100ae01fc02c402380be03840068015044e01ec9a980230086011c02980548047017c0708227001a005403d9353007a025412e8075001239d4014807f00b5005602f8227003a002401b80511cea008a006c04f00be01c400e8041011a021403b8fff002a0114006407780be01bc113801d0012003c03080512146008a038c189009501be153804e80db038475d404f80be013a026cda51cea364a022c045009901ae022806a80d3011453c4067808a0832004c00902b9019602290ea80c300246fa4005800a2cd202ec0051665016e0048e6a80b30024750405780123c9a02ac0091cf501460048db0808f002478e404380123aca01bc0091b3d00a60048ee0804700246f8401f8012378a00ac009180d001600280230052017c1138015082600bc0078005004600a402f8227002a104c017803f00ae00dc00f802509ee005a01bc1e703c607a41429400803f007c002805f007e00a401880a9008600dc0764043800a017c00f80310152013c10480230052089c00a8413005e015c04d8ebb007e01140c2813d01d243ac8a3806701e606441278a9107ad00de8af8b6a806300fc05180ac805f015c04d803f009e011427b8231002e01ec07c8025015e08241478c5101de028c056807d00d620fc0f2401580be015c04d8005007e013c0148023082204d400a807509ee005c0128209051e314407780a3015a01f43ab8936802b003c02f8029004608c469d813509ee208c5b3818d002a0b4c09a8ad50336029c24e8dc08053017c113805701363aec002803f005e008c01b803102f200a402180028053015c04d80bd0052054a01bc04f008a0bfc01b8047015202f40a9404780ae026c75d8042806300c402b809b1d76001401f804f005e008c02280b9013e00dc021c4f7290100de01f805705b61d6c0264031800a00fc300830b006202dc0bc80e9015a03b2018c0050616008c35c860300ae026c01f8411011e0f7c06884f7075500be02f802e805313dc014402f800a3ddc0218411004600bc023804500ae013c11380850062026c1188189009a) (ReplayFast.packedGroup 3 0x2a7401582d116c10016025805f000202f403280b306be04b48078004800f039c01c400181c2002402f822709ee01ec00a800b010e00045f98d85000e365c020800c800f0384004805f044e005427b807b000237940038e751b5100360708009009e017c074822709ee01ec00d800d0091006e004805f00da013c27b801a80030384038800900da013c02f822709ee01ec00a800b0906001c1188dcd000210e43d787cb27ba17646e980831ad603a401f801700ce0214026400181c20024038805f00da013c6e6822709ee01ec00a800b04620004013803b039617640418d931ad603a400dc085002e019a003c0e10012)) (q (ReplayFast.packedGroup 2 0x941048231044e001401880a9000e03ec6e98dd501d200cc8a38d0c800f01c49ee87e90fd61ec43df8ad121f10016000864d17fe17645c4817517ed000e25e805f0096013c03183450462001c0c68227092202c40018069275a1f1c035805d01560902001c05f000200140018013004e010406391d9201e) (q (ReplayFast.packedGroup 1 0x1444a374003800613dc0044003800a000c037805f000204ac6f38da9044e428c6f240058002003a001c0e1009e017c038800100da000c01f801700c6) (ReplayFast.packedGroup 0 0x17c11380010032000c85580010006004400280a70449001600080190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33100 : (runProg 6 (evenMask 217) (s33100,get4 s33100 0) p33100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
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
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h46 h71 h80 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s33100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z5089,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1585 91),Z6094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2930 121),Z7186,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4180,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,Z5346,Z1113,Z1113⟩,⟨(R u46 (R u34 Z2122 34) 46),(R Z6506 u108 108),(R u46 (R u34 Z2122 34) 46),(R u46 (R u34 Z2122 34) 46)⟩,⟨Z3105,Z7338,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z544 91),Z4512,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,Z5622,Z1347,Z1347⟩,⟨(R u121 Z2516 121),(R Z6793 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,(R Z7577 u85 85),Z3277,Z3277⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4958,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1495 u85 85),(R Z5869 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2703 37),Z6923,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3536,Z7732,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1012,Z5112,Z1012,Z1012⟩,⟨Z1647,(R Z6244 u85 85),Z1647,Z1647⟩,⟨Z2946,(R Z7224 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4272,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1145 u85 85),Z5392,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2193,(R Z6644 u108 108),Z2193,Z2193⟩,⟨(R u46 Z3166 46),Z7394,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z605,Z4616,Z605,Z605⟩,⟨(R u27 Z1377 27),Z5693,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2580,(R Z6815 u85 85),Z2580,Z2580⟩,⟨Z3317,(R Z7624 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4998 u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1512,Z5976,Z1512,Z1512⟩,⟨Z2766,(R Z6959 u85 85),Z2766,Z2766⟩,⟨Z3604,(R Z7831 u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1033,Z5146,Z1033,Z1033⟩,⟨Z1765,Z6388,Z1765,Z1765⟩,⟨(R u121 Z2978 121),Z7247,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z459,(R Z4356 u120 120),Z459,Z459⟩,⟨Z1208,Z5452,Z1208,Z1208⟩,⟨(R u37 Z2291 37),(R Z6718 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3206,Z7511,Z3206,Z3206⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1394,Z5729,Z1394,Z1394⟩,⟨Z2627,(R Z6849 u108 108),Z2627,Z2627⟩,⟨Z3394,Z7658,Z3394,Z3394⟩⟩,⟨⟨Z896,Z5030,Z896,Z896⟩,⟨Z1533,Z6023,Z1533,Z1533⟩,⟨(R (R Z2805 u102 102) u120 120),Z6983,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1097,(R Z5189 u120 120),Z1097,Z1097⟩,⟨(R u101 Z1899 101),(R Z6438 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3064,Z7309,Z3064,Z3064⟩⟩,⟨⟨Z497,Z4436,Z497,Z497⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5499 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2403 u48 48),(R Z6757 u108 108),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3251,(R Z7551 u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u46 Z681 46),Z4918,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1426 91),(R Z5803 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2662,Z6901,Z2662,Z2662⟩,⟨Z3488,Z7701,Z3488,Z3488⟩⟩,⟨⟨Z922,Z5055,Z922,Z922⟩,⟨Z1549,Z6058,Z1549,Z1549⟩,⟨Z2861,(R Z7020 u108 108),Z2861,Z2861⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z5096,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1592 91),Z6172,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2934 121),Z7206,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z259 8),Z4204,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1133,Z5357,Z1133,Z1133⟩,⟨(R u34 Z2132 34),Z6520,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z3132 121),Z7344,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4536,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5641,Z1351,Z1351⟩,⟨(R u121 Z2529 121),(R Z6799 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3290 u48 48),(R Z7584 u85 85),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z724,Z4980,Z724,Z724⟩,⟨Z1500,Z5878,Z1500,Z1500⟩,⟨(R u37 Z2720 37),Z6929,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3564,(R Z7781 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z5116,Z1016,Z1016⟩,⟨(R Z1655 u80 80),Z6288,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2950 57),Z7229,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4296,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1152,Z5405,Z1152,Z1152⟩,⟨(R Z2220 u108 108),Z6674,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u46 Z3174 46),(R (R Z7494 u85 85) u108 108),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4636 u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1381 91),Z5700,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2589,(R Z6822 u108 108),Z2589,Z2589⟩,⟨Z3324,(R Z7631 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5004,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1516,Z5984,Z1516,Z1516⟩,⟨(R Z2776 u38 38),(R Z6966 u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,Z7847,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3891,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1038,(R Z5161 u120 120),Z1038,Z1038⟩,⟨(R u100 Z1799 100),Z6396,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2982 121),Z7264,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z478,Z4372,Z478,Z478⟩,⟨(R u8 Z1215 8),Z5462,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2320 101),(R Z6724 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3210 u110 110),Z7518,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4720 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5741,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2644,(R Z6864 u108 108),Z2644,Z2644⟩,⟨Z3415,(R Z7670 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z905,Z5035,Z905,Z905⟩,⟨Z1537,Z6038,Z1537,Z1537⟩,⟨Z2815,Z6989,Z2815,Z2815⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨Z1101,Z5244,Z1101,Z1101⟩,⟨(R u37 Z1970 37),Z6450,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3074,Z7318,Z3074,Z3074⟩⟩,⟨⟨Z502,(R Z4456 u120 120),Z502,Z502⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5505 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u112 Z2411 112),Z6762,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3259,Z7561,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z685 16),Z4935,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1430 91),Z5814,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2675,Z6906,Z2675,Z2675⟩,⟨Z3496,(R Z7714 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z927,(R Z5069 u120 120),Z927,Z927⟩,⟨Z1553,(R Z6073 u108 108),Z1553,Z1553⟩,⟨Z2868,Z7029,Z2868,Z2868⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z5100,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1606,(R Z6206 u108 108),Z1606,Z1606⟩,⟨(R u121 Z2938 121),Z7212,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4240 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1137,Z5364,Z1137,Z1137⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z6530,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3142 121),Z7351,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨Z1355,(R Z5648 u120 120),Z1355,Z1355⟩,⟨(R u34 Z2553 34),Z6804,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨(R u112 Z3296 112),(R (R Z7598 u85 85) u108 108),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4987 u120 120),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1504,Z5956,Z1504,Z1504⟩,⟨(R u101 Z2738 101),Z6947,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3574,(R Z7823 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,Z5125,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6358,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2954 57),Z7235,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4312,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u71 Z1182 71),(R Z5412 u120 120),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2233,Z6702,Z2233,Z2233⟩,⟨Z3186,(R Z7499 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R u91 Z1385 91),Z5707,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2593 u98 98),Z6828,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3339,Z7638,Z3339,Z3339⟩⟩,⟨⟨Z830,Z5010,Z830,Z830⟩,⟨Z1520,(R Z6004 u108 108),Z1520,Z1520⟩,⟨Z2784,(R Z6970 u85 85),Z2784,Z2784⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1044,(R Z5179 u120 120),Z1044,Z1044⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6406 u85 85),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7276 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z483,Z4400,Z483,Z483⟩,⟨(R u8 Z1220 8),Z5479,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),Z6729,(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨Z3220,Z7535,Z3220,Z3220⟩⟩,⟨⟨(R u16 Z673 16),Z4905,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1402 27),(R Z5747 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2648,(R Z6868 u108 108),Z2648,Z2648⟩,⟨Z3441,Z7679,Z3441,Z3441⟩⟩,⟨⟨Z910,Z5045,Z910,Z910⟩,⟨Z1541,(R Z6049 u85 85),Z1541,Z1541⟩,⟨Z2845,Z7004,Z2845,Z2845⟩,Z3697⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4140,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u121 Z2093 121),(R Z6468 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3091,(R Z7323 u85 85),Z3091,Z3091⟩⟩,⟨⟨Z508,Z4472,Z508,Z508⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5526,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2418 112),Z6768,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3264,Z7565,Z3264,Z3264⟩⟩,⟨⟨(R u46 Z689 46),Z4946,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1455,Z5829,Z1455,Z1455⟩,⟨Z2682,Z6913,Z2682,Z2682⟩,⟨Z3512,Z7723,Z3512,Z3512⟩⟩,⟨⟨Z932,Z5079,Z932,Z932⟩,⟨(R u27 Z1560 27),Z6082,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2877,Z7033,Z2877,Z2877⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z5107,Z1002,Z1002⟩,⟨Z1628,Z6228,Z1628,Z1628⟩,⟨(R u121 Z2942 121),(R Z7218 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 Z343 71),Z4256,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1141,Z5370,Z1141,Z1141⟩,⟨Z2170,(R Z6634 u108 108),Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z7381 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z580,Z4600,Z580,Z580⟩,⟨(R u27 Z1363 27),Z5652,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2563,(R Z6809 u85 85),Z2563,Z2563⟩,⟨Z3303,(R (R Z7615 u85 85) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u71 Z768 71),Z4993,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1508,Z5968,Z1508,Z1508⟩,⟨Z2758,Z6955,Z2758,Z2758⟩,⟨Z3589,(R Z7827 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3874,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1029,(R Z5134 u120 120),Z1029,Z1029⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z6374 u108 108),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2974 121),Z7243,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),Z5431,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2249 u36 36) u48 48),Z6708,(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3197,Z7507,Z3197,Z3197⟩⟩,⟨⟨Z643,Z4688,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5722,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,⟨Z3375,(R Z7653 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z878 u85 85),(R Z5025 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1529,Z6018,Z1529,Z1529⟩,⟨(R (R Z2800 u102 102) u120 120),Z6977,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1067,(R Z5183 u120 120),Z1067,Z1067⟩,⟨(R u37 Z1881 37),(R (R Z6424 u85 85) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7289,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z488,Z4416,Z488,Z488⟩,⟨Z1232,Z5487,Z1232,Z1232⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),(R Z6751 u85 85),(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3239,(R Z7547 u108 108),Z3239,Z3239⟩⟩,⟨⟨Z677,Z4912,Z677,Z677⟩,⟨(R u91 Z1422 91),Z5751,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2654,Z6879,Z2654,Z2654⟩,⟨Z3447,Z7684,Z3447,Z3447⟩⟩,⟨⟨Z916,(R Z5051 u120 120),Z916,Z916⟩,⟨Z1545,Z6053,Z1545,Z1545⟩,⟨(R (R Z2855 u103 103) u120 120),Z7008,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4160,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1109,Z5322,Z1109,Z1109⟩,⟨(R u121 Z2109 121),Z6482,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3100,(R Z7330 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u27 Z522 27),Z4496,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1330,Z5599,Z1330,Z1330⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),Z6775,(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112)⟩,⟨Z3269,(R (R Z7571 u85 85) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z703,Z4951,Z703,Z703⟩,⟨Z1470,(R Z5857 u120 120),Z1470,Z1470⟩,⟨(R u100 Z2689 100),Z6918,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨Z936,Z5085,Z936,Z936⟩,⟨(R u27 Z1571 27),Z6089,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2885 u40 40),(R Z7175 u85 85),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1586 91),Z6096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2931 121),(R Z7202 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4184,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R Z5348 u120 120),Z1114,Z1114⟩,⟨(R u46 (R u34 Z2128 34) 46),Z6514,(R u46 (R u34 Z2128 34) 46),(R u46 (R u34 Z2128 34) 46)⟩,⟨(R u57 Z3106 57),Z7339,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4520,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,Z5623,Z1348,Z1348⟩,⟨(R u121 Z2519 121),Z6794,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3279,(R Z7579 u85 85),Z3279,Z3279⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4960,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1496,(R Z5870 u120 120),Z1496,Z1496⟩,⟨(R u37 Z2710 37),(R Z6925 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3538,(R Z7777 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z5113,Z1013,Z1013⟩,⟨Z1650,Z6246,Z1650,Z1650⟩,⟨(R u57 Z2947 57),(R Z7225 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4280,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R Z1146 u85 85),(R Z5393 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2207,(R Z6648 u108 108),Z2207,Z2207⟩,⟨(R u46 Z3168 46),Z7396,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R Z612 u80 80),Z4620,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1378 91),(R Z5694 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2582,(R Z6816 u85 85),Z2582,Z2582⟩,⟨Z3318,(R Z7625 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4999,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1513,(R Z5978 u85 85),Z1513,Z1513⟩,⟨Z2768,(R Z6960 u85 85),Z2768,Z2768⟩,⟨Z3613,(R Z7832 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,Z5157,Z1034,Z1034⟩,⟨(R (R Z1786 u33 33) u36 36),Z6390,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2979 121),(R Z7258 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z462,Z4360,Z462,Z462⟩,⟨(R u8 Z1209 8),Z5458,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2313 101),Z6719,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3207 u110 110),Z7513,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z660,Z4708,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5730,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩,⟨Z3395,Z7659,Z3395,Z3395⟩⟩,⟨⟨Z898,Z5031,Z898,Z898⟩,⟨Z1534,Z6028,Z1534,Z1534⟩,⟨Z2806,(R Z6985 u108 108),Z2806,Z2806⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1098,Z5190,Z1098,Z1098⟩,⟨(R u101 Z1901 101),(R Z6440 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3069,(R Z7313 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z498,Z4440,Z498,Z498⟩,⟨(R (R Z1253 u72 72) u120 120),Z5500,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2404 u48 48),Z6759,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3253,Z7557,Z3253,Z3253⟩⟩,⟨⟨(R u16 Z682 16),Z4919,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1427 91),Z5804,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2665,Z6903,Z2665,Z2665⟩,⟨Z3491,Z7702,Z3491,Z3491⟩⟩,⟨⟨Z924,Z5056,Z924,Z924⟩,⟨Z1550,Z6060,Z1550,Z1550⟩,⟨Z2863,(R Z7021 u108 108),Z2863,Z2863⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5097,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1596 91),Z6178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2935 121),(R Z7208 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z261 8),Z4212,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1134,(R Z5359 u120 120),Z1134,Z1134⟩,⟨(R u46 (R u34 Z2134 34) 46),Z6524,(R u46 (R u34 Z2134 34) 46),(R u46 (R u34 Z2134 34) 46)⟩,⟨(R u121 Z3136 121),(R Z7346 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4540 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1352,Z5642,Z1352,Z1352⟩,⟨(R u121 Z2532 121),Z6801,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,(R Z7585 u85 85),Z3291,Z3291⟩⟩,⟨⟨(R u16 Z725 16),Z4982,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1501,Z5953,Z1501,Z1501⟩,⟨(R u101 Z2729 101),Z6930,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3566,Z7788,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z5118,Z1018,Z1018⟩,⟨(R Z1656 u80 80),Z6290,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2951 57),(R Z7231 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),(R Z4300 u120 120),(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1170,Z5406,Z1170,Z1170⟩,⟨(R Z2221 u108 108),Z6690,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u46 Z3177 46),(R Z7496 u85 85),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4640,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1382 91),(R Z5702 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2590 u98 98),Z6824,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3325,(R Z7632 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5006,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1517,Z5986,Z1517,Z1517⟩,⟨(R Z2777 u38 38),(R Z6967 u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,Z7849,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,⟨Z1039,Z5162,Z1039,Z1039⟩,⟨(R Z1817 u103 103),(R Z6401 u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2998,(R Z7273 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z480,Z4376,Z480,Z480⟩,⟨(R u8 Z1217 8),Z5463,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z2322 101),Z6726,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨(R Z670 u69 69),Z4724,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5743 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2645,(R Z6865 u108 108),Z2645,Z2645⟩,⟨Z3417,(R Z7671 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z906,Z5042,Z906,Z906⟩,⟨Z1538,Z6040,Z1538,Z1538⟩,⟨Z2824,Z6990,Z2824,Z2824⟩,Z3666⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4128,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1102,Z5245,Z1102,Z1102⟩,⟨(R u37 Z1972 37),Z6458,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3075,Z7319,Z3075,Z3075⟩⟩,⟨⟨Z504,Z4460,Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5507,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 Z2412 112),Z6765,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3260,Z7562,Z3260,Z3260⟩⟩,⟨⟨(R u46 (R u16 Z686 16) 46),Z4940,(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨Z1446,Z5816,Z1446,Z1446⟩,⟨(R u100 Z2676 100),Z6908,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3508,(R Z7715 u108 108),Z3508,Z3508⟩⟩,⟨⟨Z929,Z5073,Z929,Z929⟩,⟨(R u27 Z1554 27),(R Z6074 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2870,Z7030,Z2870,Z2870⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5101,Z985,Z985⟩,⟨(R u16 Z1620 16),(R Z6208 u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2939 121),Z7213,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4244,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1138,Z5365,Z1138,Z1138⟩,⟨(R (R Z2167 u98 98) u108 108),Z6532,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3143 121),Z7352,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z574,Z4552,Z574,Z574⟩,⟨Z1356,(R Z5649 u120 120),Z1356,Z1356⟩,⟨Z2554,Z6805,Z2554,Z2554⟩,⟨Z3297,(R Z7602 u85 85),Z3297,Z3297⟩⟩,⟨⟨(R u71 Z761 71),Z4988,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨(R u101 Z2740 101),Z6950,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3575,(R Z7824 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,Z5127,Z1026,Z1026⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6360,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2955 57),Z7237,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4320,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u71 Z1184 71),(R Z5413 u120 120),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2239,Z6704,Z2239,Z2239⟩,⟨Z3188,(R Z7500 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z639,(R Z4680 u120 120),Z639,Z639⟩,⟨(R u91 Z1387 91),Z5717,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2594,Z6830,Z2594,Z2594⟩,⟨Z3341,Z7639,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z836 1),Z5021,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1524,Z6014,Z1524,Z1524⟩,⟨Z2786,Z6971,Z2786,Z2786⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1063,Z5180,Z1063,Z1063⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6408 u85 85),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7277 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z484,Z4404,Z484,Z484⟩,⟨(R u8 Z1221 8),Z5480,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),Z6730,(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨Z3232,Z7536,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z674 16),Z4906,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1403 27),(R Z5748 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2649,Z6875,Z2649,Z2649⟩,⟨Z3443,Z7681,Z3443,Z3443⟩⟩,⟨⟨Z911,Z5046,Z911,Z911⟩,⟨Z1542,(R Z6050 u85 85),Z1542,Z1542⟩,⟨Z2847,Z7005,Z2847,Z2847⟩,Z3716⟩⟩,⟨⟨⟨Z175,Z4144,Z175,Z175⟩,⟨Z1106,Z5316,Z1106,Z1106⟩,⟨(R u121 Z2096 121),Z6474,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3093,(R (R Z7325 u85 85) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z509,Z4480,Z509,Z509⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨Z2421,Z6770,Z2421,Z2421⟩,⟨Z3265,Z7566,Z3265,Z3265⟩⟩,⟨⟨(R u46 Z690 46),Z4947,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1456,(R Z5853 u120 120),Z1456,Z1456⟩,⟨(R u100 Z2683 100),Z6914,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3515,Z7724,Z3515,Z3515⟩⟩,⟨⟨Z933,Z5082,Z933,Z933⟩,⟨(R u27 Z1564 27),Z6084,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2880 u40 40),Z7034,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5109,Z1005,Z1005⟩,⟨Z1636,Z6238,Z1636,Z1636⟩,⟨(R u121 Z2943 121),(R (R Z7220 u85 85) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4260,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1142 u85 85),Z5371,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2172,(R Z6636 u108 108),Z2172,Z2172⟩,⟨Z3155,(R Z7382 u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z583 16),Z4604,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u27 Z1364 27),Z5660,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2568,(R (R Z6811 u85 85) u108 108),Z2568,Z2568⟩,⟨(R u112 Z3306 112),(R (R Z7616 u85 85) u108 108),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u71 Z770 71),Z4994,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1509,Z5973,Z1509,Z1509⟩,⟨Z2760,Z6956,Z2760,Z2760⟩,⟨Z3591,(R Z7828 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3875,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1030,Z5136,Z1030,Z1030⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6376 u108 108),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2975 121),Z7244,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4340,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z2276,Z6714,Z2276,Z2276⟩,⟨Z3199,Z7508,Z3199,Z3199⟩⟩,⟨⟨Z645,Z4692,Z645,Z645⟩,⟨(R u91 Z1391 91),Z5723,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2616,Z6836,Z2616,Z2616⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩,⟨⟨Z883,Z5026,Z883,Z883⟩,⟨Z1530,Z6019,Z1530,Z1530⟩,⟨(R (R Z2802 u102 102) u120 120),Z6978,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1068,Z5184,Z1068,Z1068⟩,⟨(R u37 Z1885 37),(R Z6432 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7290,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z491,Z4420,Z491,Z491⟩,⟨Z1238,Z5494,Z1238,Z1238⟩,⟨Z2382,Z6752,Z2382,Z2382⟩,⟨Z3240,(R Z7548 u108 108),Z3240,Z3240⟩⟩,⟨⟨(R u46 Z678 46),Z4913,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1423 91),Z5752,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2656,Z6880,Z2656,Z2656⟩,⟨Z3449,Z7685,Z3449,Z3449⟩⟩,⟨⟨Z918,(R Z5052 u120 120),Z918,Z918⟩,⟨Z1546,Z6054,Z1546,Z1546⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7017 u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4168,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1110,(R Z5323 u120 120),Z1110,Z1110⟩,⟨Z2112,Z6484,Z2112,Z2112⟩,⟨(R Z3101 u108 108),(R Z7331 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4500 u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1331,Z5600,Z1331,Z1331⟩,⟨Z2488,Z6776,Z2488,Z2488⟩,⟨Z3271,(R Z7573 u85 85),Z3271,Z3271⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1476,(R Z5858 u120 120),Z1476,Z1476⟩,⟨(R u100 Z2693 100),(R Z6919 u85 85),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3522,Z7729,Z3522,Z3522⟩⟩,⟨⟨(R u27 Z941 27),Z5086,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1572 27),Z6090,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2915 57),Z7176,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),Z5091,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1590 91),Z6098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2932 121),Z7203,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4188,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1115,Z5349,Z1115,Z1115⟩,⟨(R u46 Z2129 46),Z6516,(R u46 Z2129 46),(R u46 Z2129 46)⟩,⟨(R u57 Z3112 57),Z7340,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4524,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1349,(R Z5639 u120 120),Z1349,Z1349⟩,⟨(R u121 Z2523 121),Z6795,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3282,(R (R Z7581 u85 85) u108 108),Z3282,Z3282⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4963,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1498 u85 85),(R Z5871 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2716 37),Z6927,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3539,(R Z7779 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1014,Z5114,Z1014,Z1014⟩,⟨(R Z1653 u80 80),Z6248,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2948 57),(R Z7226 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z365 8),Z4284,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1147,Z5403,Z1147,Z1147⟩,⟨(R Z2217 u108 108),(R Z6650 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u46 Z3172 46),(R Z7489 u85 85),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4628,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1379 91),Z5696,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2585,(R Z6817 u85 85),Z2585,Z2585⟩,⟨Z3321,(R Z7627 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z783 16),Z5000,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1514,(R Z5980 u85 85),Z1514,Z1514⟩,⟨Z2771,(R Z6962 u85 85),Z2771,Z2771⟩,⟨Z3614,Z7843,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5159,Z1036,Z1036⟩,⟨(R (R Z1787 u33 33) u36 36),Z6392,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2980 121),Z7261,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z471,Z4364,Z471,Z471⟩,⟨(R u8 Z1211 8),(R Z5460 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z2316 101),Z6720,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3208 u110 110),(R Z7515 u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4712 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z5738,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2641,Z6854,Z2641,Z2641⟩,⟨Z3412,(R Z7668 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z901,(R Z5032 u120 120),Z901,Z901⟩,⟨Z1535,Z6034,Z1535,Z1535⟩,⟨Z2811,Z6987,Z2811,Z2811⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1099,Z5191,Z1099,Z1099⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6442 u85 85),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z3071,Z7316,Z3071,Z3071⟩⟩,⟨⟨Z499,Z4448,Z499,Z499⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5503 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2406 u48 48),Z6760,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3257,Z7558,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z683 16),Z4922,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1428 91),(R Z5812 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2670 u36 36),(R Z6904 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3493,Z7704,Z3493,Z3493⟩⟩,⟨⟨Z925,Z5059,Z925,Z925⟩,⟨Z1551,Z6066,Z1551,Z1551⟩,⟨Z2864,Z7027,Z2864,Z2864⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R Z5098 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1597 91),Z6180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2936 121),Z7210,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4232,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1135,Z5360,Z1135,Z1135⟩,⟨(R u46 (R u34 Z2135 34) 46),Z6526,(R u46 (R u34 Z2135 34) 46),(R u46 (R u34 Z2135 34) 46)⟩,⟨(R u121 Z3137 121),Z7349,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1353,Z5644,Z1353,Z1353⟩,⟨Z2537,Z6802,Z2537,Z2537⟩,⟨(R u112 Z3293 112),(R Z7586 u85 85),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u16 Z727 16),Z4985,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1502,Z5954,Z1502,Z1502⟩,⟨(R u101 Z2732 101),Z6931,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3568,Z7791,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5123 u120 120),Z1019,Z1019⟩,⟨(R Z1657 u80 80),(R Z6350 u85 85),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2952 57),Z7233,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z406,Z4304,Z406,Z406⟩,⟨(R Z1173 u7 7),(R Z5408 u120 120),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2226,Z6692,Z2226,Z2226⟩,⟨(R u46 Z3178 46),(R Z7497 u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4644,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1383 91),(R Z5703 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2591 u98 98),Z6826,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3326,Z7634,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5008 u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1518,Z5988,Z1518,Z1518⟩,⟨(R Z2778 u38 38),(R Z6968 u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,Z7850,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1040,Z5163,Z1040,Z1040⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6402 u85 85),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2999,(R Z7274 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z481,Z4380,Z481,Z481⟩,⟨(R u8 Z1218 8),Z5473,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2325 u110 110),Z6727,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3213,Z7521,Z3213,Z3213⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5744,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2646,(R Z6866 u108 108),Z2646,Z2646⟩,⟨Z3420,(R Z7672 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z908,(R Z5043 u120 120),Z908,Z908⟩,⟨Z1539,Z6046,Z1539,Z1539⟩,⟨Z2829,Z6991,Z2829,Z2829⟩,Z3668⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4132,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1103,Z5255,Z1103,Z1103⟩,⟨(R u57 Z2067 57),Z6460,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3076,(R Z7320 u85 85),Z3076,Z3076⟩⟩,⟨⟨Z506,Z4464,Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5508,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 Z2414 112),(R Z6766 u85 85),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3262,Z7563,Z3262,Z3262⟩⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z4941,(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1447,Z5825,Z1447,Z1447⟩,⟨Z2677,(R Z6910 u108 108),Z2677,Z2677⟩,⟨Z3509,(R Z7716 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z930,Z5074,Z930,Z930⟩,⟨(R u27 Z1558 27),(R Z6075 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2872,Z7031,Z2872,Z2872⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5103,Z989,Z989⟩,⟨(R u16 Z1622 16),Z6214,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2940 121),Z7214,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4248,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1139,Z5367,Z1139,Z1139⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z6576 u108 108),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z3144 121),(R Z7379 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4592,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1357,Z5650,Z1357,Z1357⟩,⟨(R u34 Z2557 34),(R Z6806 u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨(R u112 Z3300 112),(R (R Z7613 u85 85) u108 108),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u71 Z764 71),Z4989,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1506,Z5964,Z1506,Z1506⟩,⟨(R Z2748 u85 85),(R Z6952 u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3577,(R Z7825 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3868,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1027,Z5129,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6366,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2956 57),Z7239,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4324,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u71 Z1193 71),(R Z5414 u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2244 u36 36) u48 48),Z6706,(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨Z3193,Z7501,Z3193,Z3193⟩⟩,⟨⟨Z640,Z4684,Z640,Z640⟩,⟨(R u91 Z1388 91),Z5719,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2600,(R Z6832 u108 108),Z2600,Z2600⟩,⟨Z3359,Z7640,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z859 65),Z5023,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1527,Z6016,Z1527,Z1527⟩,⟨Z2788,Z6973,Z2788,Z2788⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,Z5181,Z1065,Z1065⟩,⟨(R u37 Z1879 37),(R Z6416 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7284,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z485,(R Z4408 u120 120),Z485,Z485⟩,⟨Z1228,(R Z5484 u120 120),Z1228,Z1228⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),Z6748,(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨Z3233,Z7537,Z3233,Z3233⟩⟩,⟨⟨(R u46 (R u16 Z675 16) 46),Z4908,(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u27 Z1404 27),(R Z5749 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2651,Z6876,Z2651,Z2651⟩,⟨Z3445,Z7682,Z3445,Z3445⟩⟩,⟨⟨Z913,(R Z5047 u120 120),Z913,Z913⟩,⟨Z1543,(R Z6051 u85 85),Z1543,Z1543⟩,⟨Z2850,Z7006,Z2850,Z2850⟩,Z3726⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4148,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1107,Z5318,Z1107,Z1107⟩,⟨(R u121 Z2102 121),Z6478,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3096,(R Z7328 u85 85),Z3096,Z3096⟩⟩,⟨⟨Z510,Z4484,Z510,Z510⟩,⟨Z1324,(R Z5594 u120 120),Z1324,Z1324⟩,⟨(R Z2434 u103 103),(R Z6772 u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3266,(R Z7567 u85 85),Z3266,Z3266⟩⟩,⟨⟨(R u46 Z691 46),(R Z4948 u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨(R u100 Z2687 100),Z6915,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3517,Z7725,Z3517,Z3517⟩⟩,⟨⟨Z934,Z5083,Z934,Z934⟩,⟨(R u27 Z1565 27),Z6086,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2881,Z7035,Z2881,Z2881⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,Z5110,Z1008,Z1008⟩,⟨Z1641,Z6240,Z1641,Z1641⟩,⟨(R u121 Z2944 121),(R Z7222 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4264,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1143 u85 85),Z5384,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2175,(R Z6640 u108 108),Z2175,Z2175⟩,⟨Z3158,Z7389,Z3158,Z3158⟩⟩,⟨⟨Z589,(R Z4608 u120 120),Z589,Z589⟩,⟨(R u27 Z1371 27),Z5661,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2574,(R Z6813 u85 85),Z2574,Z2574⟩,⟨(R u112 Z3309 112),(R (R Z7617 u85 85) u108 108),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R Z773 u80 80),Z4996,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1510,Z5974,Z1510,Z1510⟩,⟨Z2762,Z6957,Z2762,Z2762⟩,⟨Z3598,(R Z7829 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5139,Z1031,Z1031⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6384,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u121 Z2976 121),Z7245,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1204 8),Z5441,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6715,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3202,Z7509,Z3202,Z3202⟩⟩,⟨⟨Z647,(R Z4696 u120 120),Z647,Z647⟩,⟨(R u91 Z1392 91),Z5724,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2621,Z6837,Z2621,Z2621⟩,⟨Z3378,Z7656,Z3378,Z3378⟩⟩,⟨⟨Z885,Z5027,Z885,Z885⟩,⟨Z1531,Z6020,Z1531,Z1531⟩,⟨(R (R Z2803 u102 102) u120 120),Z6979,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5187 u120 120),Z1095,Z1095⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6434 u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7291,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z495,Z4424,Z495,Z495⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5495 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2399,Z6753,Z2399,Z2399⟩,⟨Z3245,(R Z7549 u108 108),Z3245,Z3245⟩⟩,⟨⟨Z679,Z4915,Z679,Z679⟩,⟨(R u91 Z1424 91),Z5790,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2658,Z6881,Z2658,Z2658⟩,⟨Z3470,Z7686,Z3470,Z3470⟩⟩,⟨⟨Z920,(R Z5053 u120 120),Z920,Z920⟩,⟨Z1547,Z6055,Z1547,Z1547⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7018 u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4172,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1111,Z5334,Z1111,Z1111⟩,⟨Z2117,Z6486,Z2117,Z2117⟩,⟨(R Z3102 u108 108),Z7332,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z531 27),Z4504,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1344,(R Z5604 u120 120),Z1344,Z1344⟩,⟨(R u57 Z2490 57),Z6777,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3273,(R Z7574 u85 85),Z3273,Z3273⟩⟩,⟨⟨Z714,Z4955,Z714,Z714⟩,⟨Z1483,Z5860,Z1483,Z1483⟩,⟨(R Z2695 u120 120),Z6920,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3524,Z7730,Z3524,Z3524⟩⟩,⟨⟨(R u27 Z945 27),Z5087,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1580 91),Z6091,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2916 57),Z7177,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z971 91),Z5093,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2933 121),Z7204,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨Z1132,Z5350,Z1132,Z1132⟩,⟨(R u46 Z2130 46),Z6518,(R u46 Z2130 46),(R u46 Z2130 46)⟩,⟨(R u57 Z3118 57),Z7342,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4532,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1350,Z5640,Z1350,Z1350⟩,⟨(R u121 Z2525 121),Z6797,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3288 u48 48),(R Z7583 u85 85),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4965,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1499 u85 85),Z5872,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2719 37),Z6928,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3563,(R Z7780 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1015,Z5115,Z1015,Z1015⟩,⟨Z1654,(R Z6266 u108 108),Z1654,Z1654⟩,⟨(R u57 Z2949 57),Z7227,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4292,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1148,(R Z5404 u120 120),Z1148,Z1148⟩,⟨(R Z2219 u108 108),(R Z6652 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3173,(R Z7492 u85 85),Z3173,Z3173⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4632,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1380 91),Z5697,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2588 u98 98),Z6818,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3322,(R Z7629 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5003,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1515,Z5982,Z1515,Z1515⟩,⟨(R Z2774 u38 38),(R (R Z6964 u85 85) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,Z5160,Z1037,Z1037⟩,⟨(R (R Z1788 u33 33) u36 36),Z6394,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2981 121),Z7262,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z475,Z4368,Z475,Z475⟩,⟨(R u8 Z1213 8),Z5461,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2317 101),Z6722,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3209 u110 110),Z7517,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4716 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5739 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2642,Z6855,Z2642,Z2642⟩,⟨Z3413,(R Z7669 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z904,Z5034,Z904,Z904⟩,⟨Z1536,Z6036,Z1536,Z1536⟩,⟨Z2813,Z6988,Z2813,Z2813⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,Z5192,Z1100,Z1100⟩,⟨(R u37 Z1969 37),(R Z6444 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3073,Z7317,Z3073,Z3073⟩⟩,⟨⟨Z501,Z4452,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5504 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 Z2409 112),Z6761,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3258,Z7559,Z3258,Z3258⟩⟩,⟨⟨(R u46 (R u16 Z684 16) 46),Z4928,(R u46 (R u16 Z684 16) 46),(R u46 (R u16 Z684 16) 46)⟩,⟨(R u91 Z1429 91),(R Z5813 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2673 u36 36),Z6905,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3495,(R Z7713 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z926,Z5067,Z926,Z926⟩,⟨Z1552,Z6068,Z1552,Z1552⟩,⟨Z2866,Z7028,Z2866,Z2866⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3823,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z980 91),Z5099,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1598 91),Z6186,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2937 121),Z7211,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨Z1136,Z5361,Z1136,Z1136⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6528,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3138 121),Z7350,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z560,Z4545,Z560,Z560⟩,⟨Z1354,(R Z5647 u120 120),Z1354,Z1354⟩,⟨Z2541,Z6803,Z2541,Z2541⟩,⟨Z3294,(R Z7587 u85 85),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z728 16),Z4986,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1503,Z5955,Z1503,Z1503⟩,⟨(R u101 Z2734 101),(R Z6946 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3572,Z7795,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3863,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1021,Z5124,Z1021,Z1021⟩,⟨(R Z1658 u80 80),Z6354,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2953 57),Z7234,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4308,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u71 Z1180 71),Z5409,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2227,Z6696,Z2227,Z2227⟩,⟨Z3180,(R Z7498 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5705,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2592 u98 98),Z6827,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3337,(R Z7636 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z5009,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1519,(R Z6002 u108 108),Z1519,Z1519⟩,⟨(R Z2779 u38 38),(R Z6969 u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,Z7852,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,Z5164,Z1041,Z1041⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6403 u85 85),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7275 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z482,Z4392,Z482,Z482⟩,⟨Z1219,Z5478,Z1219,Z1219⟩,⟨(R u46 Z2339 46),Z6728,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3219,(R Z7532 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z672 16),Z4732,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1401 27),Z5745,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2647,(R Z6867 u108 108),Z2647,Z2647⟩,⟨Z3437,Z7678,Z3437,Z3437⟩⟩,⟨⟨Z909,Z5044,Z909,Z909⟩,⟨Z1540,Z6048,Z1540,Z1540⟩,⟨Z2830,(R Z7002 u108 108),Z2830,Z2830⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4136,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨(R Z2086 u33 33),(R Z6466 u108 108),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z3089,(R Z7321 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z507,Z4468,Z507,Z507⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5518,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2415 112),Z6767,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3263,Z7564,Z3263,Z3263⟩⟩,⟨⟨Z688,Z4943,Z688,Z688⟩,⟨Z1449,(R Z5828 u120 120),Z1449,Z1449⟩,⟨(R u100 Z2681 100),Z6912,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3510,(R Z7717 u108 108),Z3510,Z3510⟩⟩,⟨⟨Z931,Z5077,Z931,Z931⟩,⟨(R u27 Z1559 27),(R Z6076 u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2874,Z7032,Z2874,Z2874⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,Z5106,Z1001,Z1001⟩,⟨(R u16 Z1626 16),Z6222,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2941 121),(R Z7216 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4252,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1140,(R Z5369 u120 120),Z1140,Z1140⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z6590,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3149 121),(R Z7380 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z578 16),Z4597,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1358,Z5651,Z1358,Z1358⟩,⟨(R u34 Z2560 34),(R Z6807 u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨(R u112 Z3302 112),(R (R Z7614 u85 85) u108 108),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u71 Z765 71),Z4990,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1507,Z5966,Z1507,Z1507⟩,⟨Z2753,Z6954,Z2753,Z2753⟩,⟨Z3579,(R Z7826 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,Z5132,Z1028,Z1028⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6368,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2973 121),(R Z7241 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u71 Z1194 71),Z5415,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R Z2245 u36 36) u48 48),Z6707,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3195,(R Z7505 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z642,Z4685,Z642,Z642⟩,⟨(R u91 Z1389 91),(R Z5721 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2606,Z6834,Z2606,Z2606⟩,⟨Z3372,Z7642,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z866 65),Z5024,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1528,Z6017,Z1528,Z1528⟩,⟨Z2797,(R Z6975 u108 108),Z2797,Z2797⟩,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1066,Z5182,Z1066,Z1066⟩,⟨(R u37 Z1880 37),(R (R Z6422 u85 85) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7288,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z486,Z4412,Z486,Z486⟩,⟨Z1229,Z5485,Z1229,Z1229⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6750,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3234,Z7538,Z3234,Z3234⟩⟩,⟨⟨Z676,Z4910,Z676,Z676⟩,⟨(R u91 Z1421 91),Z5750,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2652,Z6878,Z2652,Z2652⟩,⟨Z3446,Z7683,Z3446,Z3446⟩⟩,⟨⟨Z914,Z5048,Z914,Z914⟩,⟨Z1544,(R Z6052 u85 85),Z1544,Z1544⟩,⟨(R (R Z2853 u103 103) u120 120),Z7007,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4156,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1108,Z5321,Z1108,Z1108⟩,⟨(R u121 Z2106 121),Z6480,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3099 u108 108),(R Z7329 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z511,Z4492,Z511,Z511⟩,⟨Z1329,Z5596,Z1329,Z1329⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6774,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3268,(R Z7569 u85 85),Z3268,Z3268⟩⟩,⟨⟨Z702,Z4950,Z702,Z702⟩,⟨Z1469,Z5855,Z1469,Z1469⟩,⟨Z2688,Z6916,Z2688,Z2688⟩,⟨Z3519,Z7726,Z3519,Z3519⟩⟩,⟨⟨Z935,(R Z5084 u120 120),Z935,Z935⟩,⟨(R u27 Z1566 27),Z6088,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2884 u40 40),Z7036,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,(R Z5111 u120 120),Z1011,Z1011⟩,⟨Z1643,(R Z6242 u85 85),Z1643,Z1643⟩,⟨(R u121 Z2945 121),(R Z7223 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4268,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1144 u85 85),(R Z5386 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2179,(R Z6642 u108 108),Z2179,Z2179⟩,⟨Z3160,Z7392,Z3160,Z3160⟩⟩,⟨⟨Z593,Z4612,Z593,Z593⟩,⟨(R u27 Z1374 27),Z5678,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2578,(R Z6814 u85 85),Z2578,Z2578⟩,⟨(R Z3312 u120 120),(R Z7623 u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u16 Z778 16),Z4997,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1511,Z5975,Z1511,Z1511⟩,⟨Z2764,Z6958,Z2764,Z2764⟩,⟨Z3603,(R Z7830 u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5144 u120 120),Z1032,Z1032⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6386,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2977 121),Z7246,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨(R u8 Z1207 8),Z5443,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6717,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3205 u110 110),Z7510,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z648,Z4700,Z648,Z648⟩,⟨(R u91 Z1393 91),Z5726,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2624,Z6838,Z2624,Z2624⟩,⟨Z3380,Z7657,Z3380,Z3380⟩⟩,⟨⟨Z894,Z5028,Z894,Z894⟩,⟨Z1532,Z6021,Z1532,Z1532⟩,⟨(R Z2804 u102 102),Z6981,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1096,(R Z5188 u120 120),Z1096,Z1096⟩,⟨(R u101 Z1898 101),(R Z6436 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3052,Z7292,Z3052,Z3052⟩⟩,⟨⟨Z496,Z4428,Z496,Z496⟩,⟨(R (R Z1251 u72 72) u120 120),Z5497,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨Z3246,(R Z7550 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u46 Z680 46),(R Z4917 u120 120),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1425 91),Z5802,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2660,Z6882,Z2660,Z2660⟩,⟨Z3472,(R Z7698 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z921,Z5054,Z921,Z921⟩,⟨Z1548,Z6056,Z1548,Z1548⟩,⟨Z2860,(R Z7019 u108 108),Z2860,Z2860⟩,Z3745⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4176 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1112,Z5341,Z1112,Z1112⟩,⟨(R u46 Z2118 46),Z6488,(R u46 Z2118 46),(R u46 Z2118 46)⟩,⟨(R Z3103 u108 108),(R Z7336 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z541 91),Z4508,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1345,Z5606,Z1345,Z1345⟩,⟨(R u57 Z2499 57),Z6778,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3275,(R Z7575 u85 85),Z3275,Z3275⟩⟩,⟨⟨(R Z718 u80 80),Z4957,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1494 u85 85),(R Z5863 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2700,Z6921,Z2700,Z2700⟩,⟨Z3525,Z7731,Z3525,Z3525⟩⟩,⟨⟨(R u27 Z954 27),Z5088,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1584 91),Z6092,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2929 57),(R Z7181 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33100 ok33100)
