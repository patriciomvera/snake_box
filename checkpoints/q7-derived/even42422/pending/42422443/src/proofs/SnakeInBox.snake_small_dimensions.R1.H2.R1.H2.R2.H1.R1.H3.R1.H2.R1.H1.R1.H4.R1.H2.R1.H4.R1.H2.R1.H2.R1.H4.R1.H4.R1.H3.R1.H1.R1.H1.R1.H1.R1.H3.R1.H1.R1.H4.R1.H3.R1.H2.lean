import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 8781641061171104284708) (lf 57349)) (node (lf 88255274414894044026257412) (lf 900814493674995736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 16577839214) (lf 1613893) (lf 1613893)) (node (lf 16711753897) (lf 8781713105571002810380) (lf 16711753897) (lf 16711753897))) (node (node (lf 13490004103) (lf 3457381) (lf 1153030364848586822) (lf 13490004103)) (node (lf 130304812884133) (lf 1117002669220626460) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 999906881429028932) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007219) (lf 8781650056275731136526) (lf 2007219) (lf 2007219))) (node (node (lf 1677910025) (lf 878297595452440606) (lf 1677910025) (lf 1677910025)) (node (lf 2023615) (lf 9150539918246993887276) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 129751499767816) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672121417788) (lf 130855172161606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 109964250529850) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 12013633548) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510223393) (lf 103363488743436) (lf 6510223393) (lf 6510223393)) (node (lf 141304224751841) (lf 1071944679626719264) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335431) (lf 3309885) (lf 1071964470836232234) (lf 1335431)) (node (lf 6912598055) (lf 954873082366558232) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 882803943993278496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764565946594) (lf 6936669404126758780942) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1206988891270258698) (lf 3539315) (lf 1071978764487606352) (lf 1206988891270258698)) (node (lf 104465350049934) (lf 7084333437505344225310) (lf 104465350049934) (lf 104465350049934)) (node (lf 121510330785989) (lf 1153030368271532102) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566517) (lf 90170691190816) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673615379) (lf 109964250382376) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 846751500763217928) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 6936696432321592819738) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365592719) (lf 1135014321366990912) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 135799081926668) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 9445426597056309575692) (lf 15772442787) (lf 15772442787)) (node (lf 3178761) (lf 8707755003485306273824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 1062971565098647594) (lf 9463472261)) (node (lf 11342766217) (lf 9371657643955939688476) (lf 11342766217) (lf 11342766217)) (node (lf 745539) (lf 98417297195044) (lf 745539) (lf 745539)) (node (lf 8523735143) (lf 7305649321597894688782) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892837519) (lf 3506559) (lf 13892837519) (lf 13892837519)) (node (lf 417827) (lf 1008916278968844328) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 1153057310131617900) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974951) (lf 122056797306916) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 109962706640940) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 9372081002112122585152) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 8781532959386884407304) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358756543) (lf 8781496940485470027802) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516209176) (lf 1008923977362178134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 891811142040076302) (lf 17114341567) (lf 17114341567)) (node (lf 15369789605) (lf 882782497342308364) (lf 15369789605) (lf 15369789605)) (node (lf 3293455) (lf 9445795903220870905888) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 1062957271447371844) (lf 10134560903)) (node (lf 33538124898341) (lf 7822203199355556839452) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 129754385449002) (lf 7449747535) (lf 7449747535)) (node (lf 8657952849) (lf 9445615749340171108366) (lf 8657952849) (lf 8657952849))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145634328) (lf 7231763262812585050120) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114833147) (lf 120958896275516) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 1035935128356700206) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 1112473779482869768) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 8781713103371979554824) (lf 6510338141) (lf 6510338141)) (node (lf 8658067577) (lf 6936714450018637217824) (lf 8658067577) (lf 8658067577))) (node (node (lf 2885984291) (lf 1135033563021803622) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728441) (lf 2023466) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911075) (lf 9445615748240659480588) (lf 16040911075) (lf 16040911075)) (node (lf 3244321) (lf 8191237164420267802660) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286727) (lf 3506485) (lf 8781713118765142343716) (lf 286727)) (node (lf 95119098552453) (lf 9150359763266782461976) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 98416625795098) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136354878521512) (lf 87970459942926) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 13490266249) (lf 3424615) (lf 9445723866517553774662) (lf 13490266249)) (node (lf 129754989961380) (lf 9371909845535072895004) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698586323) (lf 1071964475467087940) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 87971265249306) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598984) (lf 963877533244899358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361316282518) (lf 9150593961442522431532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 7305604282303086018568) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 15838576720) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357615255) (lf 1116999922454822970) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 1112479277309526028) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490593) (lf 120955675049996) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124410592) (lf 8117414157129253093408) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1597579) (lf 3522881) (lf 999907975236206634) (lf 1597579)) (node (lf 15503532199) (lf 7896161310237346398232) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 135800424103968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 8707556835206096961550) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611119757) (lf 3449251) (lf 1153052355081388112) (lf 11611119757)) (node (lf 1071961176664227982) (lf 6862963506918730334248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 140749501890640) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 108862389141536) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 9298023806540972556346) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 990866690986557448) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 8707583863400931000346) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 123158725681248) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808193998979228) (lf 1112511163147206668) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 720652911562194956) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293449) (lf 999887084515360800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 8117450201319434911804) (lf 13221601413)) (node (lf 12416524425) (lf 8264898035527627112476) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 1112519960850972708) (lf 1695939) (lf 1695939)) (node (lf 140203773485287) (lf 9445471634152094990350) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805698697) (lf 878300893584719896) (lf 10805698697) (lf 10805698697)) (node (lf 1466531) (lf 8265105207707556298792) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 12616957994) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521677) (lf 1008913530458210348) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 1117015866312949856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 8707754990291166740488) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 891797393983979546) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677910169) (lf 1135024766928781398) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 1062947927880466446) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 999876089398771724) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 891802890870800420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 8707854102468317904964) (lf 11208351879)) (node (lf 59927477723179) (lf 8264952078723155656732) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302181903) (lf 140754065293354) (lf 5302181903) (lf 5302181903)) (node (lf 1056877) (lf 8707754993589701623822) (lf 1056877) (lf 1056877))) (node (node (lf 5838725143) (lf 878304192388087836) (lf 5838725143) (lf 5838725143)) (node (lf 417831) (lf 8264979109117012951084) (lf 417831) (lf 417831)) (node (lf 6376104027) (lf 8781289765007005958152) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 140750105870396) (lf 17114816747) (lf 17114816747))) (node (node (lf 990879889489084556) (lf 878304193998700596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311925) (lf 98415417835528) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 6051171644292049518604) (lf 6510338129) (lf 6510338129)) (node (lf 8658067521) (lf 8117306070738196004896) (lf 8658067521) (lf 8658067521))) (node (node (lf 15235063971) (lf 1144052856904466556) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 13289021510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 891802891542118436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 891816085010481194) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 8264925054926368129048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 1062947928685772826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 107761669537806) (lf 7315742763) (lf 7315742763))) (node (node (lf 221195) (lf 3309933) (lf 8781713137456840015942) (lf 221195)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 108863664291910) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 107762474844186) (lf 1728691) (lf 1728691))) (node (node (lf 87971199107208) (lf 1144021518340046878) (lf 87971199107208) (lf 87971199107208)) (node (lf 3825639449) (lf 8412580084404233699374) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 720650712538939400) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 130856648556636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 1112492471449255948) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564941984) (lf 140746884644876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157563659344150720) (lf 882793493264105504) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 120952453726250) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 1153057305031344160) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 6936696425724523053070) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593097067773902854) (lf 3391869) (lf 8781713149551467921500) (lf 9961593097067773902854)) (node (lf 385065) (lf 8264916056523206393896) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 1112518865097424988) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 130852622024736) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043492070650799079562) (lf 1144021519011135528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 1117002671636545600) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232471708) (lf 7231970428395444469768) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2089087) (lf 7305649328194964455450) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749209) (lf 138551888470140) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 1153057303689166860) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 738667307521572876) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244301) (lf 8191345248612301635616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 891820483728162884) (lf 1543577607)) (node (lf 90068884532267570048622602) (lf 7084324429206577840156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794243) (lf 135802302988330) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983758) (lf 1152999578522697742) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9530605704) (lf 954870333587488792) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593337380) (lf 9150593959243499175976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967255) (lf 630578719991365640) (lf 8120967255) (lf 8120967255)) (node (lf 17249018101) (lf 14764703786) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478164998020038606860) (lf 1144021519279570988) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026805) (lf 9150593984532266614870) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1062924286098538504) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 990876586591518746) (lf 2105473) (lf 2105473))) (node (node (lf 106113677893785) (lf 1117015862219309152) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362575905) (lf 1153057303823384590) (lf 4362575905) (lf 4362575905)) (node (lf 15369543845) (lf 7305757406889440149516) (lf 15369543845) (lf 15369543845)) (node (lf 3293467) (lf 1062939679261016100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 8781650085962545086532) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 9150422815860589019164) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 990895284127760444) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 1062927584633421838) (lf 1007733) (lf 1007733))) (node (node (lf 10268893319) (lf 954870333855924252) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 8412580083304722071596) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 90169080578056) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 122058944790596) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282853224588) (lf 963877534721294388) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33538661785629) (lf 891811141637423112) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 8117206980551277395980) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926620958785) (lf 9445471644047699640352) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528088969251) (lf 8264852997332330070040) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620096901280) (lf 2023504) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15504023753) (lf 1152998479011381260) (lf 15504023753) (lf 15504023753)) (node (lf 3162411) (lf 9445624768634053771300) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 107757508788266) (lf 1335429)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 1112479278651703328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726115) (lf 122055320911886) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269899) (lf 3391859) (lf 1062970465587003472) (lf 1269899)) (node (lf 7449468943) (lf 8264898036627138740254) (lf 7449468943) (lf 7449468943)) (node (lf 51132995625029) (lf 999907976914124870) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 122056126218266) (lf 8121131093) (lf 8121131093))) (node (node (lf 101165808427144) (lf 878297596123529256) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639529) (lf 900822192135553076) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 8117306057544056471560) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 140752387571806) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 1026927930309902400) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 1112497969007476748) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181492323) (lf 7305604284502109274124) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8781532972581023940640) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 140746078945322) (lf 4630585349)) (node (lf 31338833158153) (lf 6346391615862070296604) (lf 31338833158153) (lf 31338833158153)) (node (lf 647235) (lf 882803944261713956) (lf 647235) (lf 647235)) (node (lf 138554371817644) (lf 8707583856803861233678) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10671480967) (lf 3359103) (lf 9445804944504986124382) (lf 10671480967)) (node (lf 532521) (lf 7084387486198430908456) (lf 532521) (lf 532521)) (node (lf 122609976631495) (lf 1112518865231642718) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 107763145932836) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 837764098019508268) (lf 1286173) (lf 1286173)) (node (lf 67624059232299) (lf 9298167925027583557696) (lf 67624059232299) (lf 67624059232299)) (node (lf 69825498701855) (lf 882780299124572168) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985967) (lf 84667764391962) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53328528777241) (lf 1026937276360065108) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 806232303759261710) (lf 8523341855) (lf 8523341855)) (node (lf 13134568224772871192612) (lf 8117306059743079727116) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162383) (lf 8707863089876363362336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 3020251173) (lf 9150359765465805717532) (lf 3020251173) (lf 3020251173)) (node (lf 1053962173398139018) (lf 12013142058) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1144045712428351662) (lf 8117450176030667472910) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812127763) (lf 1035935126880305176) (lf 1812127763) (lf 1812127763)) (node (lf 134702859493557) (lf 7822203208151649861676) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510256153) (lf 8781280757807751200776) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 17180917802) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 109962840858670) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 806221308240166920) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 8707854069482969071624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658083961) (lf 1153006175592775706) (lf 8658083961) (lf 8658083961))) (node (node (lf 15100813465) (lf 1117018065000661092) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268288241696) (lf 12013830180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074083391570215076) (lf 8117450174931155845132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440927) (lf 8117414159328276348964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 990900775847329862) (lf 1188972292462395396)) (node (lf 33538124849165) (lf 8265006121918684200988) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 891820490371940420) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 8707854072781503954958) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 1117002670294368300) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 108860778528776) (lf 14832853147) (lf 14832853147)) (node (lf 68726792364093) (lf 13288210502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52229017165851) (lf 1135014320561684532) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 1112518859460280328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510321697) (lf 84671790792716) (lf 6510321697) (lf 6510321697)) (node (lf 141304359002305) (lf 87966299275296) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528894308389) (lf 8264898033328603856920) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 16577822828) (lf 1614019) (lf 1614019)) (node (lf 15503794345) (lf 9445723834631716569100) (lf 15503794345) (lf 15503794345)) (node (lf 3326251) (lf 1071946878650286116) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 9445723847825856102436) (lf 155653)) (node (lf 95119098552483) (lf 7822194189957278826520) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021381) (lf 17181335680) (lf 55531042021381) (lf 55531042021381)) (node (lf 136354878750920) (lf 9445795892225754628108) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 13490004101) (lf 3539301) (lf 8191345269503022563398) (lf 13490004101)) (node (lf 130303739076749) (lf 1135017067730141212) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1112511166905303108) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 8781713106670514438158) (lf 2056439) (lf 2056439))) (node (node (lf 2214797321) (lf 878300893987373086) (lf 2214797321) (lf 2214797321)) (node (lf 1368215) (lf 8265105209906579554348) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 130851011411976) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792886373586534460) (lf 140750776959046) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798358) (lf 954870335869190202) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399665325) (lf 16577036300) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010214945) (lf 107761535320076) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751809) (lf 1153009474127347744) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1153029265336860714) (lf 1597575)) (node (lf 11342766243) (lf 963880281621315608) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 1112496870838009888) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 1153043558988234832) (lf 9887652997285959254020)) (node (lf 130854635823270) (lf 8265006123018195828766) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206597) (lf 1153057307581481030) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 10737762336) (lf 7852564565) (lf 7852564565))) (node (node (lf 85231410240267290920763402) (lf 954870334661230632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 1135017069340753972) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 882780298319052808) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 7231844337501482516506) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7010483411371519295630) (lf 1144021520621748288) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 6051252709085342334988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211529) (lf 8781541979780278698016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 1153051255569743914) (lf 11074084997)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 101716168319113) (lf 101716168319113)) (node (lf 876611) (lf 135800692539428) (lf 876611) (lf 876611)) (node (lf 7449927727) (lf 8191093037137563779086) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574514024582) (lf 878287699444989976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 7896161319033439420456) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 1153052358504087662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974935) (lf 129753378816036) (lf 974935) (lf 974935))) (node (node (lf 51129237069837) (lf 109964250415148) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 1008922878186094676) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 891787498379329544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 7305793443383040573466) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10805829789) (lf 1026938375871692886) (lf 10805829789) (lf 10805829789)) (node (lf 12819325103) (lf 98415820800014) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 891789696731267084) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326223) (lf 9445804910420125663264) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 1071964470836330564) (lf 11208302727)) (node (lf 24741897609229) (lf 6862999529118679597084) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465167) (lf 135805524607018) (lf 5436465167) (lf 5436465167)) (node (lf 1056879) (lf 891790796914212878) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 9297969755648862617644) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248956272664) (lf 639585919246123016) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599019) (lf 122058407919676) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 1116999921649516590) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 806232303356608520) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 9445795890026731372552) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590881) (lf 7231862355198526914592) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2886000675) (lf 1144040762276560998) (lf 2886000675) (lf 2886000675)) (node (lf 141300197728417) (lf 12617932860) (lf 141300197728417) (lf 141300197728417)) (node (lf 15504007367) (lf 891789697402585100) (lf 15504007367) (lf 15504007367)) (node (lf 3277089) (lf 8707745998485074772004) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 9445795905419894161444) (lf 286739)) (node (lf 125905692598437) (lf 9297933715856727310360) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 846775146571595802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136354744303784) (lf 90169483231246) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 7379454317793297612932) (lf 3506535) (lf 8707863110767084290118) (lf 7379454317793297612932)) (node (lf 129753983254668) (lf 9150593952646429409308) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 1112519962998456388) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929289) (lf 1008913529518686238) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 693629114774667272) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 15972810832) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357615247) (lf 1135014320964337722) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 98415686270988) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 122055186694156) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564759124410560) (lf 8191201133424225517600) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1062958370958917674) (lf 1335443)) (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1062947929088426016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 8781343811501069385742) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907278172292) (lf 3539321) (lf 8707863122861712195676) (lf 774704907278172292)) (node (lf 3154485289) (lf 7084324435803647606824) (lf 3154485289) (lf 3154485289)) (node (lf 134154714497220) (lf 140754065293392) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712114405) (lf 10738073632) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897410068490) (lf 1035935127954047016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1135017069743407162) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 1062924286098227208) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513899808129212) (lf 9445453626350655242266) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843072142) (lf 125357748936804) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 1112518859728715788) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 8117288045344570212364) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326217) (lf 1062937480238071840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 8781532987974186729532) (lf 13221798021)) (node (lf 828755251310133384) (lf 6420241642551826022428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 1153019921904435236) (lf 1794255) (lf 1794255)) (node (lf 140203773485231) (lf 882783596853936142) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805682313) (lf 864774695634010123) (lf 10805682313) (lf 10805682313)) (node (lf 1466515) (lf 9150548923247225389096) (lf 1466515) (lf 1466515)) (node (lf 6510272597) (lf 630578717441228808) (lf 6510272597) (lf 6510272597)) (node (lf 2023639) (lf 13153894442) (lf 2023639) (lf 2023639))) (node (node (lf 51131384602653) (lf 1026927928967725100) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450842) (lf 8265105231896812109908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 9445624753240890982408) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099733975230) (lf 8117459189826991996954) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12953329823) (lf 1144031966183538774) (lf 12953329823) (lf 12953329823)) (node (lf 17114325167) (lf 1112518859862933518) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1062926485121482764) (lf 15906676901) (lf 15906676901)) (node (lf 3162395) (lf 90165322530852) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 8781641078763290329156) (lf 13355835527)) (node (lf 59926403964941) (lf 7084387479601361141788) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 882808893070671932) (lf 7449862223) (lf 7449862223)) (node (lf 893009) (lf 9445624756539425865742) (lf 893009) (lf 893009))) (node (node (lf 84023517438318590189256710) (lf 878307490923020316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123072213014) (lf 9297996777246626889772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 9445372551661757775880) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 108864805060676) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282853224602) (lf 878307492533633076) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221912093) (lf 846775145363636232) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838175) (lf 7231763265011608305676) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 8191093047033168429088) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15235080355) (lf 6198808653873847435288) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 655411) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 9445624755439914237964) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227941) (lf 8117459195324550135844) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 990895278289027114) (lf 1106053)) (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 1071955127940530202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 108861181181966) (lf 7449960491) (lf 7449960491))) (node (node (lf 352267) (lf 3285391) (lf 9445795924111591833670) (lf 352267)) (node (lf 3154468903) (lf 6346436652957855711262) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 135802974240838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 108861986488346) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165808427158) (lf 774711497837576203) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639541) (lf 963880283097710638) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 7231862342004387381256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 140752253354076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326807) (lf 963877535526600768) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557073053) (lf 882803942651101196) (lf 106115557073053) (lf 106115557073053)) (node (lf 140752589668512) (lf 5903651734897633214476) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162371) (lf 8117450185926272122912) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3260741) (lf 122052099571754) (lf 1089541)) (node (lf 1384489) (lf 8412724187497681911832) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 98417296883748) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 7231844330904412749838) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9445795936206219739228) (lf 9961593105863866925062)) (node (lf 532527) (lf 900815594260381736) (lf 532527) (lf 532527)) (node (lf 6376054855) (lf 1071977669606621276) (lf 6376054855) (lf 6376054855)) (node (lf 16980549845) (lf 140748226822176) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539944263818) (lf 783720902490964012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9150449853405299277976) (lf 8265096213702441074752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 738675006653104154) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53328528793625) (lf 139651400097918) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 12013649934) (lf 8523341883) (lf 8523341883)) (node (lf 64328208785445) (lf 7231862344203410636812) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260685) (lf 8707854082677108604960) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3260753) (lf 8117459212916736180292) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 900814493943431196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925315) (lf 107764152565802) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983726) (lf 7231970431693979353102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10738581644) (lf 963877532842246168) (lf 10738581644) (lf 10738581644)) (node (lf 11363716799950966136882) (lf 6862972516317008347180) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510272537) (lf 8117197971152999383048) (lf 6510272537) (lf 6510272537)) (node (lf 16712114361) (lf 14898937898) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223397517) (lf 878300895061114926) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026797) (lf 9298276029010826690656) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 1071931485487497224) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 999883785980477466) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12953329821) (lf 1117015865977405536) (lf 12953329821) (lf 12953329821)) (node (lf 8657575997) (lf 12013748250) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 8117414146134136815628) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 1071946878649974820) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3244383) (lf 8781713136357328388164) (lf 1122313)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 1112510066856788028) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 1071934784022380558) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 9298023798844391161900) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 9127149576) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 129755526299716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1112497968739041288) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329633) (lf 8190993956846249820172) (lf 70925010329633) (lf 70925010329633)) (node (lf 8657838145) (lf 846764694902751264) (lf 8657838145) (lf 8657838145))) (node (node (lf 55528894275619) (lf 6346436649659320827928) (lf 55528894275619) (lf 55528894275619)) (node (lf 565315) (lf 14765416540) (lf 565315) (lf 565315)) (node (lf 15504023721) (lf 8191345237617185357836) (lf 15504023721) (lf 15504023721)) (node (lf 3195179) (lf 990882084149657636) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 990899676335603754) (lf 1597573)) (node (lf 8412526040113757855876) (lf 8265006119719660945432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 98417028448288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3424627) (lf 1071977664975962192) (lf 1155085)) (node (lf 61026049810447) (lf 6420241643651337650206) (lf 61026049810447) (lf 61026049810447)) (node (lf 6241820741) (lf 1062958375723958342) (lf 6241820741) (lf 6241820741)) (node (lf 8121131061) (lf 129752707727386) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 878300894658461736) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9297996781644673400884) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 8191093033839028895752) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224522429) (lf 130857722298476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014032031887) (lf 1035935129564659776) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 76971183071244) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 693631313797922828) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 9445615759235775758368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 999920069864292394) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 6420178592157042720796) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 745551) (lf 1112496871106445348) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 8781370833098833657870) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 3383707) (lf 9445804952201567518828) (lf 11745222791)) (node (lf 1369129474180087848) (lf 7896071247040891846696) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 122609976631447) (lf 1071978769118249054) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443416757) (lf 108862657576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 878304193461829676) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 9371954901322555981888) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 8117450172732132589576) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985951) (lf 1071941381091835930) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625612834976808796184) (lf 1035944475614822484) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 98415820488718) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382180388) (lf 8191093036038052151308) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211535) (lf 8781650066171335786528) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 9445624786226239815748) (lf 4764917767)) (node (lf 4094009387) (lf 9297933718055750565916) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 16576544810) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 8191237152325639897102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025317) (lf 6862999537914772619308) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120868889) (lf 9445363544462503018504) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 107764756545596) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230797) (lf 109964250431534) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 12013600776) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 8781641045777941495816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 9445723842328297963546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15101075617) (lf 1135032463510175844) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421857) (lf 16577232932) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8191237151226128269324) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8707709969688055742500) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188972293469052934) (lf 3375461) (lf 999907975236288582) (lf 1188972293469052934)) (node (lf 59927477723149) (lf 8412580074508629049372) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 1112497972765573188) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 8781641049076476379150) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 1135014318951071772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 1135017068803883052) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 9127460872) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419804) (lf 120959567364166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 1071955126732570632) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 87970325725196) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969569) (lf 990879885126090784) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894341157) (lf 6641602569237720039448) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 15972810803) (lf 1630403) (lf 1630403)) (node (lf 16711983305) (lf 8707863078881247084556) (lf 16711983305) (lf 16711983305)) (node (lf 3522861) (lf 1153011673150914596) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 8707863092075386617892) (lf 286725)) (node (lf 99517413499043) (lf 7895981166252251250712) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459221260487139394) (lf 806232304564568090) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136354878750888) (lf 9445804899425009385484) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 11342651529) (lf 3359079) (lf 8707854103567829532742) (lf 11342651529)) (node (lf 130304812884109) (lf 8265096193911231774748) (lf 130304812884109) (lf 130304812884109)) (node (lf 102157552558725185994768402) (lf 1062957276212330564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 9445795893325266255886) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 878307491057238046) (lf 3825475609) (lf 3825475609)) (node (lf 2023591) (lf 9150548925446248644652) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 140746616209416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768237) (lf 14764703824) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550798350) (lf 1008913531397734458) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 1112473779751305228) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490653) (lf 108861046964236) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224555201) (lf 7231970441589584003104) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1204363) (lf 3375425) (lf 108857020432426) (lf 1204363)) (node (lf 11745435815) (lf 1008916277895102488) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 891811143248035872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742821) (lf 693632413309550606) (lf 7315742821) (lf 7315742821))) (node (node (lf 10537246853) (lf 3375481) (lf 1071986461069115472) (lf 10537246853)) (node (lf 130853629116558) (lf 6420241649148895789096) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653364932) (lf 130853897093200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 103364830920736) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 8265006138411358617658) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 891787497708011528) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 720660608143589402) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191075032088930599054) (lf 116561655914580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401632412) (lf 1112510063635562508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 6936696424625011425292) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 9445624766435030515744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 1153052355081388074) (lf 13221568645)) (node (lf 12416524453) (lf 6862945485923151052828) (lf 12416524453) (lf 12416524453)) (node (lf 876635) (lf 990890335318802468) (lf 876635) (lf 876635)) (node (lf 8523735087) (lf 8707601871202370748430) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722761) (lf 878294296514854936) (lf 9597722761) (lf 9597722761)) (node (lf 1482931) (lf 8265096200508301541416) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 1153057310265835630) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040055) (lf 130852890460196) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 954870334929666092) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844221082) (lf 1008923977697722454) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862875) (lf 8117459179931387346952) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 882790194729222170) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910173) (lf 1035945575126450262) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 135799216144398) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 76971182997516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391763) (lf 846766893926006820) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355786375) (lf 3195229) (lf 1153029265336959044) (lf 13355786375)) (node (lf 59926403964965) (lf 7084360458003596869660) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 130853897093162) (lf 6375989319) (lf 6375989319)) (node (lf 909393) (lf 8117459183229922230286) (lf 909393) (lf 909393))) (node (node (lf 945853788618670227) (lf 878297595318222876) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 7084387488397454164012) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956256280) (lf 8117206978352254140424) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599003) (lf 129754989428796) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 806234502379896840) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 9445804897225986129928) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 7305649331493499338784) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6644129827) (lf 1135043458626453624) (lf 6644129827) (lf 6644129827)) (node (lf 141300197695649) (lf 13154803780) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911047) (lf 8117459182130410602508) (lf 16040911047) (lf 16040911047)) (node (lf 3293473) (lf 8781532974780047196196) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 9445804912619148918820) (lf 548883)) (node (lf 99517413499013) (lf 900815593186639896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404162) (lf 882803943590625306) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 9529802766) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 3539303) (lf 8781650087062056714310) (lf 106507)) (node (lf 129754989961356) (lf 9298167905236374257692) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698602707) (lf 1153029268759904324) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 10335109146) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 1116999920575774750) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8707556831907562078216) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 17180917840) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 135799081615372) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589668572) (lf 129751768203276) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157564759124213952) (lf 8781496943784004911136) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1071965570347876394) (lf 1597587)) (node (lf 11745419399) (lf 9150539907251877609496) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 1071955128343183392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 6051252710184853962766) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3187075) (lf 8781650099156684619868) (lf 1171471)) (node (lf 385069) (lf 900814494748737576) (lf 385069) (lf 385069)) (node (lf 1098999269653364932) (lf 999920075568562268) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 120957017227296) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008792731) (lf 1116999921246863400) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 963880284305670208) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520860) (lf 1071931485487185928) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 6936714446720102334490) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 126457260564582) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1071955127001006092) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 8781370831999322030092) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178765) (lf 1071944679627030560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3178833) (lf 8117459208518689669180) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 6641602571436743295004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925327) (lf 1153057305299779620) (lf 1925327) (lf 1925327)) (node (lf 140203773452463) (lf 78070694625294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87970460827784) (lf 878307490654584856) (lf 87970460827784) (lf 87970460827784)) (node (lf 1482805) (lf 8412724196293774934056) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 7231754255613330292744) (lf 8120885333) (lf 8120885333)) (node (lf 2039929) (lf 13288128554) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 1116999921515298860) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 9150548947436481200212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 990866690986868744) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 8191246166121964421146) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15100813471) (lf 1026943873429831776) (lf 15100813471) (lf 15100813471)) (node (lf 17114325151) (lf 1071955127135223822) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1152998479011069964) (lf 16443547845) (lf 16443547845)) (node (lf 3195163) (lf 990882084149346340) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 9445723865418042146884) (lf 13355901063)) (node (lf 4094009381) (lf 900822190524940316) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 1112496872717058108) (lf 6375989263) (lf 6375989263)) (node (lf 1056849) (lf 990869989521752078) (lf 1056849) (lf 1056849))) (node (node (lf 10268893331) (lf 109961632899100) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 900825490133614636) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 84671522357256) (lf 8255168603) (lf 8255168603)) (node (lf 17114816699) (lf 13153992772) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939724) (lf 109964250480692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 882803942382665736) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338081) (lf 7305550241306580729868) (lf 6510338081) (lf 6510338081)) (node (lf 8658034785) (lf 8707601881097975398432) (lf 8658034785) (lf 8658034785))) (node (node (lf 1017911383462019235) (lf 6346382606463792283672) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151776) (lf 1466448) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870067985174806694) (lf 990868890010124300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 8191246171619522560036) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 1071960072789655594) (lf 1138821)) (node (lf 8412490009117514285188) (lf 7084387477402337886232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 1112519960179884058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266859) (lf 9530114062) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155211) (lf 3457393) (lf 9445804931310846591046) (lf 1155211)) (node (lf 3154468879) (lf 6420223629252828135454) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 990900781685899334) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 10335420442) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640520) (lf 774711499381112872) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543129) (lf 1117002670428586030) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 7305649318299359805448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 129757271130206) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282383) (lf 1008911878976176192) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 1112496869495832588) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589652128) (lf 6936669403027247153164) (lf 140752589652128) (lf 140752589652128)) (node (lf 3195139) (lf 8191237162221244547104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3293509) (lf 129749620490282) (lf 872488965)) (node (lf 2751782921) (lf 9150593950447406153752) (lf 2751782921) (lf 2751782921)) (node (lf 13490495625) (lf 846775147242684452) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817700) (lf 7305631307199385174030) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9961593105864873598986) (lf 3441021) (lf 9445804943405474496604) (lf 9961593105864873598986)) (node (lf 368681) (lf 6862999535715749363752) (lf 368681) (lf 368681)) (node (lf 5839052823) (lf 1112519964609069148) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 11006197796) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618171440365453450) (lf 878297596391964716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 8265105220901695832128) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8117414143935113560072) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 8117306067439661121562) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293663) (lf 963886881576763476) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 16577052686) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426180) (lf 7305649320498383061004) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293453) (lf 8781641058972081029152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 8191246189211708604484) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925339) (lf 135802839924778) (lf 1925339) (lf 1925339)) (node (lf 1076488969238724782) (lf 7305793436785970806798) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10738581640) (lf 1008913529116033048) (lf 10738581640) (lf 10738581640)) (node (lf 11363716797751741530148) (lf 7084333445201925619756) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885273) (lf 8190984947447971807240) (lf 8120885273) (lf 8120885273)) (node (lf 17249018041) (lf 15838576682) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914654638235) (lf 878304193596047406) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026781) (lf 9372063005305799114848) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 1152996279988125704) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083965) (lf 1062934181703188506) (lf 8658083965) (lf 8658083965))) (node (node (lf 15100813469) (lf 1135030264486920288) (lf 15100813469) (lf 15100813469)) (node (lf 4362543137) (lf 12013797408) (lf 4362543137) (lf 4362543137)) (node (lf 130307497435301) (lf 7305793435686459179020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391773) (lf 7231970443788607258660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061028098481635332) (lf 3277151) (lf 9445795923012080205892) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 900825489059872796) (lf 7315365933) (lf 7315365933)) (node (lf 13893165199) (lf 1071960077420576828) (lf 13893165199) (lf 13893165199)) (node (lf 1007715) (lf 1152999578523009038) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 963880282963492908) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 103363220307976) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 130855037943876) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454295) (lf 1035935128759353396) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 1112510063367127048) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 8707502790911056789516) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002361) (lf 882793492458586144) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 14899634270) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 8707854071681992327180) (lf 16711999689) (lf 16711999689)) (node (lf 3260715) (lf 999889283538616356) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 999906875724562474) (lf 1138823)) (node (lf 3154452519) (lf 9298023787849274884120) (lf 3154452519) (lf 3154452519)) (node (lf 12027736546106338197510) (lf 846775146974248992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 130851414065166) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 3473779) (lf 1153042459476590672) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 8264916051025648255006) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 1112518863621029958) (lf 7852433477) (lf 7852433477)) (node (lf 8389566565) (lf 130852219371546) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 878304193193394216) (lf 32437673631771) (lf 32437673631771)) (node (lf 94300641436780481642561560) (lf 8265006135112823734324) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053766869) (lf 8707601867903835865096) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 140753327095916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218076303) (lf 1116998270033264704) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 98415686582284) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8117261023746805940236) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 891800692518862880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 1071977664975962154) (lf 4630618117)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 891811143516471332) (lf 876623) (lf 876623)) (node (lf 138554371768492) (lf 9445453619753585475598) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 434227) (lf 8265006128515753967656) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 1112519965682810988) (lf 118211661586583) (lf 118211661586583)) (node (lf 991351) (lf 11006509092) (lf 991351) (lf 991351))) (node (node (lf 33537319477275) (lf 864785695783780396) (lf 33537319477275) (lf 33537319477275)) (node (lf 67623924883483) (lf 9298276011418640646208) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825364418591) (lf 8191237149027105013768) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 7231970438291049119770) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 1117009268907638868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 846775145766289422) (lf 12953575599) (lf 12953575599)) (node (lf 15906676963) (lf 8707601870102859120652) (lf 15906676963) (lf 15906676963)) (node (lf 3244303) (lf 9445732852826087604256) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 990899676335702084) (lf 4765048839)) (node (lf 3020251149) (lf 9371720694350722990108) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 120958292295722) (lf 5436465223) (lf 5436465223)) (node (lf 7449976913) (lf 8707745986390446866446) (lf 7449976913) (lf 7449976913))) (node (node (lf 10109185075051814371347) (lf 1135014318682636312) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 134702859460773) (lf 7084360466799689891884) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967193) (lf 78074452492296) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 954870335063883822) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 16577003528) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 9445723832432693313544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658083937) (lf 8781713113267584204826) (lf 8658083937) (lf 8658083937))) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 417834) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219142) (lf 8707745985290935238668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188972293469052932) (lf 3391845) (lf 1062958370958999622) (lf 1188972293469052932)) (node (lf 90673421238057828838834188) (lf 9150449837458353291292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978770998018190) (lf 107764152664132) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007267) (lf 9445723835731228196878) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 7896161321232462676012) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 120955406614536) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419772) (lf 122059079008326) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636831121423) (lf 864793392365174842) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 1153019920025387016) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555735073) (lf 90169349013516) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358969537) (lf 999887084515049504) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88253503491431971867082756) (lf 6862963498122637312024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 15973376110) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 8781650055176219508748) (lf 16711983273) (lf 16711983273)) (node (lf 3178801) (lf 8191345250811324891172) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 8781650068370359042084) (lf 155655)) (node (lf 99517413531813) (lf 8264916047727113371672) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 806234503587856410) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 126459139653800) (lf 84671925010446) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 13490135177) (lf 3408231) (lf 8781641079862801956934) (lf 13490135177)) (node (lf 103365704188044) (lf 8265105201110486532124) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 1112518863486812228) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 9445804900524521013262) (lf 2023635) (lf 2023635))) (node (node (lf 3825410057) (lf 109964250300446) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 8412724198492798189612) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 6051225685288554807304) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 14898937936) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550765582) (lf 1035935129162006586) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 806234502648332300) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025212065) (lf 9395896332) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303956119745) (lf 7305757417884556427296) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3506497) (lf 990900775847247914) (lf 1335435)) (node (lf 11342766215) (lf 1117002668952191000) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 98417028759584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 8191048001141289992206) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988677) (lf 3408249) (lf 1153051255569743952) (lf 11610988677)) (node (lf 130854635823246) (lf 6641602578033813061672) (lf 130854635823246) (lf 130854635823246)) (node (lf 120960574963908) (lf 135805658841168) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852433461) (lf 107762877497376) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897477251082) (lf 1008913530189774888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 8412580091001303466042) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 74772159741960) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 8117288053041151606810) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104918) (lf 117661167542358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 999897532962947084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 7231844329804901122060) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260681) (lf 990879885126402080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 7305793462074738245692) (lf 11074117765)) (node (lf 11342749833) (lf 7084306414808068325404) (lf 11342749833) (lf 11342749833)) (node (lf 12175328519692063621130) (lf 1071955128611618852) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291503) (lf 8781388847497343172622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805698701) (lf 878296495538143256) (lf 10805698701) (lf 10805698701)) (node (lf 1532083) (lf 9150539916047970631720) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 5239505895649074839560) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089207) (lf 140748495257636) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477261) (lf 963877534184423468) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261234) (lf 1117010368754810966) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 8191246156226359771144) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 8191237158922709663770) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805829785) (lf 1117010368419266646) (lf 10805829785) (lf 10805829785)) (node (lf 17114325179) (lf 990890333842407438) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 990868890009813004) (lf 16443613413) (lf 16443613413)) (node (lf 3227927) (lf 882795691481841700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10134610055) (lf 3244381) (lf 8191345268403510935620) (lf 10134610055)) (node (lf 33538124898317) (lf 900818891990007836) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 140749501890602) (lf 7449731143) (lf 7449731143)) (node (lf 8657936465) (lf 8191246159524894654478) (lf 8657936465) (lf 8657936465))) (node (node (lf 2080579607) (lf 878300893853155356) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574692) (lf 900822191598682156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 8707502788712033533960) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 130854501072956) (lf 16980598971) (lf 16980598971))) (node (node (lf 846764701413228684) (lf 1144021519413788718) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977629) (lf 1112479277041090568) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 78074720927756) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067553) (lf 738678305187987488) (lf 8658067553) (lf 8658067553))) (node (node (lf 11208532131) (lf 1144050657881211000) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118368) (lf 16577495108) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 8191246158425383026700) (lf 16040911015) (lf 16040911015)) (node (lf 3326241) (lf 9445615761434799013924) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 882808885621522474) (lf 548899)) (node (lf 125906229502117) (lf 7822203197156533583896) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 98416626106394) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449976939) (lf 103363622961166) (lf 7449976939) (lf 7449976939))) (node (node (lf 122891) (lf 3195245) (lf 9445732873716808532038) (lf 122891)) (node (lf 1062952877763625100) (lf 9371954881531346681884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1153057307447263300) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 103364428267546) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 1135014319085289502) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 7084387489496965791790) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9445426594857286320136) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 129757136912476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606352326811) (lf 109964250579008) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138589) (lf 846775145632071692) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709958095008) (lf 130851279847436) (lf 123709958095008) (lf 123709958095008)) (node (lf 1157564758855778496) (lf 7305793446681575456800) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597603) (lf 3195205) (lf 1153030364848504874) (lf 1597603)) (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 1112519960582537248) (lf 13490512069) (lf 13490512069)) (node (lf 130307900350637) (lf 720654008523685902) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9445732885811436437596) (lf 9961448981879698046982)) (node (lf 4362461225) (lf 7895981175048344272936) (lf 4362461225) (lf 4362461225)) (node (lf 134155184283844) (lf 1062970470351863900) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114357) (lf 129753110380576) (lf 16712114357) (lf 16712114357))) (node (node (lf 6862900449933387776138) (lf 1135014319756378152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 1008916280579457088) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 1152996279987814408) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 7231862351899992031258) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342749213) (lf 136352865214584) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 1153019920293822476) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918501) (lf 9445453618654073847820) (lf 64328745918501) (lf 64328745918501)) (node (lf 3195149) (lf 1153009474127659040) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 8707755018878469062716) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 6862963500321660567580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695883) (lf 103366105989162) (lf 1695883) (lf 1695883)) (node (lf 140203773255855) (lf 1071934784022069262) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87970460827784) (lf 109964250251288) (lf 87970460827784) (lf 87970460827784)) (node (lf 33538930286629) (lf 8486511172588747358248) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167513) (lf 7305541231908302716936) (lf 5839167513) (lf 5839167513)) (node (lf 13872528070710259515448) (lf 655402) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164998020239958042) (lf 1135014320024813612) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548349) (lf 9150593983432754987092) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 999873890375827464) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 8707755000186771390490) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805813401) (lf 1035951072684589152) (lf 10805813401) (lf 10805813401)) (node (lf 1581121) (lf 1153019920428040206) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 7231970430594467725324) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 999889283538305060) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13356032135) (lf 3162463) (lf 8707863109667572662340) (lf 13356032135)) (node (lf 3020201997) (lf 8264979100320919928860) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 891816092325429308) (lf 7449731087) (lf 7449731087)) (node (lf 1657395038999380048) (lf 999877188910710798) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 10671562903) (lf 109964250284060) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 8265006130714777223212) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 87970057289736) (lf 6376087579) (lf 6376087579)) (node (lf 16846250171) (lf 120959433146436) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873420) (lf 954870335466537012) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311901) (lf 1112496869227397128) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 639588118269378572) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658034753) (lf 8781388857392947822624) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119008) (lf 974928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16711999717) (lf 1071933684510752780) (lf 16711999717) (lf 16711999717)) (node (lf 3457321) (lf 8707755005684329529380) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 891820483057057834) (lf 1204357)) (node (lf 8412526037914533249156) (lf 8264979098121896673304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 806234503990509600) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 120955809267726) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 3482023) (lf 999920069864292432) (lf 1171595)) (node (lf 7449468971) (lf 7084306415907579953182) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 999907980940656710) (lf 5704933445) (lf 5704933445)) (node (lf 8389599349) (lf 120956614574106) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 878296496611885096) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 7084387492795500675124) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 738665111048454152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 130856782774366) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326799) (lf 1008913531800387648) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 891811141905858572) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 7231817308207136849932) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 8707745996286051516448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 130849266335786) (lf 2483101701)) (node (lf 2751766537) (lf 9371954879332323426328) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 1112492473059868708) (lf 110514207752328) (lf 110514207752328)) (node (lf 130307833233580) (lf 8117288046444081840142) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 8781713150650979549278) (lf 81605370723245044522893318)) (node (lf 532525) (lf 7084360464600666636328) (lf 532525) (lf 532525)) (node (lf 103367511432038389123694614) (lf 1153042462899437660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547861) (lf 103365099356196) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539877081226) (lf 878300894926897196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 9150593972437638709312) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690001951) (lf 7305793433487435923464) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711701987074490430) (lf 891797393312661530) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 35736342732825) (lf 1008922877850550356) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 806229005224329230) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426148) (lf 738667310071709708) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326221) (lf 9445723845626832846880) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3342673) (lf 8707755023276515573828) (lf 1543626759)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 108863664209962) (lf 1794187) (lf 1794187)) (node (lf 1144045712696787118) (lf 882783597659455502) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10738565256) (lf 1026927927625547800) (lf 10738565256) (lf 10738565256)) (node (lf 103916265447589) (lf 900815594528817196) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 8707493781512778776584) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 15972810794) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682651) (lf 878307492130979886) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311931) (lf 9372081032898448162936) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 8191345235418162102280) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 1071941381092147226) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12953329817) (lf 1144037463741677664) (lf 12953329817) (lf 12953329817)) (node (lf 8657575969) (lf 16577200160) (lf 8657575969) (lf 8657575969)) (node (lf 134705543946405) (lf 882782498147827724) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490077) (lf 7305757420083579682852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3318163) (lf 9445804930211334963268) (lf 1188963496369373188)) (node (lf 7315234829) (lf 7822284264148849655836) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 1112519962461585468) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 8191345238716696985614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 1026927927893983260) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1008916279237279788) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 107761266884616) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 140750642741316) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18144022454287) (lf 1116999922052169780) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 999897532694511624) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838173) (lf 9445372553860781031436) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002337) (lf 891800691847544864) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528357437477) (lf 7822176175558769311768) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 15839158380) (lf 680003) (lf 680003)) (node (lf 16711999657) (lf 8781641047976964751372) (lf 16711999657) (lf 16711999657)) (node (lf 3309867) (lf 1062939679261327396) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1062957271447273514) (lf 1204359)) (node (lf 6912548903) (lf 9371810764144247308312) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504384708614) (lf 1112492472791433248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846282987) (lf 140747018862606) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 3506547) (lf 1062971565098647632) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 6862972508620426952734) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 1071965574978715718) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 140747824168986) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437539397651) (lf 878307491728326696) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526453) (lf 8412580087702768582708) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 9445471630853560107016) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 140753461313646) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218043535) (lf 1116999922857476160) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 76973800554508) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8707556834106585333772) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 8117459193125526880288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1153042459476590634) (lf 4630814725)) (node (lf 11342766245) (lf 8264852999531353325596) (lf 11342766245) (lf 11342766245)) (node (lf 647179) (lf 1112497970618089508) (lf 647179) (lf 647179)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 483379) (lf 963880282695057448) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 1153051258992459884) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040503) (lf 120957285662756) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521691) (lf 878307491996762156) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9372062987713613070400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364353055) (lf 8707745983091911983112) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358887615) (lf 8117414153830718210074) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225560) (lf 1135023667417153620) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 882803942785318926) (lf 12953575583) (lf 12953575583)) (node (lf 15369789637) (lf 9445471633052583362572) (lf 15369789637) (lf 15369789637)) (node (lf 3260687) (lf 8781713116566119088160) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3227993) (lf 999906875724660804) (lf 9597689991)) (node (lf 7315234859) (lf 7084333436405832597532) (lf 7315234859) (lf 7315234859)) (node (lf 6376005711) (lf 122057803939882) (lf 6376005711) (lf 6376005711)) (node (lf 909421) (lf 8781532962685419290638) (lf 909421) (lf 909421))) (node (node (lf 10403111059) (lf 1144021517937393688) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 900818893063749676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549304248956272724) (lf 6051171642093026263048) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523833403) (lf 12617121852) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638221) (lf 1026927929101942830) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 806229004821676040) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 8707863076682223829000) (lf 1843297) (lf 1843297)) (node (lf 8658083905) (lf 9445804907121590779930) (lf 8658083905) (lf 8658083905))) (node (node (lf 1335331) (lf 1117019164512288870) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 1466410) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012121219110) (lf 8781532961585907662860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211553) (lf 8117450188125295378468) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11342520455) (lf 3424613) (lf 1071965570347958342) (lf 11342520455)) (node (lf 103915460010125) (lf 9298023790048298139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 990899682174271556) (lf 6510223439) (lf 6510223439)) (node (lf 2007251) (lf 8707863079980758712334) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 878296495940796446) (lf 2214797335) (lf 2214797335)) (node (lf 1564823) (lf 8265096202707324796972) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 122054918258696) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 129755660517446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52229017165839) (lf 878307492936286266) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 1153057303420731400) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 9395585036) (lf 8657838161) (lf 8657838161)) (node (lf 141304358772929) (lf 1062937480237760544) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274378863047984037892) (lf 7084324427007554584600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 15972884590) (lf 1859779) (lf 1859779)) (node (lf 15369576617) (lf 9445732841830971326476) (lf 15369576617) (lf 15369576617)) (node (lf 3309873) (lf 8707854084876131860516) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p32075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc415148899152222290dd1a7206d48666c3814d1e09482e13a920aa42f121c3495215849e001403b4899913219da40dc43f0876206a909c14b1e0948467ac83372071483e0108214918323043edc8790fb5483607180df0989482e12d903490370ddc09390d11035482619b9034a40f119c22e8f0aa40b10fc0505203827a3a52900c3371d9d4656233845d1f5a46546f751ff88ca117478347a58e7a1e928fec8930f4d47ee2bc8512a3f3040c03d51f78a2647d68d6884e8f4b1e343c4832b07ce068414f855908aa195a03ec8a30f4a01ee03e800100f547ce24d9142a18b431419491f185fe0f9a8f7c4a3094247828a0c6cb228147b6509835d142947ae456882ca3d3089415151e7905e1f7a8f2c2c7068d1f2e3e588ad0fb9459e2799166a3c7208c3f3513f8d9644fa8f0c61f0c3a1a4a8efc197230d477683e86f920f1468e04b91a2a3b70f440de51d9a11a41fc235907aa11b118422f908ca3af09d483e51d5805a11628c3c589230d474e3a28558a3a31cf432b51cf8d521cb28e6c6b30d25472e3738346a3930ffc34951c78af214528e2c33706ed2076457881ca3870ca41f351c1866e469c8dfc3770fe222b440d51bd864e0fa28d3c43f087a469a8ddc13d1d5146e67ce813d1e9146de0628d42a36b36140a38ea8903f224c40f51b384ea09cc6f451b190461eda8cac43f232946be44987e2a35b22bc43251ab89f646a636584c4a34f0cdc12851a589e615628d1c0c32343017c06b519d89e61cf48ce519f89e646762c28558a337466c827825f2021466e13a825b205546663598726a32f0fe402485d1082146560a380a0a32700d487651918d961b1c2ae518f8d961b1c2a946d38da61a4a8c6c03500f11f3e44987cea3170cdc7ba51898aea16047c951878e7a15628c2c04501151c5638487150d25460e28b85a5092a104a1eec3dd07ca0c228c0c2cb059200c28bfc5750b023ec28bec5e5085e10a2851c57f20d91ffe43b87fea12f065c2aa45778aee425c2b48575215d425e2bb909d0ac2428a2bbc56b0afe15dc84b517b804a005c0554195832206541845179843e08228bbc8771121156e19681168aaf156c2258556a2eb113422a8554a2e703d426151138d8e0f1c889474b8d8e1d2a8b8c3890dce1c9a8b7c6db0d7e1d543228732a2db0b1419182e2868b0b1c1a2516b83c21faa8b4c0770f731ee445687a0a2cf161c2965165809e43b43d788af0f4601da425c84b088d458e1f9803d0902101c8b0c82f109d457e01e915da1da12048adc7b71046215a1a2c3c506891b5e36286d6a2b3228c3d2488f915e223a871c6c521c50cfe15f811d067d455e15f833ea2ab0bcc17781a2904b20948a9c8bb1171454604b80d2a29f13bc0c08124a29b0bfc1f7514b83a60fb28a4d13921d9451e3dd882f915e20ba8a2c6ad1571450e1f9913b807a44ec04e514181ee44fe24384c4a27b0fcc876913b880e44e63db8823106d44de41e88a30f7944d643788ad109920164548804902f22ec40b4e9182863a42899cea71b0604ec74851318b7a1a4a897c1a905a544b62f08692a257089415051298d161ca24cec3cb0ca926564ce876f0eda2652405c3c107d11e7e3cf880a85a70af416951278d8e1b843a3512582f2381a1c8c2c507220c7c35a82e2a247060474447ef912e1fba890c2c70dda0d3288fc11d1d2d0b9e16282e6a23b0b1418f82e28353200c45341a5834a0bfc0d4511b915e1f7a747ce8f02863b8288cc6b50e51445e35a86e10e5120a63cf8828a22b0f041f748039166200a889c6ed0e95221645d8884912b225c44a511182923a224e8c6b905c926764ce877313a11f260a1813b1d591e763ce87c8a21f0b1c36386ed0d250b8616282e085cb0b141724ad182c61c9a153c6e10e910a9615282fd054d08c650484d71405079e0f382309573121c2554ab789f204c2397c18d031204d416383470d060c2216fc2c505bd1cae397867b0e55291e5238ab706b62ae2565c2c70dce0d2a564c6cb01e6121c2614ac7858e0d1251ac6b30e590fc633d868b0951046624d8e1682230464179811087db0fc417783ec9063228c4184a3185fa0fa242ec82f115e2172257c049082110a61fd8428894f129c33f84ae945b443c5168a31099628d2561cac315962b442658ac695872b0c56484cd15892b0e26884d71585443e5148a2f099a28aa514c4d109ae28a2886c093049d442e45687f08f371e6c4204797a1da1ec43cb8831081144260508515220f1ecc882c89310d1440e1f985b1081144061f985b1007e10223ccc7990fed43fe30b8458a1fb00fc1f98409040243ee41a87ed90ee1fb287cc4fb0d2543de30b8636a1eb22bc3f950f3853202ca878c0b3219b43343f950ef89fe11623f5c03b0fd643b6046809ea1d700fc874c23721cf015403c50e58c260a5c12750e38d521b5a059c08f0165438619483eea1bf22cc44c4839915a20e286ec7e9115e1e8a86dc7f1115a1eb286cc0590165432e1e686e12195435e04980b3087a093a86ac7ad21a722b43dc410b82160c22868c8ad0f95433e3e690cd915e1eea3f5c1ff0f62228c3f550cb8d8e15343bb874aa1930f1c3768348a18f11ec06150c58652075c08b50c38d8e1934860c22f0bd942fe2cb85b6a17b073c0b8428f81520a3a104c5970bbd080e10182090061) (ReplayFast.packedGroup 6 0x11e42798587212d1f9e03087e68fe7176c30347e780c60c223dbc47709e6161c2aa47af899e01da3d5c8230f551e9637c85148f3701548c64797820615e40e042cd80aa367203ac075059a3b7a39bc07b05720702262c2eb0cee437c40642cd88ba19ac827421b848a0c22109c2cd051a006610d8019042510fe358872c887313d4349424f807a1e5a03ac07523fe01d41278ef88693476423284672141093e22e845f0cd6422a124c2490611027e175882b102101d604f8349018e0324127872b246e117426292190e6e482c03a828d14b6074c579407588ba1cdc21f843b05720f4c6f88d55014200d402a87b70f5e208c457886d0f46145428b84d900e9093e1a480c9018e065c0d6809f0a6602b422d87510b1210e490c879b08ce093c39e91872416115427f84fd051a487c56387a503a6075c51c8a5d13da293c07383b10d7e23023d2c78d239e1e3a127c467087e10f484d90a51bde354c13a86f9014200d43da87af10ee22bc44887f710421e8c31685a521ce08cc15882b9046e0de47fc82cd087e10f481b828d049e077c109479b832e486422d843f23ae3c846f191dd0e7a461c05084ff15a61ed48128f49056621dc3fb91a688730d242c480c7032e116c22e866b08fe466c790918708aa13fc146902b243e2b1c5748f4e8693027c1a4923708ba48fc1e8920b098a1cdc0a583ed0e562bcc21c80a914fd1cde37b86f9214d131684c8669213910e61f6828d02e229421a4c09f069211748ca8c270e7a13142af834908ba482c04f843b0e6e031421c879b0f4a05cc0ce87e70fe606f443285148fcf3de49138f248f4b1e6c22e88690fcd10e639e845d241610fc21d87a508720f443f98173033a1be40de8f550fbe482409387cd915e1f32434c45d0fe6446c67d47f388ba353445c81030562070403d87e3a3fa1f8a3f3c09708b610ec6148fa70a2a21ac43b882106ee0cd47bc83371e4a13fc09b920d0ab91e6e22e843f087a10ec15c82b307a23e9c688851500aa21ac434887711261fdc3d38079000a093c7bc443988ba482c3d283d108720a443f9443988ba025c22d84390186195c32c804d08aa176c2ae84b10fce1be43cd8d508fcf35343cdc1030382107c3cd87e68fe7117421f843d11721be46a887f3206922e622e843f087a40c46a687f380aa040c0e087df0fc622bc44987f30f4e485239bc34908ba482c04f80d70e6e067405f816d051a292c1588a430112294a39bc4c50abe0d2422e8c2724161cf4233809f08b6468c14f828d0e6e22e41e8817114b61e1452848b9887e10ec7d391091b511cde14687510a661e941e881711472297452886bf07721cdc3c383e71172296418588bb0d2e229436747a59f561be47d344c5984e1cf404f845b0f4a13140cf80bf0cae196422a861f0d9248942a944c588b6027c61387a50e7a15642ab845509f613f4365921f0e5a1aa43c783e705e613128cad2131d55460e19383e6984f0d24233845d013e426c7d690a50df20f440a58c27018a354c88dc43b0af246ca79fc1c110cb446c4324c2788ce117485282751f5a052c1e886f9087a10ec06b91951e7e1ed43db906310ee208c1fc8435008a224443691830c590d2604f845b08763c8439e919b24863e748ee907907a2052c1a491b715a6309c2ac855f236714544328103115e42463ef81c0984f05cc0ce923895a7116c22a84ff0cae3d2414891c120490d267ce814b233610ec6f192050f6e208c43691c6813f027c56943478cd23c3204fc45b09e60d2406480c7087e477c790845d08ce354c6f7803504e6027c3d788af0f46439c158846708b613cc8ef845d194a161c0cb85590e761d0404b8c2702ae0d1c0994c2788b613cc8ef845d08ce03246a980c71bde00d421f809f0f6a21dc3fb921b1ead0d261a48ad3a46e1174920481b822227ba1a4d1b309e6116c2c290910e7a46743d292070aa605cc0ce80bf0dea1c4c383834923721174905923d15a63a541e8920110352b4e3658c2715a6478405484870a5546e68cd9245237246ec3358f4ea48b48e4921c66b1dfd46d608889fea36746cc22e91b524833c343348f08a47f3eac3348faea36b4244279845b0b0a1cf48ce8553033a067c8da523d8d9604e4295848723c2480c613523b8086091c10d51b5a27e059c2954ad39e4a3de419b881b05662b4a8d9d091236a46cc91b828d0b0a116c91b919d033a05cc3d286f50e0e0d2491c866b08fe3d3c8158ae9866e2ba291ccf9d1e9240941e89226a46f48dc83e866d212548de334866b2101481e39e919d017e195a848d2071e413cfe22e8467214a37bc06b843f087a02843da88771122208484883790c5a0b342d285b11ff2010c1238f3ea12300f421c86270f2d3cfe146821a9e433c8483e846121213c8632f866b20fd103e1fc840e9b2b3c846d28d95027e374a790cf210276052479f4f219f12050c79052358f4648ce45787aea4630ff422c522f87ae3ba2916c3f900961042864c2c7219148ae43488931065230639b88c1030d47ae375874a8fe347ac3f8521f8e7e0a7c32b4f27877e487c0d54349858e0f141a44d9d820601da6c9cd93028e04f40a58d9c9b273c9c0a681451b253c9e6d581411e4d48a648b893f055e24d2912d2250e59489e19b881aa44b19fc2625223858e0d22910c3371efd487e17983e6a43b)) (q (ReplayFast.packedGroup 6 0xa7414f8308a5ab067c969c1a106114b4624791a8a59f0b34966c055233b1194259919ca597066c964c459026a1bbc8f252c782f213bc09252c580ce01a418448a987ea22a2961c021042d436e308826b04a6436c05052c18e7a165295fd0cd01694a9e1fd92a6a57b46bc3df52bb80de0c2295cc46d02fe02c295bc3c523c94ad604c861708ee43bc959c3ff24bd435602c846902ee04ec05890d501394ac630b90ef813243ba957c3c510f14ab694a809c945311cc51450d7852a078486b52ab86760cf426252a98506011c05552a78c2e2242952c5e908554a8e13790eca5430784126529f8d5e49d294ec5c9184d4a4e9498c289153126c454529b88da060405a52998b1614b294bd0ed252b44e420452938f7648cc87652918c364a3e30c8692a51b1ae4173528b8e2e18e2944c2d10522176c32a52878dea1442942c4b3083545ce30981e122e54a0e046825d0c26464c8d8884aa50310e4349861b08b149fe04b847b24d3185c2e59268a4fb0fe422c527b846601e293cc61721bd49562369254a4ef07a42f185a2a4eb0c9436b527380560852938c5d5245949be137823724af495c3cd526d864a0b8a935c2d1226e30a2934d0c724bd499e1378237246b464c91a918ca4cb1c2c34952638a021a4a930c88710b216da92fc63524bb1c74918c70b087248c4349525b878621e28e6c4892399496613790eb24af48d48c95255830202c2929d0d32449494686a8c28a49f48cc051524d8e221a4a925c7170c6922b63da87ad0f32434c4565249801202ca923c03b03c2028c922d0db0e69490e91287bb24660282920c3210d760b8a8e6c6e5239948fe37a8634a47b1eb4051441d899e107291cc04b0baa105291bc1c30185489e1e386ed0e9d44c62e39130a41b48342045225852a30a290fc7750e51486e2268636a42b121c261518788de461a906c5a50c6d482e23c8558821b1aec8b6410b821a042a8e0c4e9238148268d8809ca40f101c41c882ca40b150c900c875107d47fe3598728a3fb20e43d051f38c76149c20a51df9062101a8bec89b0e7a45f28eec7992219476639e8552a3af434c05851d38f7602c28e7c4ab0a5d02de05b90cd2219472e35b84aca38f078488644258bca10928e0c5610a2543be23b90eea377019401851b9852a46dc3dd80b2a36f43d40478611052a203c007910c917722ec204519d8f4220e420d50f1852a43c4827519ba21a46563fc884aa30f013c879517d88aa1942863c1e9218d45e64308886a2e70a6c886465b8cb6155c2ed84b1083d45be24d8406a29f111428a51438b8a175c349513b89fe226a88dc73d0f19442601a809ca1cf00f420350e5896622c286fc4730bca195286cc2772325431e2e090c18bc2168a852c04f0165425e23a806b0185423687680010165413e308829504a13fe637683c723c93c9614c8c289e4306044498d51800e02c26a6c58709e611dc2ac4a298bca10a2459c06b10ed22c602c841a915f013c3d690d3016522b6059800922191cbe04c872e9153023489d48a3811a47ca450c08d2285227e23d921e913b11dc8e8489b88ee461a44cc47b23bd225e23b91d2912702448a748818d8245e243fc6bb095521f626e8a28849b024c12642538126094a104c6c10411177636085dc8bbf1b042ef440787e6101a12ac09304a9094604982508e6b024c872440b87e6102a202c3f3080910261f98408896f1b0c25b46cf8d7a1b3a399c6bf0e69108635f8732883f0fd4210412b812204aa091c091024504a60488128824f0244093441987ea106220ec3f5083d0b461fa841c824b024409240b5811e02d215ec2bd05a10b5615e82d4815f023c05740b7811e02da058c08f0161106e1fa841a813b023404e40a1811a0282051c08d014521e616391ca86930d2422e908c90ef11cc8be482b88ee46723fdc82b0ff52056454881485d722a41754823915221fa3e2c8230f891fe641187f88fa7208c3e947c390461f0a407c8af101d004645780108fd322bc3f4485b90f2216a3ebc8790fad21be44b888090c322cc44c40dd9166037242fc8b311612166459887c8fab22cc3ea431d90ee0c72410c87710412126449886081d7228c07548479146217a41ec8a31079121645684848f8f22b43e34793915a1e4a422c8ad10dd19de45086769087227c33b4815913619da409c89d0ced121642c8484888f211c223480f908a111a406c849088d1f1e4218446863b204c18e47c5902a0c72175c80f05d51e5640682ea81d71f1c07540dd8f8a0372008c79500211e4e3c98010985311a404790d8984f01142084ae9876e45ba569c48f22e50a9e36382a6956f026455b4133813204ca097c099025d04d604c8134826f026409b442d87f610b2212c3fb0849297604b90c68187025c06147478d8e1d1a1a6c2c706990d2e163834a8e9f1b1c3a747498d8e1d22098c0990261124e1fe849281570254055474d8d8e1d32072c2cb01c90b8e16282e291831b2486045ed8d9217b2215c3fb0855109e1fd84268b470ffc2d1440d87f2103220ac3f90829104e1fc841288230fe420841ed859207b2260c6cb0981132636584c889871b2c26144c78d96131a45cc3f9117112be1fc84ae90eb224c43a48bb905e1e8a45cc04b0946175c20a489188e6116221cc4f7087121a6225852a902316fc2e686928fef) (ReplayFast.packedGroup 6 0x161499241e588c638740f280c70cda3c7c0628eb11dea117c952847f257604440818a250b0a3c44253849b1441079622e8f0108c63874035845f254a116c21384b908fe025c5fe8c01009212bc20780c50b361adc95d84a90d2610e493e80c70c3604447588f1b0206199c51285851e3d041622e8f0103ca340c0828ef5086219ac94e8f1a89c7052425bd39501410ce6217922c83cb00d487687b122b21ed43cc833903ca3ac219cc4631c3a1174780845f254a065c035845b01860a4401a90ed0f6a1e6421e866b0cda3c6c78f85891dae44340f08ec506723bd42179270867344f424a849b1e2213cc99241e58206367403d80091dae10f4158910c820b10f4082913c82eb19ac78d410588be4a9422e849b1e2213cc24b849d092a118c70e845b087603146c7803d21da1ed43d687b10f661e648688831108e46bc204866b020a14ac2c2866d1e3d04167808ed701923ac42c0806517f62ffc09c8175020a44341288e9d03c207940ae8ee70672204c43785b682eb0a440618173056606f2082d10d04a2002c0f181e506760cf4092884310c205d442d8795096e0414271831703814f760628e1ca57733ec2308d02a54b3c1c2308f1680df01bc952406d80da4aea9aac15b26a9156e042855aa7b73c843d653d9833a04da537c25b203d29a65378a7906a229a29ebc04908292bfe58484db15fd4f56054828ca7a7214c24053d1a1a602cc14a8ed491230fec44853cf80d611d4213442588e610929e6c0f3235147568ea8134a797013c231934300ed4b0e00992c2a79305cc52e53c788ba4f162c08480a78700ac10b53c18ae212029dfc04508294ef623488b0a777118c240407d80fa1ec29dcc71d0e263c723a6c54d079a1d329dbc16501550dc68a1836b809610521afc36b06e20d7c58b4a4f949e4ed4526835114a14ed6527835506b62b728ebc04f23ae01e29d2c45f15e715a42404adb8bca1954150806b098610b2527ca4f15b60d9c5724ae3858e0b149d2436986d22bcc571835115d50da61b48ae506ba2b721b4c35706d22b6a7e2c27504be09c47e240f181e203b401853b38812458424053b1807201da9d7c03d21d94eb623180b2a7570504449516988c6013c8b480b2a75300e401b8c38a74f058c38d8530a74b058c1f1871b07453c8686890d308da3c82927c5bd0871224e94d88930f76000c92752ad807a4ab29d1c0f500613f6e22a844b0bc219525a3c6bb05c9289e139826f1fb5288e5118b47144a13445134b4789aa134c5a44a23968a288c26e8b46a743118c05a4b2b86ea0d6c595539f84ee44f2975c69b25d544f601e913ca28f115422590cf8d921b1c3284b51806e2d3e0278078969b01b42144b4ba28e30a2516d0d31851224e94d90cf112521f6516887d1696134c2678b4e96972d3426c8b5090fb136c43e84d516951f9e3f3808aa73b091c068539b8f5a43b29ccc84f26554e5e0b98554a5ff4bfc3d95395a20e144a9c9c84f27114e46274845f101d4be604992f8a71f13ac09f859ea71b1ec49198831109e101c24084950abe14c29c5c05905a14e262ba8480a69300f49a4538782ae2ada915c4072456144a9c2c61104a54e0e02a841aa70315d424d848122c2101a9bfc03d01394df627f8132a6f71b8c3728458838f071c05f81aa876f0edc21053798026008410c5377852e09429bac43300ca28a29b9c1610a55093e1f9824ea6e31b7c8ab52238776488a9b7c69f0a1e1bfa9b6c6db08410f661d683d8a6d719e434384aaa6d30e748b65135a26a15029b3c6170c714d96370874aa623023c0c084ef262202c29b1c4f308ee1162990c14926424caa9b0c3cd0e9d4d7e37a8638a6bb078c110910ca567185c95984588fdf1fbc403535b89e64c729acc4550c6d4d5e0ab935589f214aa9a9c7170f214d4622a852aa69f18a4204534d8b0a47629a5d15b26554d260a4809ca66b00d499a534788ba16049a2c2cd26874ca4240534189f204d28ecc47723b1475e8eb87a0a67f1b14302528f8c7a18dc371928ea67b172487b533b8e2e162c296933988aa18d299bc04b0ba2105299ad0ed266348cc998884f09014cce30d861909461284349533180aa1eb43d8883922b201dc269841aa65f475c426532d8f86215a995c57d09014ca63d58856a64f1cf42ab516b84c645aa992c7170a5107fe0f081fea64720f44285321a2b6027298fd1f50a314c7623c8554a63713ac407520b832e482a3fed0d30ff9166e1fd859d0b3600c4215842908e22b4a881c5850a591fc601f87f122054c668699300a62f13fc0d55315807245ba878c25f08d243c2989c6170cad4c463e1884aa61f102441a88370fda1eac0ff930d801201e2985c42f232d4c263739222a60f00dc96750fba1f607fa982c7ab00f14c0e275859ea603016423480b0a5ff44142cf52fd8f7646b42cf52fb8f864ae297cc611101d4bde21a929ca5eb1cf432852f3853202d2978c61104be4432977c61122194abe09a92af02614bb61238216a1e711bc87952eb86261b3a974c30305454b9e296852b0d661b8c34946ed8dda0f1c3a452e590be1bf2971c48709514b863e1886ca3f7132c20d51d381220fd402c81770022474a2cfc49b23f508ae115859f03d94b7e07b84c690bb101c42e84e08493090412452dd88d61f1a96dc4930d254b660a488a8a5af))) (q (q (ReplayFast.packedGroup 6 0x539e2d890faa9cb0efc1c983e6a9c7126c42e54e18e7a16143c754df858a0b2410b54dd818a45e2a6dc6651e35536622e8efe89db00fc9c04243a8b612cc27682428837000420d51798cd63632121c4190836000402e8409080e0824351849722f108f6121823d0611535e880883110a24f1a9a7c00900024d3c88654d5896652f2a69c0ef061153260bc94c8a57745e495d54d18c2209948e354cfa20235f2a66c4eb028a111aa65c3c30545532609e91daa98f068414f9096a94b11d4a52451389d6144a432c1c110ca1462289c13f0a2552ee76f80752975531600f815b01722adaa61c29f0342297210dc23f0435530606f8136a97f056c27c852e83cf179c0f354bd82f213bc2a154bb827a111aa5cc15b296f13e4099549181225242a5ad2e708b152ce1df83e6a963051c7555111812e017c02191808f931f248888e96a4e7005c93954af858a0b2410c4fa7828e05347d354ad89d6050c28a54ab803e04daa54c6c70d96065c2ae54a788aa18e2a52c6c90d9601ac21654a3831604ca752cead029a3a92a50c14119d944e60519139080d527e24d8bf2a93b118422e8fa2a937158c2bd8fbca9331b2421654978c6a1154294549588ce4e0aa49d4752781524627787c6a5bb13a430992dca91f13bc0bc8126a91b0b2c1638134820b118408250af8ae2160c857548b893644f2a44c6b70955521e391863ca4c7140c931548588be4e02a41c7230a5d520635a82e2a8ff006c0178210a8fb0b5c00c5429889a18ea12ac60d04a94cfe364933ea7971c8c0b19166a2c310248b0944ea1f700fc87d531188da4c428e9c46923a546de12f91b6a1af096486b508d88c6423295fc29b257d4bee23492faa76b11b49e5435f86be4ed2a03c45d265543c602c90f0a48f0974923517d88ee45f20d4c313035106f627581bca74f1624a0350e58ec250a2006c00f0019121623490e4838f0f240e340dd858603721fbc3f70909413e12f904ea71711a49c553718b164e9a1d9c3b326e144ee0c7913aa8f711e40d083cb018544761c7911ca8f301242074b4786462d1a9b4c6b526d1431e30e90c695a71b2c5695477889a18e2a3ad161081151ce27c81570a5951c61de82a8a8df16049dd546d8e46518297fd2ff269126764ce8650a8d713cc2c3852aa8d300f4a33c4632701519602480aaa76301549d8546388ba4a92a30c4f902ba14ba1a0c15506820634097545f831e13fc0aa8130a8bb185c32a545b8ada12cc2328542a8b3172c10a5457909e514aa2ac28721ed514e2319388a8a300f49c0539988c64e623d7c7af0835146e28d8458a89f117c2b18480a783117c9e0544d8d9a182aa25c4e90a2951260a488a2a88f11648e4c3fd2391511601c9380a8870a0c31d544188761202a1fd4110f414cd622e9334a45b1744916543d87ea13a423287c6a87745644289388a8730154942543780aa1eb441c9284a7a7144c22f910527a54e4e9199392a86b20b441b90d30f5602cc1588078a1f743ec2045433846e0964027803721ae01e2a18c82f22dd50be231932aa85b125487350d78f42434c3d190f521ad4c169828836a84b121c26046598712496a329c659089a194a0d4d42503524baa942c4652509193e325864f08b1365634e86dd0c4e1bf26c9cd931b2950ae18c86cea8531a5c36754278d420b4aa12c69b05790b8635a82e0a8471e0c19590e2a84314942ca541f82c6505aa0ec3c30699506e1e18656904b20941ec510ba2164344128824d088a002c09452bf88de4afc8b954198b0e0772a0bc71b0a5950562d292aca8270c9435782e0a82311a43e7511d8d764472a07c7230c71490e12e9242a81b0fec1fe93cca8171dd4871480b86561df44055409845e0aa2a03c74103321562a02c39307d9500e0a480a0a80305949fb53ff82b602aa9fec1e10e694a8e01d92a28e431c8434953fb80d600c29fbc04727ed4fe61e8814b0f2d4fde13f80aaa6ef184c9bb53f5865a092a9f9c30304954fc619182dea7df07b401853ed896210b2907d1f50a29015e02b817b01612b46357916c8fbb004c90747d180ca10a2221c5290a5619fc3458ad088834ca403c400d8882003422181bd066e1f443cc8252837b0cdc0a28128815f05dc0de87df0fba1f3486980b5015e10ec0038124a7d70c8416f53e98296476a514c06b14514f9e14a80b2a7cb073406153e3808a104a9f0c2bf0762027a9efc3950e554f2e0bf91d6a3ab0264281834323a922c623488b0a73f160408193caa72f097487652898c2e4d8c8f58458901b172c14190f68f9f01648698839251202ca223c0910c2209a419b8447101a1f3c3cc812900164e1297dd0e500b24bec420539589d604fc09247a58296159c27487a4a6bb00e4203457f8afe1202992c435184d22c641c90d300b222c405884b1272d4aee9ae8208a54b0154168529d846e01e2904c27721d904160828f0a9803172c31e4bff89364e7a510c51510b74824436484381c6124a409c6b3095116de0628d0283cb219c4188404820b16dc0f281048b6f16dc082cd8f020a095c13b82730cda09bc78d8ee71e3e3b142e587958e3218f22dbc47f08c6387422e8f0108be4a9406280c725763ac4335866d1e363c7c2178ef5020600e42db8407106620dc8d787ab00f608dc15c8ec5038204e495445b7892a126c788859b89e6) (ReplayFast.packedGroup 6 0xb5c10b81df25de436c14992ab00b6036407f84b501d54b763698f08a017159ca2542139dbe0f4410983788da719aca6d866b0da5289e0cb917c8da701d4a7e86d3007a19b4a5d87ad0f6220e48ac88310812439c24a849b25ba09bc5138fff26e2402a96ec49b0d4653fc78a819725ba17948be8f1ca5bb0324a80863f007a4b7492c95028da701d4a7e86d3298f19940ba46d38cd653e433680c9007a43b489e87ad0f62127424d883922b220c420486d329fe3c52369c47b0c7e07bc0cb91472a0253cca81806b298e425c9f6829d0da5540e8428d9d212554066ac8cbf9b3a358a369c5e522fa32fc36990b2a9fb19ac03a94f929fa3abaa7fc45f0ad2457aa7ec0750b02457c22e810501363bfca7dd37501ad53e612e8ed4a9ef160422e915ea9df055ca5b438187760e0443c54ed82ae13e4a5154e787fe07a401854e382763c1c0ce8e94a9bb31046218248a9931ac42ec54bba72e4a8c7e85491863e0c229c7c26f04ba3f428a3d147232145e62ed841880eb01d40639178a61b11aca4848978b0e13cc44b46d38bca431c2c384f3097e12e42ac87430d26173c3695179a2f2361a965c33726ed4b1e75e8ecf04e208dca7352bb88f2065c06152138c9a18128bcc075018e45e28b7d1a90ab9422e99192849f5f00fc8b74f3f8d961b1c2ab4d9d832e20aa369c30904361b4c3024a1f8bb645f2465c779054d1e960c593868f2f0a2c1d4453f877a0fa223fc3bd054501d6a6e847f29da01d4755453b87a63eba03ac07519f63c248808ebd0206044479f8edf07a23c1c29d87a51e0914ee0888f3f1dbe3c1c1e8810300720fcc3cb87a30f421e9c41791af080e12546ce8e9509f2056c9aa852f0abe164c3bb87851d9e06fc4658a1f0c2214fc29d87c69b3b05e495d47979dbe3c1c1e8810300723674166804d0f2e3a5427c815b1df211d41fd80970cbe3c2c9f68ad3259604c23cbc13d0f2d3cfe08184012802129c98647cb827a422c3e594c88f4b159c3d2814b1e7d1e5e0bc80770376001c3ef82558f9a4b1a03aceab1e1233ec03a910102223af4081840104aa129c2788833235e4c3476f83d124261e5a986c27f1e0a126c767825f14051e5e3cb8f0484ab011c23c8039012e13cc9868495080e20d441b87990f560b346ce8009009a3a5477c819d07f652e40618459066a0a4412a8ecea61b13cc23c8e95033a056ca5c80ab0a5e531432c80c280eb33ec03a8f08a57704f40dd464b8be210b203ad1010c9601d475e464b89e220cc882938f1e0913c698a8f0480eb040c23c809709e6500476f83d1027a01d41fd845909e21e9c8d781bb038205cc2af90970ab2192c40fc65f1e1513c604b84f308f20fec22c94011dbe04f41e88275020600e46ce800909e220d44198799235e06ec0e081730abe425c2ac82910c964bbc3fac65f206d13c62048ecf001204f41e88275066e4e143fa881f0c4e0dda03ac03900ea20dc3d582cd1df101d603a803907e6101c20485ad0b4e3be402a82cd0f461e8487a883927060b4436184831d9e3b7c13a861129760cdc9c284f126ee0b0495d5101807244042d88271046e20dc87d87ab2619538612c9034a9b312cc4d3447fa9ba11fca76548f8b3e10ec9c053ed8bca10b29a2c581007211749a2508b866e523a65cc2751ee511fe335847e9963213c417935d10a24564426883908ba4e0c26793b0993b20bc98a489180721a1622e938088ff3abca77847f294a19ac36286850cf20c1417a86c908023274448824b0bb21812448c03903de19944488cb1280e213c4268851105e20e48ac935d08121a8ca7948918cca32f4362830105ea00e4a0083e70cda3304a7092cf197111fea77847f112219ac84594d900d611d49f68237279220dc3d591f8a7db199401c8fff201215f49f654d9a9b24f12845c85122b2538c427882f262a3ffa448c66b08fe53bc76a908b29ee040c2c08481087a3b0c11b825900f61e8c3d390f5235e471c14882b31121422ea7b93c10cda422c03a93c4a11705942c0848108ba422c849871b220553de42891591d86538e11b91f8a5bb53cc7f7447f8cd611fa448d09702e606fa23fc47f29b5217604992dc88ff53bc01c847b112253dc9e093c508ba11fc42e94f900ea01ac78793ed8bca10b4258810329c5217623d80392156422c081849b00d617949f6885ca9f309fc23d8047012e431c77f83fb00d6531c2f29181085a12fc25c821b25a60b5c00c85cf23c21a4c3a18650a9ef213c41793c9a62a3c3a448c04729de50049e493c10cda3c5401c80970b02120403a83fb00d6460408188910b0a3c72a7ac337027a29aa448c09709e6224478e91d9096212e442e91e1092a1c4c29453c9a80200e4427882f26ba125433693c91dc953ce22e8055254a01e411a9260a7930f4442b91e3280211ec04b8bf71e3a431ca798f150ae2532474d815b09f24d54297878502221c1c9dc810327922334349829f01c64b22a79cf1d09e620ac2c2852b02e604e42c091daa793215c8f1885122b2040c2c08d9d037e01349e4510389e6440aa78c8350f32471aa77c66b1a01017620c805d24c3165c93085de90c321844438880a9db537406b54eb8e5a1e2aa6ec0c529b9539e0f094e68fe31fc4a6852d3a5ae29740f392d2a9bb53746c34003800643449ca54e9866e25fa974c2ff25d1)) (q (ReplayFast.packedGroup 6 0x55cc5ea82f705da0f9c28e8c4f07a24bdc53dcc3304da0be4176824b16d208dc523451d97aa0bdc17683e714f64bdc5b580d52ae630d401b82372ade013404a806b18de117403c866522b231d4428861708f61724995927d27ae18d428e8c7094f70f4453d92f707a255cc34082ed0d220bec16382c516ca17249eb81170b02040c8f68a1b143a14842544a7b84b655ccab782f905da0b1c16292f704962b742e48b1f15e22c9c1ad80a914f5291e16382c5148d2b7612d82c7058a035405c8add148f2aac0548a4695bb096c16382c5059608dc0fc8add162e02a419b812f16bd29fe16382c515aa2c3c5888b0d015218cc1ad8a7eaae701241419560aae30d749c25567812a559aab7c09507f201248c0556d80e6033aab5c173026e13fc62f556985f20bdc17682fb171935466a8884d285d559e02091baaacb434cab1c84d28dd354686990d11aa14c5e17b82fb058e0b2c097931729194c6698c87acaac30b2416285d50431555e16382cb02e605dc0bf8c0d2aae3202aafc84d271155762698480aab74c8ca1c5537885e54da8ddc2c905960fec8dd555982b6554aa94c05f2a51555e27f813694ff29fc1ae8a6a82bb0574aa94083aa5251e402f80d2810302040419180aaab0a14055555389f25232aa8c0a902e1553e3328b7aa7df0e7400c528fa51e1c7431e433b80d611d41fd8097067610a456985e927dd55362e392808b8b17143105533829654caaa5c7910f1a1b543a08308aa931ae434953b38b4a4eca927c5c7249d551e13091c6aa8b067406152ef8f324bba98ec4ff033a4c72aa1c6f50a3155062c284a6aa7f1c5ca4b553d8b4a525aa9dd33121d954e638b863caa6f172420654ab83c253449c28291066a52ac061553589fe067409855338df21462a98c6b505cd54be94894fcaa5b0004942552ba466213c9e3552987f201148c04b07926e07e44a54ae18d161c9a558cae1156207e4583552781e6131aa92d52504f2099c7e355259faa098c80753c5a4664f12a8acd83297b00ec75c487384ca07fa092c4b302f252f4277813d10e221cc3e6883d2a2a04929f6c26927d92e365fc8bf706112e2e5c68b8b0611511e24d8d88a2531c2c38e8631288d3a5e33f91289d1f3a3c0a0814d1d2d548e01e882f2a311c8627985850e41456e8ad9406a94304dc098815523c903fe39180fe8e431c5c083470f8e1e1c82857c57d215d3e2e0a48f04988b3e2c76f4253982e05246224127a94233d2091c123024e002c2228252aa434c5c09a551f89363c3a9caceaf028e3b921c2c01924e60e126a8c1771aa24e52a8ec37f026d546e38b9102aa3310242d2863ca56f4adc55b551788ba1202a8ac0072509544e07184aaaa230524770550f89363c12a86c7170b16525aa85c14d1145542631e94a7282a14b2a83c1031d5d541635487288e5f1cbc0984f8b9dd2160c2b78f8a825304a40058252a6631174998550388aa14ba230c4611d011fce2d287f29d5b00f475652dda9e64eea33bc6130ced459689e803d22ca118c96e53c5909e4f12a0ac1392829109e2198426aa031c1434954fd8e4618eaa7cc3c10cad53ce26593bca9d70f1409854b1a9623b7a3e7c46908ee1f3aa30c15d026a0e24a3054e38d921b143044677807a19da9a4c2c5059208428add15b269152ee6148643271552460718692a897438c36b86ad0a5d3ef62598fbc83cf0b14a48406980d2079a9f6c337270a002c09153e58f024a7a9a7d13d25bb13648af52d38b02457a7acc5270e591a0e33c86830d8e53aa7a8c14d02823d423d2d09d0f4a3d6260acc13182a0c223e3c46d0f8d10ae032842aa52f1a2c392524980da12fc216523d8d8e194a1c2c3850269468e24d8d18a217126c84450db89363bea756d0ed08c601643d6915f227a20e48fd4beb8b4a4a5a456c6c50d8e1e3a3d7c26b1d9d1b4e41c84848cef11bc14d8625915a43b22d8d263026d16b687687b50f5a1e64869924925dd169e3de883d090913c622f856322bd12d624d8e7a868f0cdc0a0910b24790cee035842683c7126c6ae4107807a14a42968495027244e2080c49b1d5903fe27c815d0a5901d602a87ae80b71b4c78486d301fe12d423d807504ee016c01e834709e201ac9f68ad319f6464c89e824f0f6a1ec424e849b092e169c3cc915917d62fbc78287a51d2a16b41488ecf0c224bbc128800903c60cf419d80770cee041c080809e8b5b125423d8a5d246e4f940c884c3091a14aa278ccfb23261eb477c883928723c1a1a3c05b0da603fc25a8075007a48243d8883119f613c46ce8346896b1b4c40f40ff8192016a03ec23700fa4a8a02dc07500b603ae04d80d680b71b4c03a803d00b603fc0758ff704874a5495140ff8da603fc78442138ada535207fc6d300b616c475e405b8da6016c40f92dc80b701d496e827700b6093a075c277049d016e3698eab25ba010c02f9375048e189c312866900ea09dc89e849b007a48243d888310f5a211441c87b51042169c2d2863f0da6026c77c8beb17de3c147678f0d01fe05cc07594e300b6084a07fc7b110621eb441c87b50f3211ec8d1882b05223c1c9a7928480b700f490487b110622fbc5f58277227a125c3d6884510721ed43cc85a70b5a169431f817300b63c1c075c4650485016e0b98bf117de2fb45f58277033a067c74a92d30616) (ReplayFast.packedGroup 6 0xfbc5d78cb70e462a4e31a9415074529fe17c82f70546185c52f82a108f6043c5ea807f122a090c64a94f71745090e04087190c2e043c5ea807f05da503c31a82810b4a090c22e8a7b170e00fca498ba70e7a20ac2c2910329ca1e3253dc03d255a43b409c938c848701fc5cb8c3d007a090a52fc10f17aa01fc53d8a5f109e48cca018b8094f719b417c808105ee0a8c087807f08ba29ec38c82f905ee0a8c30b82a108f6291c48a8b97291631e248ac2f905ee1a4417d891494f753ec6504a5fa6562f52523c5c90c6929169e0872119751ff63fe82ba94772f3414a8c6481032f8c03f8081050e0bdc17683e7148a28ec0694a4580fe035a51dcbd507a20b2416382c5008644444b5897f06ba2684319821713eb02244c749f3809e4f9a040c08117c524562f292f515b5020603f8bd5021e0bdc17683e707a2454449f80d701022bb2489c91304ba09cc627491385f20bdc17682fb1716096c5c7410f821e110603f8b80836f10ec915410f84ba2f7a05cc04b05025582041c2810b9648ea03fc0b92ace01fc60d8c57010603145dd408388ba0be417b80ad00b20a8404187bd21a620f4426938b278219942ed866d18be3194329873d18cd020e16382cb257202c4ab58b1080ff02e417c82f701060314150810f182e2ee414a807f0cd630aa087c0b90106031408782f905ee0a845d9829517b201fe020809505920b14141821100fe02244ad9180821f02e40629567021e19ac64d410f817a19ac5e440838172031404180b9021e06dc01f9567088230945dc87c188ba016491287bb0f7a434c417883d109a101c28ed1fb0901110617c82f70542020c05c810f036e00fc12c81e12ace025428e87c1052a244c054844092270bdc17683e705f60b1c16293170346244c1e88b0f161a0d6c52f4913858e31bc605817723a62a7c08f8a3a8f830bdc1768259021e02e428e83e7177a0f443e080a9058e4c5ca7a8bb68f830254576893f0101147617c82f7054202e404a828517660a54220c9350373020456b41b784b2559c17c82f705f6308463c80c5177e0a8414a955718521f043ff81b7164e0a140d18a9a836f308417b82ed058a0f9c63583d105762c340fc8a7e821f02e4ab38083021e30846428c790c2211740db80c5177d06de12c81e1052a555c02c80b6821f016c3358c2b19362f2405ed565244902ee31985d881731104041809505ee0bb416380d50176029c05480b9017a2d7c5b18b6d00b60a141f38b6b18e206da05ec0830882035405d80a9012a029c05c80bd04ae0bb417c824b05ee08dc604828507ce06dc0878c0b180a0f4452341b785ee0bb41f38c1b189e0f4453d410f8106110406a80bb0152025405380b9017a08dc12b82ed05f2092c17b83e717c60b1c1628337148e29141b38ab4817b0bdc17682c7182e30e4603805b050a0f9c61a8c71186502e616382cb025e523405c8451230102ee06a8441012a0b24165810f036e00c405d80bd01722f6404184411822025416482cb036e00c4026806b03724ea417682f9049608dc03c87a30f4245643f4882f107221444898259154a1474549491398a6306c62b845d270610249e084810962169462f855f26b2155228ec09505920b2c60881b7006201ac17682f90882092c48982c71552245402682f705f607840ff82970f26169409090f7182a30b464f94c5280e2fca0dccb6916da2dc45b2825903c2117401f81b90812169487b954e837320d4416879910721cd41688b7b0bb651720dbc2ed05f211041258083058a112422981b716c62d945b48b6d04b200fc48b893712862c1c0fc85f129262ddc336954f25ea2df20dbc51d036e245a087c0d51822110417b82ed058e0b1401980a511760f9c0dc810f183a305c1368a4e83732d945b48259037122ee17b82ed058e0b141d083a70e320fba0dcc2f705da0b1c16283e7149e2daa087c441021e06de11b8bd8821f020c2208be505f60bb408782f904962f6417b82ed058e0b1445d8bdf03c2096487d8aa9154e290c2d2835b037206dc5f18ab115560e9c3c283ee917727cc4fa807b03f622ea608c08318211106041809505920b140238c610882460406a80b918ea08642e58c1098eb0bdc17683e7058e0b2c14180a900b6314c0978c2118d63034638c3d129e91106630808308820a0c22882f705da0f9c05480d5291a016c6108c0d18d604f41e888ea8883020c02382c9058a086406a85cb0881318602382c5059209fc10c85cb1813020c6044c1180b62f92604c0d50883016c3358c8481070b2416280490106110413f85d104312f4e0548a3a964f056498b4ae5a19a5342220c08308820a143358bf688831474041956f009a01249db8bd915ca03540358bf317aa2d6c5f48237006e1174220932a95cb020ca3281592ade0be417b82fb00be068c1508bdf17aa2f4c5d98177052a2a6a28ecbd904b22f7a041cbe301062f5428e82f705da0f9cab780d5017219ac1e8868d0d020b1c1628c6104b62c9c054836915ca1cb419b955918212c9e16382cb025e53d4608408397aa0f4428e82f705da0f9cab782f9058e0b1402f82a10cd62f24630825b052a020c5878b0d06b62c7e0548a5e96234f9c05881771811020e17b82ed07ce0fe404a868d0d020b1c162946506d202047ac808295e32dec11b8c4695bb2dc411b8c3c8a3b)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc9b94c0d907253ca605c5371dc5302602c873d08ee301e32b86510522176c9354b7188c62dc2602c46500aa2dee2b48b7a980748cca2b4bfd84ba34825fbc435232d2fd601b929c97e716f4aa64be98092297a0f4c1e90bd62ad25a8c23716a12f8e12e948a97bf43ac3d187a122b220bc41c8851080e2f669c184cb09012f5643b801314bd2f361418636979326741504bc78bca4a9c5e0c651133a47aa5dfd187193a1eea5dec25722791a3e22686348cfb1a3c33e84a8977711bc9794b4d969a48525dcc54924292ede13b938e976744dc9de4bad82863a4a5d3c7310a812e8e1e58748972f3a447774b93a4a24a8a5c7c26f04ee3ffa5c6d4471b052d5e3b78b5697171d643af875516792e061e482a896af1da45ab469185f61a4426147fd852a1ff49f34b7ba11612025bbd2852402516a5b8c56909024c8c2424b6b8e2e4a625b4c5a527ad2d969eb94650c6614ba5b1d3d70c6a125494345ad84ee0a542d64b5f80b603425adc285276d2d66999927c96ab063c9c34b3b833a1562593c58922352c4604a9479161f47bc2a54b0d850a1c649b34af1806a028a56ec15927ed2b5e0bb930094d7453c3164a6588da12cc90293bc94c71ab497147ef86561aac3c386d684770af43f7823a90c31b042cb8860949f1a4434084a486bf293c1af8a6b14c60d4c5324a6b86ca0d645354abf957e2b5c59b875f16a92b5e3ae8773167d2afe3b7876d0eb22cea55ac6190b452ace27991d9228220aa2a5c3f926c515162a5854508b12ac62ea804b04292aae38b936681cb123c07a80e48ff31ab436b47d384ba500a094c7d30ff204a2522c07f18f925661e083bb0de524560358475085122ee11b8958814b029445d8be49227001439a42c988c64292129c03f2909043e27f82c705962912052cbf71176043c129866d0cca244c55585cb007202945d68baf0c2e492c5d1938108b6117448a8b96814b0b2416280a49557553c4068b58922719b45fb88bb021e094c03f85cb122644f424a949f2a1a300a489c09b04ae0974489863d0e32319a052c2832552029410c4721895614a2129cb5b04a60bb417c824b0cda199455582370e422ff24acc04f21ae2d3a390c03900fe1a04176861708e649e42f2865112b21b5c90985a5081220dc8d887ab0e422d3c5d780c7179d2aae6258959188d094e21b825305da0be4125807f15562ac48758bd8956300e43d187a1105e20e420487f328c52aae17682f904960bdc56e8b97018e315c1508bc1052a2aca129c69105f646a401c82ed05f2092c1298721227a1eb43d88839106210242d286070bb6518c61e8add00fa133c55f4aa78832176c51349598c2e11cc48a472184a643b233bc25d0ced06e604b82c905960fec9fd410f97ee043c019804303722ecc231895904a61c82549c1572aa51c868769233109e4e042bf94ff17e6300c3908bf492b32a4c5c049338c2e4d8a0dcc0c900fd043e03f810f01922eca087c0ad17ee2a4c17c82f705da0bec0dc82a1154e043c5c38b8b04b20a54499410f954e2a4c12982f9015a0bdc1508ead126602b40874933926610cc4ac91ba954f0b1404141b997ee06e454fc2c9058a172c9764933953e2fa20dcc2f9015a0bdc1508a93050e02b44898aa70372043e14a810f26ea315a0dcc935126606e2553c913153f3ab45c04a93819601fa45dc8bb17ed28ee16382cb147522ee54988bb25ee02b406880ad05f20becab78a5f00e12a4e5d988bb152655a2220c441148d2a4e54983f905920b2c04b8031009a090c17c82ed154e2a7c125956104ae2aaa54fcaa715260fe416482cb012e00c40268243153e094c555d23516b52a9e54983f905920b2c04b803100d6090c1198a9f04a62b7499a8b5a953f0b2416285d5042d2a4e03f80c71701297e2e4842f082122ee45d804500920342522c18f026d22ee45d804516b528ee0aa812e91772fdc0248b810066012c5ec8bdf04c643b43da879903c2005411b87350fd62ff42d2861708f649f433693590c6a300c220c719050d094e137825d186501fe17c82f705da0bec03f866b1719090e04b952882bb213c426923321a64232087ca3b052e0a645dd4081815a034a03fc44114be02045ea82f705da19b4332807f07de330c30b90df194211740878cb72696094a087c2c7058a141c3918a93153d01fe0408719021e185c31a85c900fe297c04088bb02ba043c30b8a4508822f5486f824318a6303463c8bbf0276490a522c2f705f611ec53f86570e7a069a087c081117605743328441021e2f54609813b01421ec49199159109e2a9c5228c8895531d3c3c44aa78cca02e497b8af123f2553a45dc66508822f5403f82530f66441445d8cb3154e322497b80d6954f052401e948e9177297c30b88bb08b6117c22e86570e7a437c64b48bb84a648cc4278bd5265622ea53fd1a114b922ee45d861704a648cc427844114be2f5462e90df192a490c2408bc70ae211ec8e88cac917711045ea814917e5094e2208081021e0284951813904a60a0445d4a5f85f2020417b82a30c2e19b452f8a7f153e1c645538a4718fd2a9e04082f905ee0a8c30b866d14be29fc54f8719281e0a04150847b17aa01fc48a8a47172631e461c845d154b4f149514a9f996e32343918a4694ff297c33682f901020bdc151861700fe0bb416382c514fe) (ReplayFast.packedGroup 6 0x162ca0b533ba6762daaaabc3e3164d4cee927933aa74b48cc42793a48817125420554b5887252d2aa9c66b0149553e9998a46804313d427b8811081a128c22584550872178c2d180210851553642782572a45473e345867b0de2473aa94c04b2a4322e42e890c7082a540621c84a123c249f20d5c2f305de06aa22bc4f508ae112c5f954fb89e616145598528a9ef0c7c1938216a9cb078415c90faa9c3114c14294d58e3e18e231dc71f050218ea60dc45307fe0ff422485cf0be2306c34954d38e0a1c448e4471f8e1a1c7c8e4530f80724c3a8c1ccad23054836a1a920ca88308dc01b93c4a3334dec8cc4beb807a1c8ca07863504ae2faa323c2210c8e08228abc3b122ae060c3ed8818a83f13cca0f4833906620c4882885128821442997c46328ce4e24000932ea97b139c2885347806e4d1aa54c4ff02614f4e2b184e927a5526e23b8ee298d711dc4168c6b287d523e032843301155236999924aa86b013c23180392869153e246854f0a0951763be8748a8af1b7419f5447864e0894125543f905a20c445888510abe545aa0ac4b908594ff612e8ea2992f161464b539b807a4e6a211c0950082108a9fdc66524c2518a9cdd41127354fce359848909514f662d2924aa78b013c5a787b921e54eb62ba915ca75303c4089522d886a48b29d1c055287e01e2489c25d12264e5a9c7c49b21ce20dc8d8938d807a4e5c7515377a9ce1a4a3e3c08f0f8d4d2e3ba9364835f06bc1ec531f86561e1c3fc43c98792534a111c0450446461298bc39d22310e661cc930983aa5542936c6af24d921be0968344864b1abc19282e481f303e49d1480790de201a979c38b26114bb612d9376a5cf4aa42ea92392666149ca214b69892a2da2510c6f51441102e2d2840aa5cb148c25252e38a421292425c0930c26119c425460f8c1e11bc42552d1858e0b2c27f93d8a59315d4a5652ab8aea28825a0cb8b16ae2d02619c25f18654a7623c8587032e4692457c8af232531861898c60948b090c5225299a19a4eb294ac0a517d94a1e87a91c6a4d7016c1218c7ca4a3011ca6f46918d2210b2522c05b0192291262ccbc3052a3162572c29515ca48928a4c54f23d5370612e903e9523097c13b8dc0881700f48a4840a951b2a445468a8a95231db43b38a90a4771bcc8e4522187f218e42ec5215877a0fba477c8ef04de09747e6520587821d2a900c3c10efa0fba3e4c7c91af23622343c687095135e66bd813f1af136c61388db0a3df53847fb51ed80b6034a5c7cb8f1bea09c46dc4db184be36c28e9c26f29fd474602080aa9f173e2c75548ef9b7209646e3463b88a618ea19fc3b1067d23b647688ef006146ee2e58604876f19141db4a7194e22a441b08a58a3730a2405551a188ae14aa8cdc56922fd0d1e76f81451d29099e1338346951b1d845464f23828e05047914e8f88a214aa710c13f1c412a267478a891b01462e19181d70225454636286c70f112e062e5860a951b2a443b68a8c951f0efc0d14a878aae28f477141a3950e068a544ce8f1af205146c44a87aa4204ba520c50f0a1a26da51fc3bb23c928f651e8a3f150e14f45474a3f8a7214dc5444a3d947e28f429a8a40844f19ac32f90628447089c111455b844a02fc5c0432d865a156c04293f2a29f4c8c9de4a6582fe159c2748a64a28f187c22c514180764572897c03f28cd446ea33800118b944262be90ff829206da874c7171dd143961418214a11b26749b2508b80724a548c94c0780b211a46034fbd82fe2eea7acc463105a20c4869883910a24c049de853709013cae10382e08447088c0184f298a42129a748d2df15a613042468136836f126c0db9380992f13cc38b859b0a5a125464b4d5187e62172690c2250551330e04b847b21fd32ee2be931f26551d063a083c90ab132de7de8fa496ef14941cb872a94d74b94453487190e24a4438885c70c7921c631b86390b8e16f4a804255a19a0932092c465024902de0c080b682f315b4277817908ca53545bb8871000e09522cecfd51e5e0cdc7e341ed8b3a07b22a4c54925bd223e8d6888f14d532ce8c58f228a333b949108f2883cb126c0f2851888472b4c018842301f2131a656c2fd05de092a3fed3e70ffa1eec3f490f503fa0d441264c9f901a3dc264dc4631aa11c0e45092330e06326a64ed301265a545a64dc84f2a2d325e09c88a0992b185c23b927c991b26749444c7f907a50e263ad33327ad31c68f0854a98df22c4635c45528211c0e60687ac8e030a7c52e43218916122409a42e186420b82338c7010ce21c0a633cf83066e3caa58bc37306c22c5a632c1db07cd318634d912f25d52c6e1a9836d06ca2c6a08bc2f10606045a62fc05918bb4f0499692b898af01ac95d80d6989f00dc8744431808a10c4032808a80d308fc0344c478afa526a608c587182130f612c93fc83d3170c0f44a9f80862a7a44bc03d297906660cc8896986b11dc8a34c2d88f252a20e3c31921c903be07781c6977303dc5dc40f581ea4b4256dc47315b5196e23b865a985702649644c25857e4aaa610c0932335307622a92e690c7097c8dc459f8dd2116225bc579096d000e0bb8579093613ac2cf922b0006218a086c0450ba2091c2098019021a461260dc7390ca12bce4268af2982f0604277856914c9305601a93312211304e7fc85569823)) (q (ReplayFast.packedGroup 6 0x114c1ff83fd005211245d790bb24be1c0c898870b0c712ebe332863b00ee01fc22983ff0052112445d925f0e064d9c2e39230917719ac03b845308923f0402d8e852822558a381c03f0cca18ec03b807f08a60ffc014844924be1694204883110a2112401484512252545c2af80a90a5918ee2298449198901de2298451005211241fd95ab0e0601dc06380cb1cea2f3c7358bd119d61174332866b1d0e3a1440694e11c923ba4875823704da1e8c3d09159261e20bc41c88510b4a4d749529517256643dc2ed8e7d0152267432a850b2256238a03bd5ab00ee1c0c6bb805b08a637c445d85cb0c6a2ebc5d8863b003600bc5ec8233042e00a422483ff24be446437386e10d6a08546e68ee9005a199415c8e050cae02fc14f85b12af253a46d04bd980ee56ac1fd87031aee37ac6f880c919b6015401c845d00f21e8c3d09159105e20e44288bd926b922eead5807707f61c0c6bb80c919b600e402d8deb17622ebc2298dbf21d61e8c4178cab08111c0e03b95ab08a200a42248703189622ec5d78bb11c0a37fc6548dbf007e19ac2048e030b4a4acca338df899530fec03b88bb1bd61c0c70280ad01a22ec45d78c4b048e32a43358e029953114c017801b005211242e5863b24d2085c60391170c6922eead58c4b0e06032c45d8ca91aaa3b1c01c8453050648326aacd65101a347a654c0cb189632a43358d62995332a445d95ab18961c0c2298449007235545a787a10cd6504485d4d55807250d420384090d46016423182350cd64984a31904310821f0c9f34ca99176312c38183fb1fe24254406866b212522eeadc8ca92b5600fc06587031aca22ec8224ca9ab56032c229844928221e848758d0498971c0c03b95ab08a611241fd90811be242a40658d550072312c7fd82372745312ead580771be2032c6aa803907f6420440690a719521eec3de882f22b210245a785a50466312a654d2252071312e03b8df107f64204228802f003600b410a9039015209fc8788ee9066a04d49084703815a56ac38180730072510406893c5046619947fd8c4b0cbe429a625c02f0036172c872470380ee19946aa80cb1be101deadc80772b561c0c5bec03d080e44f441682ad14591c0ead580772b723c340f1813908a21254ad78b710a56161c78c41e38e064dfa03bc3fb1e0601dcad5845303c6032402d862316fa3fec6268c4b1a3e32a412b94d52b352df6ad581e30192016c03b809b08a649641378b7f16fa093c655c5a50c6e18d438f828683c701dcad5845307fe00a42248e75179e2f44724826f2b82093c2d2863524be1c7c6344077ab56114c1ff8029089201dc0f18bcf17a2394412e95c1049e169492f863b18d356b477441e3ab560fec02d81e3205e097489e83fb2b56199484a8623014a328c93f910a83c756ac02d8623014a03240f781e3195632a4acd825d18d2172c31d4cab8cca35920f1c623014a56ac0648451005211246558b7f1a5e0974127913d0b4a4acc0f14cab8c4607bc65482570b9643da654d3af049e44f492b87ad0f4b1a8c11a883927f501de0f795ab007a00b41fd9081195632a473a90390192016c12e93971aaa188c89e908b24ae1ed43d687b100aa169435182350f3220e48ac88310c7601dc77487a524c210723d2d2cb262a1e92ae0c05b0cd63a12adfc453089250426ffc3fb1bd611442248f59287e37fa662d0cf198956f64d484cb09b256ee4d3940d119d56e61fd8f029983330438755b7936e26f4adac3fd07f6137426888d1279a26d2ad9c3f9094d56c62598561138156be24d8f12ab5b542c73e55ab87f23bda8a3d147138e133c46d5147899a136c469420d91d625fc1b189a0840b11e404b84fd228d06c6102820d0061042607381b102114536179914c884f019421355a995ca371a08ac2fb05da0452570c67f15c1064e0c9913e870f00b40988387026d569e253849282ab0554ad2c18f26f9568e232805902fe02c495e91daab4315b4092516180724582acfc25d1d9d06260c494c0aa2304e45448501255d3606a888d81028e052c6c4550faa1e3bb2aced5751cbd566e1398ee8ab3311b42748862911310bc21242e98b2e222440a82e90411565e37086a90eea1c9a9b7c7530db64dbaacac3bd2b27075c8e1559184fe5192a88cea51af508c611884d909ba2c026e9c25d1da11ebe3d78f089b4b25943b289629b033694a888d811ba536967528da4967713fc23c8b3a900f136489e42bd857a201c85f46718c4e19c2ac6c39f2b19563e0548286887f18cc21f558d8a4a4c22ac5c527146956262458489255d04b609683c525e5561e1cd8f2aab0b076c1f6438d863e0e341f3558389e614b2036c06d08594b1696280c2a84f14b41f843118622509a8abc11d22ad560626c88c2aaff101c01f8ea11d763a2c56b8e0a91ef238c47381f911ed55f618882d2aaf70cac36b50e183ae43828abc0e722ad4f8607393e0aaf30c7c1c683e8a9671b241178308a2ab4554a5955778ca208bc32b4d818296360213cc03b04f243b2866c6170ca119ce3dc8b4e8b771c1431a45ad84ee0a542d68611000a000488690cd27cd16e62dc86730b7555d614a8299204136c66d88bb71b9609646de4db1976e36c2ab7c61708f6433c8e48439198555ae22b8cc2aacf09bca455561850218f2a97c2812a5d0f1e1e3834ca82f) (ReplayFast.packedGroup 6 0x267c3a9876313461d344cb423f924e01dc11f895199561cbe22985fd0c690d16ace9575052e392a170d01b052a396211fc077124e08fc1638ff910f21b9c18091c90d52330211fc23f05c201dc493872f07f2006c1a289510156070c4aa886f1f0a0f5c49f495586320f4c4bf495180ee254403b866d1dbd240619790e2868b0b8422883f900461124016813701860d144a8900f1ca63cf414a89551202047405488e492a30f4c5ec434587f23f041a2886f063225fc1b2896890df403c12c8fd48e5f0fe41438dcf1f820d1649f876f129908fe4a885cb048a2f3411f824708a2008c224802d01a2030c43783450e5e035a5e6c453005e006c1418bd12885254612285cb124e01dc017801b12a22f341418bd1a90208625e6c245047e091c2e5862308a618dc1fc802308923fec06880c301ae065491b8c6d07a62f424a8c5cb08a618d2493c45308a20ff4493832712a22f341f4830105ee0f041dd8c8ea0ef114c22486550be618d25e6d077124e25445e6837d064e01dc229845107fa424c1f782f70782323e3798c8ea127114c31a85fd1e4941de03b83f908921b2436390cd0cc6322a5e6c4530c712546493832700ee2f341f483951f82114c1fc86370b96254483acbe50e3d25461fc86c71876315412c89509f83114c2fe8636979b008c22483bd077e030c7e08bcd27393f0617b83010e3e01dc19382fd07820fb47e0824b01960a1a7e0c4530c6e172c2fe895107f2092c0658dce924f249c4988fc100ee1d64a11892c9ff7029463e4927924e3f041fc801b0d8e0f041f4871f072a314c9a48c3904b2245a493cfc100ee0bd4176832b0e3e24b41f6876d03b6249a7e0cfc100ed3fc626a88c49f8324bc3b087550ece24b449889270656076c9004f5b9eb624ba3b5c7650ed6274a7d2c5b511061e7c1694f5f932213344c94f5b8ec224b2518c2f114613cae2a384c09e4b076c6d04f198d8e1b848e445098a1223d274fd01704ba37526e7d5251b9e09b46d94da59b4a255a108c5fd042139464b1876112c9331603b9119282633126ffc45307fa18dc4a886e1226125662298451065625641f54da19b42274c3b089d49b9b23ec3b088f89b7f11748ae4da18ece1db44f24d558abe4572662c6e1198125464a8875912993306660875f0ede279a660c9a30eb2267a655c70313421d844cf47038ede1da44f241b38ede274a03bc1b30e0601dc06b4ca984ba40ba0d9c3fb03663c0a651c25d007a0a549494ca188d216b25dec337024506ce7868ca92b5600f40d9807700fe11749c08bbd27fa09dcacd93c70b02213c8b19233105e12549bf84090272169478981b308a20ffc1fe852f290e33025dec943269e021c46348ff935e13444d34387919e13744d741b38e0636440d98451005a0e1c47f849528c223fcad795aa91ff2ef4ad543879d3e095cad593af0f6220c4a1688ff027656ac6508f132b720e1c12b95ab275e48cc42781b308a2328c1cf85290abe545c7864ca388a214bc391805a99431c0c03b850702d256bc4784387ab5606cc12b845107fe0ff41fd83871942328c735908108c632ac844870f22be157c0834cab87f60e1c735908111fe095cad593af24664e621c3c8ff04ae56ac9d787ad21a600f40d98cab21aa4c047928173070e56fc7af4cab91fe095cad593af2466213c0d984531cea501cae08beb1cf90e1e2288386991f44c431a4c4ba1a620e4a5d49f58296568a114c2290bd906ce0d98c4a8c771ad410b41b380ee3c3403f8ee904ae114c1ff83f9005211240568ca9036630c47cd803d275e1ec441884090b4a570492f950b1f6d06ce7868ca9015a01dc381807f1dd2095c1fd8147014248cc42783ed07a223ac06b8c8f2b82199431d89f5017e24140d99517195642520d9c1b3131e021c46649f587a227d2647c3f91e1a32a403b87031dd2051c64783ed07a223ac03f86650cd641dc655907493eb255c15889f5123d32ae0148449050e49a40b84ca98e063642625c70300ee034a381c7031e192f660548bd192fe23ac106835b1e5625aa5d7c6271331262e35d82e691ff01dc7594319863224fc1ac896a86330d4c1a88936843b0d8449a8917126e23fc10e941327e2253418c88c68d7b1af449d837313151af61ac835d129d0c6635e8319038e4f8445548bb933e233426a89928e07199431d866b00ee01fc229845107fe0fe401484490e063e6c83b907529c22f4477483ed04da0f4449f8c4b131d1c0e332863b0cd601dc03f845308a20ffc014844907f61c0c7d2909329c22f4477483ed175e09b41e88bd9205e497c89480a903c216944d088eb06ea43f2381c66b0cca1c0c5e888bb2175327e15a893e97a301dc03f86650c7653841f68ee9179e0f444c7845308a20ffc0148449179a40345e88c4b97b202a492f91290be208347fc90cc97a3114c31b893f0bfe0ad448f4bcd88a6172c5e64bcf993e3f0a381c45d00ee1c0c5e88bcf17b213b47db4bd980ee01fc332863b29c20fb4774845308a2112401683d1131e02a4475813d02963d6c85a8135255e3fe431a85f121992f3e22e866b0cca01dc2298449179d2f46381845d0cca18ec335807700fe114c2248baf179f3f0402d90bb21663a149958bb1a82221325d7c07708a6538431b8ee907da1694136893f07a253947c147038cca18ec335807700fe))) (q (q (ReplayFast.packedGroup 6 0x87c313866324c1083626a88cc83934a7c5b7414f8e06072403b814f0ece265a0a7c1c90e06053c4a882d5134625cc4c981d91322133c46641c983b6053c16a845107fa11241fd81c905fe0bdc1e083bf07762c1c1ed89d7131a24442ac86af099225ec4e5835d181507260a7820d0eae01dc10884530c7207246d842118ece2522106c14f06560fa41c9837d00ee0b54106834f035a072c87086d70cf648142998767130a1b7429f420d8ece275a0e4d29f0421053e03b81c90ec60b54381837b1346265c0a791130a8e264c26a81d91199053e03b81c90ec61c0c1bd8997039a1c0c1bd807703921d8c4cb81ad03aa1c0c482897f0dba0fe4475820d067e047440c87d7029e141c28784a713210dee792807683a3076c0e988f483930b54381899f13ce0f040e4831f07d20e3c47c802d08a20dec09a898903b6072c4e9852d121a143488f41c992ee1c0c4cf81c906ea07420e4c703133e25dc0ed87ef03920c4446d41d183a623e20e4c9d30e06267c16a89e708a200b40e481d1121a04c447c852d0a1a2db488f898896db0f0489047ef8e06267c16a89e7078211440168801102e1fbc46d81c903a2243409888f928ae44844c447ef8e06267c0ed89d308a20fe40e9852d09b22db216ac07705aa1fba6e6c94d055624b26d2c4db11b92c1e229845106020eec91d488187f20ff443f47ef8eb21d544f242d580ee2c1c6d2895111024a7c6e689790d4e1fbc16a89b09b9b1d5403b42d58c0217d416a48818eaa26fa16ac0770eaa276c4bc892f13c20c3c0fc86411102221c40182d49b4b1d543ae89d4960f1c0c03b875513411c0e03b8703160e26c43008da1857224ba4a8c3f907fa2542662c3fb1df6006caaa93f71e1e016c7688ebf15ca385a655c3f907fa1aec2564b6d894e26f2518cb6d1461323e779866b1dd931b65b6899697b30bb4a254bd187f20ff4255454d88a200b409a854d02612f3635983f907fa12925b7ccab00ed2db63b9875f13ad0846017801b042208620d9c77303652c1e3b480769523136c4664a318eba268a4b9c3fd07f63caa4afc6b90bb125561ff83f90bb217f4a3f49518d5a12aa4a5c1db0a5918ee017801b0d6218ea49fc9490eda253249ac4530892249e1de94f89233189c4a5423f847e01dc1fc86691de524064a7876112991d5e00d87568a9b1534889486f95223bca3b5cb971b051a9635984aa8b3b0ef490e92148a7f242c47a898522ae235211fc59d08a608fc31a85c72af6114c11f86350b8e167403b83fd0d4a240429f886f226114fe3b5853e9203188c1fc8ffa90df114c1fc844906020c1462a90cf19160a8c14b8e508ed7114c31c837d00ee368422886f307821d360ed83ee8d4b114c31c859d00ee0fe422482f505da472429f8393050a0f7c8ea91331b9914fe03b95851b4108fe2ce823f046601dc1fc801b0d4a246429f874d05ea0bb438f8dff07da373c3abc1d301551d362ce823f00ee0ad4158894d126a1db490a81db129114fe22986a50c6e08fc11989190b3a006c0118449065617bc2fd82b505621d3449a899d0a7e438404587568e9b167419586c5047e01dc1fc82b50562198c49a8c890e3e14fa352c59d284616741ca8a31047e08cc319862300ee0ffc22483fb0c0a1d342f69313077a14fcabc830b0ed61a944ee875913b11a960fc86a50b72220c3cf82d48ed725dc3ac897a8e9b08fc11986330b3a0ffc1fd83c1218655e439782b107f2257c4a981f91d7116763b5823f046601dc1fc859d10de1d3466086c719560ac4331871f0c66255c9098c888e9b1b142ce862307f21d343b5807708a62402437c76b193e08fa2cec76b047e08cc1fc859d127e2464437826d04b63f1a48cc02f003651622cec59d050e24644a88453041e18d248cc9510ed608fc311807707fe0fec31989990562198c493895703de16e443d88851102266c861891892a308fc119872f050e16763b5823f00ee114c14182b112ae02a4493896b0b3a240648086348b3b11441fc802d0c661964957899912fe07e42ce492780ee114c1ff802908920b14a098cab198218cc66286c724bd246694f8cc083ef2c1c0fa81f712e50b9618f82e49203263c2fd8caa8ed70ae411f475787f21d5c38f8b6f046e30ea1a2c34507f22f9a3adc4cd13811d5e5b6823718711cbe017801b0b96085a1a2c3f920ea3b6a11fc72f047e1b143ab83f921c64a7c176832f0e3e246c1a2891d06a23b6a11fc7570e5e08fc311807708a60ffc1fd875b0ed6430c31b86050cb2561c3b789d913be26244bb8597061a0d443528fa48ed701dc4938cc08eb7249c03b8cc10e5e188c1fc83fd0d8e1b847fd91308eaf249c48f872f00ee1d5c4808cc08eaf249c397891f047e01dc1e593650eae24044cf475787f20ff43b689970a8e264c26689910ea71acc971472f924e01dc4a8892700ee247c3b4892e847f249c11f891f056624621a2c6c508a60ffc01484490dce4974a82423f924e01dc11f834512ae1d4c3978da48ea701dc3af89670d8e114c224871f05ee0a9c32a876f0bee258a1a2c23f124e01dc22983f908920d143a98cc10d8a1c7c32b8c53052e32223a9c62307f21b1c3a6cffb0e3d0d16493807707f2008c22490770e5e0d1406187530eae27943b8875b13aa1d344f4475780ee1dac3b287570e9a279a3a9c0771342) (ReplayFast.packedGroup 6 0xeda112c1c7035e26a43ae807706a61e0c112435380360e5c1ca871907c60cbe05591ec86370ffc1fd863f0c8223044d64225ab2a0e1a105c7791e3201dc354876d135d071e0e389b1029e082c1fe83fb044a1cf426042259362053c105831b12b61df41fd83ff21860f0415182250c110c6e4d8814f04161df40d789a9070e082c1e0831b05622482196cff91301071e4d8814f04161df40d781c68637114c04281d72386035406b805b06270a1431c420b835e114422480f70aa6269c10589ad136626a429a84530892194432090a109a6160446781d71f75082e4d989a901ee269c29a84510892154c4d88453038e17bc4d586350c4e427c2698581119e075c7dc41c791fe26a20d7c1c7065e26bc0d7820b062e0c6c189898f119e25b4440918b134a03cc26689a6841726bc4d9875900ee082c4c781db0f0a0c9c4d886970db61b3c45288a722a6217c574895b077a0f9c1a786fd0c56250c1c6837d1219082e4d789b30eb201dc1ff83fd079e1e2c34c88a5114e2214401820b069e0b4c4c082c70dce0cb44b686b50d260c0443c432d85a62604373834f1366114c017801b00461124016836706ca23b44a185250cb210fc32b895b135608a432389ac85a70d441a9896d2b0e250a105c2b71286561c4b6869b05a506be0e3832f135e19bc3a887770efe26c44c78697062e1b3c4558829041600bc00d8023005a07540e688ed120e0dbc0d7420b8ebe071c19789af0cde1dfc4c7875504160adc4a1420b84160cb23afc32f135e071c337877f131e1d7c4d28755065e26bc0e3866f0eee26c434b877f131e0c5c3a886cf114e217c1ff83fd0d6e443c4c086dd06ae1bf415b86231286268c486475f919e136c4d7475587fe0fec30190c30566256a337c0770ede263c0ed832722290cbe19789b30ef6053c5b789b0865f071c197866f13621e04871466f838e17dc4d686410abe053c3aa86db0bfa1e1c4d5898f0c4e1a741d7936d117a22fc42c885f112a42fc37e86fb0cde00fc1b781b6838f24840e389af0ebe26c40a7878718d91d7e0e389af12421e0403b8b6f13661d7c4c781db06564854158895a838f1b340e3860a98db0ae44c741c7838e01dc0a7876f0eb226c44c789b30d62076c1e08f1905da0fba0e3c9210d9a1d44605898f0f0a1dfc4d889b30d2e071c36d88a5114e454c42f8ae912b60ef44d88c6d0dfa188c02d86090542179c1524c6d9362076c229802f0036008c016834f2b263194045831f01aa035c4b6805b06ea18e405488ec98170ae449046998d9e1a643a989a498130fe41fe86b725c92dde26684db2b752dbe3548f1905da502a5b6c2c516af1ad43494b178cd63b7a49dc36512752c1e17a948095671b84354921e951f03dc5e688d292a7264c2658990928f0ffc1fd83b70842254c31f8641118225d247ac94d128a13344a341b38366265c3b6899e8eb723d463644d7919656dca0684d70eb528c654488f093bb0bd418083e68ea70fe41fe875292c30fe41fe85270959190e3228642921f14cc29c8535121e25844e449b58c4e26fa4d1c20f12bd26664c681f90c4e25e24c6c627125d262649b81a91299257e1ff83f912bd26161ff83fd058a55224b5c6c50d8e1e2a4a7c9d911ae13544e148d585320a5c726422987fe0fec11448cbab6e232c26d84d913a5232e46a88cb11b5234e4b588d3129e23424b5c96b129e134c4db496b938213644da496381ee25564b18955138213744e3496391aa236c26888d281ef11441fe844907f613048d480f70ab125861fe83fb01ee13224acc3fd07f61302350c6a10d2e25da4aac4d509a6274a4a7c4cf09962352381c703029e268216ac14f05aa27a248cc6291232253a314c62b0c52276a49ac3ff07f21a5434e86970bb22762486c14f0ea226bc4c0896d06ba318229bc5371395190e32189e2920b19044b0437b85f60dea480c3c1160d23d62af8a308d571aac4aa48cb89ae56d22ddc61b0b75212e12d92ca9033058ca0b48018b0a507a3f7c3f510951f5eab992e686db0db458b47638ebe2d5a109c46504251b5e01e84088b83170493b43398ba20ce2357c78516ed01a614e80688d070f04465414f8dea053a29fc0951b611436456954a87d711a4604426584ca52aa1bdc2f324910cfe12394dc821b10d40864003827e000a187c58515650af6362868285570df409a87c88477021c21b421f9b9a258a0fac19d0b25053e03b876100ee0aac0a7830f1ca1072602d80d4829f0aac0e4807705aa0af41e086c7029e08fc1f683ef05da07d403980d701aa538402d41f58556072403b82d5057a0f040a783ef063e25dc35083fb07fe430c4ef83271eb6087c19488db06160fb41a7914d005a08ec0fa8901280a0df447c89890dba0c444008817067e243405f8a8e861f0aac0e4807705aa0af41e0814f07de0c9c1588f5a857b1d844f342ab83920cac362814f05aa0ffc1fd82ab12b20fac17b82fd07820eec49a91c9253e25ec4c685ed0d2a1aac1ae89b30c020af2155c1c90656053c16a845308920d3c15586010bea17ec94f86d70d2a19ec15e83c128ba485432a41f783ee24a448d81fb122d0af649889e313ba25ec313830f03f20af2155c2d513660724195814f24010846491895d055625120e4cb6f0e0607244b586a100ee263c30085fb0bea247c4cc899b03f2)) (q (ReplayFast.packedGroup 6 0x7dc38a807f1881042605d871f07f20fec0d981c703ea1b9c79488f111ce23ac46186a706ce0c34abe88090f3a1cbc0398109099e23842a488f283eb02ec0e381f5036600a4210853700ee112466086690cc63c2478585f5219914de3848707068e3c12210c1c703ea19b433580770e121c1438383c79d363b940a28f0e838f071c1c4d55317d90bf63358bec838f06cc014832f038e330403b42af93222a444cf427f805e006c10b831903ee3ada0e3c389036600a422983ff07fa112413f90cf2392534c38a86b30e26071c02d811988a611241fd8119180e436a13fc32f071202ec1ff83f907fa0fec13f8303060a0bf48e494d30e2a1ac4389843703ea00a405d802d00b60abc0d1c1a30c8a163a157c089019615345449409072909fe19781b301760ffc1fc83fd07f617b413f85890b16130421b8bcd0a9a022406486b123920c0415482ae84ff0fec05d83f9086e0ffc1fd85ed065e0fe41e386b108421c6413f85d8884302ec35891c90a6e1b2c0448751065e0e240d984210c66156c3ac8edf18ee19747724421803602ac18c947f18a22e442108263186d0f1e2a680ba871307d41c483c700ed15361fc83fb086e022430243c7858e0ffc1fe834d06960c0438a438980520b1c19781b3198107d6228802d026a07d41c492ae872b238c15888e483eb11440168131039a07d400d80ab08a200b48f68719255d07d600d80ab08a200b409881cd03ea034a197c6c50d5247220d9c1db0f0a087c0d9832f0e461652197c1db0f0a0fb210fc39507d906ce0ed801b065d00a600d80290c7606cc10f81db0d5e0cba10fc1b321961ddc31d80290d8e1b8418d802d043e0d3c18c872b2192149455b421f83661ddc370863b0d8e0c6c10f86670a9a0f1a333c1b30eee06ba10fc1b30eee01dc0148ee50cce3b7a0d9c63b00521b1c370831b017600bc00d81b3011217fc10c821f00b62d7c06a8cad0156054c3ab92f303520c6618c897f127625a210fc0bb0366022431d80290417006c02d8b5f01aa057c05541b396de082c10f80770c761b1c370831b005251fc00d81b3127e0e5c0558db0843f0d3c31d86c70dc20c6c014947f0e1e07dc1ff83fd0ea21dd438a8989186655a2105c20b0d6618ec1fd83ff0052565c36386e1063651fc38786052186087a105c63b07f60ffc01495970d8e1b8418d947f0e1e18148618f190e4e55a43bc820a8e1f0ffc1fc94c8878f0f1c1d0463b80521d540548b5f0eaa00a438786e12b1618ec3ba87770eba02ea3aac70f0c761dd43bb80bb07f20fec3aa86b3086e1d7604388ca8eb30d9c473835512d10d9e1b3835111d1071e4b78983038e26423aac77700521b8422883f907fa1cb4255852a8e1f18ec3ba87770d8e02ec1ff83f907fa0fec38a871b086e021c527949f11a226f426e89b68c7700a437084510c761aa4acb8f190e4a0e7c5ec463b80ee00a437080bb0e9a021c0448755072a0e7c0d990cb0e1e1c942ca863b01960a2a387c6c707fe0ff438782f717da4d94a0c807e8eab1b84393863b051100a605d83f907f600a404484368e9b02ec397c3fb07f210da38fc3f907f608ea014c62300524a5408e40298d8e188c01480a529a619b403b40298d8e1cbc22983ff0052112438f8bed24bd1c7e36386e1063607dc01684510e9a23dc5f68f052392534c38f83470d5201dc098854d0366072c1f6474d8d8e1144016839f01524c240b781710386074c559813703660b1ca6980768e5f1b1c370831b0e5e188c36f94d300ee19b475e46df814a3102367c45108921cec2a9469b9b4226822ddc5cb0b751a660ac955486ff0df41bf421f89ae087a34bc2b9193d19d647182b911d519be18082f729a5191e17b89008c8b11441fe844907f645ba2adcf5f133d0abe157855b125a1334492455b85620ae44ab42af92462644157895c8a730bc417e8c648a6f0fe49b54225844a279221fc4510a5e279447c89bd0f92143c6624421929a318449b427f80b647b406a93f704fe091c1ce947e876f06cc3c78076875f0e1c4eb853712210e1e1c3890b0a6a24221c3c5390a7a27021bfc37f01550dbe4968c6112350d96228844901ee154a114c60b0452180a1a9c98d12510cb63a6870286370ffc1fe8b6c862f02149fa42d387f20ff48e542258c562532105cfc5245106d634b831714d61b3a0d7c1d5284104763588f18817704744c781af1352114c224877300ee02ec3c689b30f1e0ebc15c82b3056e24844ad89430bee0c6c32c95870ca226044b6855b0dbe0b4c1868907084206d441240bb8176082c08e81af1352263c3b980770f2222b422983ff07fa0ae4159892112b617f41e5863500b6348439c86930d5a56f44d2420b823a06bc4d4898f0ee601dc3c889b108a60ae449085fd135618d43139568817702ec08e898f035e26a43b98077115a0ffc1fe8f1929a61c5435a896d065a071e1a881a9962e3b9205dc1af135204744c7877300ee1dd44d783ff07f20fec16282c70d0225b44c082b3056e0d444ad8943218606a40f780bb0c0504760d789a9005e006c011802d038e08941e0877900ee082c16382ed13020fbc1f4866d0396074c51d8c0f120e04744764225838e26cc0d789a90eba01dc3c189af08a61124112895b0cae191415882ad1242250c1149587135a25b411092eb114a22148a985df0cea) (q (ReplayFast.packedGroup 6 0xf8415e8dbd1b6207dc4a689490112092c26e811703450af61fc801b276e129a0e3c3fb2b26071c89f8954855f0e4c9ea42ab97a204d2147c951026909fe09681350052114c228802f003611244ea827f13ca0cac05d87f90bea18043be822513c224bc07b89e90aa619442fd8979042e243c32089db03f2401a13fc029025a27541fe83fb051e27249e6827e851f04b401484d113a909fe26e88dc84770ff41fd855109810896228911d0a5a32aa10ecff1124904b609a8881005204d498f80bb07f20fec21b80890e3e08740a786a10ea21dfc096897b1192246c4bb86db28561354452897122a62ee44a383b9120504b60148135263e02ec10e814f0efe04b40a787510d421c7c11289e711b61b6c188879f116e1bf437f86270a0e0b4c4ec4225829e1d441fc871f07fa4bac453885f0956129c35b85070b0a2564338894e825b00a409a931f01760fec10e871f03b60d3c1ba8373038e44fc096802908a623e44a68c09015218d48f6412d87f2129c291812d118508761fc83fb0e3e4c7c1fe89e511ba13544e489730982550416a42119392279426a88dc841b0e4caa841e7936a26e20d4c62711ad04d60d481350052083c10681e7029d083e38f80ba835300a409a877d029e26fc19583c1065a43840d4420d841a27920fdc31f05bd079e3bf88ca83a307444df88fb0a1627520e8ca410a1223c20d4c8dd09b2275209ac1a900520b543c380bb0e3e076c0fd813523da079c10780a903a1083e38f82d50f0e083a0f3c02905aa06a43c380bb03f6076c0e4808900b647b409a871f03ce0ef40e880a90422547c0b28539054108464a282b51245079e0d480bb03f6076c0e4808923da04d40f380a90729079e01481a9017607ec0ed81c90112016c8f681e72a3e08420f3c01b01560b5422984490cae55a438f878703b60ffc1fe83fb0b0a05940ad8f270982277429c8ee50bda15340f383bb12021af42e786b912f208744b441e7805a008c07d8ac703ce1af4464896f099e25c2107c225041a18ac4a284db118d08366d289be826b114401481390a5e07ec0d481db003647b4055858f026a0e3417f83bf0c8904d601481a9017607ec0ed81c9011247b422881390a5e006c0178135042e4fdc2e785f10c8e0834782820b8cd63c3a09ac1a900520b543c380bb03b6114409c852f03f6072400d91ed015602241058135126a26fc24f8cc48417006c0ed91b923d904d60d4802905aa1e1c09c81db0ea21144016834f06fa0dbc09a843f28563184453897b12f225bc42f936e83f706a401482d50f0e02ec38f81db08a6114400d8449005a18d431c85c70be2191c328874d041614bc0e881fb041a5554155420d8352076c014858f08a6112432883e70a72360417980c50c8a51c40b9820d0c862594287895c841b38749978f0a8417172c1c9958e83f700a422881390a5e3c140f2c6651e2106a605d871f0351074647c88c309b623c20d4c02908a214a40d488ca838f0bcc8f841a980520b5439781a90da200a419586c508a6114432383e7038e47b40e886f323920bf4ab441d180360dfa0e3c4530bf618d20d4c2d508a200b406583e303a6072c0988a89146256040e841a39192231c0fd88d682330ff41fd84d72b6e232c4e984cb279a271a084c953132d01de2fd80ba805300a408481c702321d6c03b4119821200a405d872f010e046438b8a8e823302ec0148109038e0edc39780890346006c2fd94df065e1c1c08c41a3821200a40e383b703ea07940d1941303520a3c18c41f5858e1b9c19741e5838e04244568029076e068c05d83ff005e006c1fe839f073a1c6438a86ab04320bdc17c956900b6082c1508089245207dc61941c783460e5c0e983ed13ba079433781c729a507960d181d3072e0fb43c18109005202ec0e4808712c5071e17683e6836750cc81941af80b2566469341a382120fe41fe81a30d4a3a3a0d1c0bb07f20fec11d810900522a3a096c4d511e504660438a8e821300a405d845107fe0fe401683fb02120b1435a875327ca04b41cd81af03660b8c17382f505e2083ca69831b0dce1c1c09a81a300b610dc2a680cb0bda046451841a3805a06cc08493e5025a0e6c35a82e305ea0c6c37381af0e0e0b14a6982ef05e600a402d81a2836704249f2812d0a4a0e620d7c10927ca04b41cd948100ee04249f28029063e3302096c0bb00520424096802d0e3e006c3a9839101561ad42288cc100ee06bc17182f506361b9c383813514622a2446184db11f106be0848753072200a40d78cc100ee0b141ff83fd0e2a1b2c15b88f4835f042405d871f0ea60e4435a88cd132206bc93a84db133d06be38f83910d6a0b141ff83fd07f61e044cf820d13261b2c8d4871505e60b8a096c1090d6a02ec38f8961035e1e143c082af035e1e140848525073a02ec1fc83fb025a0af421b808900b600bc162801b0366085460d82a5056e48a20d9c39d2a6104b61628b0729a5042605d83f907f610dc084852503aa02ec014845107fe112401683fb01122f342ca858f0f0a1e040d9816b02e24c24a3f812d018a04dc8c88645058e534c181870f0c0a17b408c89910572248a096c0bb0112042429281d507f216540d9930928fe1e1409c855f0dea0ffc09683191dbe01fc13f85a50d6217640f28c7329a506ce1ff83fd073e1c64a3f870f267e) (ReplayFast.packedGroup 6 0x47604480b10bb600a41fc8ef31dda04741fd802907f23bac22e8453047e2f945f394d30c6a172c75c84510a5e3bbc0e8855f0902213486981b519ee0894a8a915d1b0508961fd802907f23bac0628ecb244a38420dac3fb00520fe4775845d08a22f9411f8be729a614bc77781d10abe12040d1c1b510a1047603b83f907fa12ac35b854c823312ac22986b30d6e18d2044c1a300ee17fc0d185db0052114c1fc844901120464014823f07f20ff41fd811d0ef20bec63c865f2352322439e8c810966089208cc651044d02260d186230162176c03b8029047e114c22883ff07f2112404485d912be19e434086b7044e194432a873d02321c7c3bf8973066608ec130826b0b1e034c29780a90d2e245a135c029047e11441fc802d0196162c0e681d502621dac33a42618e5e01da11dc023005a4b5c05f80fa8113068c03b8029047e114c1fc84490112089c8678c1a8453293c08c41a38bb6068a0dad159189d068e2a680768163095c05881b5034618a410ec3f900523bca0d1c0b104ae06d4014823f07fe0fe41fe81a3190a321c38a8a6f1dc9068e12b802907f200bc00d827504be09c410e94af0432068c807421d805208fc1ff83f907fa30e47ea8c3b0e2906d622986368347095c014823f07fe0fe400d83fd0e2a0e7464380ab172a09ac62a40b1856a095c03b845307fe006c058821d03461a0491085ff2691068e03b85ff016200a411f8751125a068c0da895f06dd06d610e892f0c56068c772802907f2321c12b823f0ea2006ca3f89850db206d448f838f015621ba0d1c02907f20874497862b190e01dc11f83ff07fa0dcc1b0891b123a1ae44af910f1836068c498421d84ae176c03b8029047e114c1ff83f900360ff4224870f0bfe4d2408e86511262190464590730e2a412c1349020816301dc2ff845304ae18e4108801b01624d2410e40b18bb600a411f845307f2112408e94d30ca202c4498421d80520fe461c826118a508460148344841f00a41fc8eec83ef073c29641a9aaa20c620a7c643120a259a03bc077134a053c03b89a52b7a00a411f8787131e06a42fe8c0a835300a411f878113621dec3c3898f08a618d44d58627035217dc60541a9936600a422983f9089226b432881a38c8241ca0a7cb77135d04d60bf93a0822f00a411f83f907fa1acc2568707239101de1fe83f900ee12aa084c1a911b901de35b86ad00ed02ee82b84b320dd02c63208c8a811300a41fc808880ef01dcad986030d9200a411f83f91356189c4d886b30e0e4724044d55318f901dead98029047e114c92583f907fa0fec82b8229061e1304a6c906e805300a43a68089017500a608b80b107f60ff401493cd03ee042415c823a8053045c014870301621e340d181350da2114c03b863512d60ff41fd956923921cec26081f711a504b62b18c9c816308440d18029022e1c0c09a86d10d9a114c03b863507f20ff422483fb0abe1dec0968495094a16142c580bb00b617d43288349029e1204427884d10a220bc8698847080e137c00080b11cd212cc73f414f87f6053a096c20f0052045c38181350ef608ec2298077089204b446788dd11be235c46885f50db61a7c24b8651043a2362096c117047604b4267828e847708441fd88fd0476152449281f7124602ec38f84cf118908ee014892f00ee24a434e821111fa045c48f8703026a1b443a883ff07f20ff405d878d0bea443c11d892b123a24943608597057e1b741ab8d95116a205424182ae842300a408b8703026a1b441fc83fd04220aac157c4ab12450aae1088029022e1c0c09a86d107f20ff4255812c84ff1cec8d482fb23910846108827f051f00a408b8703026a1dec2af81a308a601dc31a83fd07f6126c14784c10b0a016c84290991cf2453ca8b428f893a125c24d81a3026a01dc01481170e061d444e489c313961afc36d80bb0df617d445a89c50c820ba213fc211092a068c01481170e0604d4368845300ee18d44b5845107fa0fec3c68529093632bc8e4873b098208964c982b91249084624d8483092a05cc0d18029022e1c0c09a86d108a601dc31a896b089208443bd80bb0bea1c7c328956923921b64267849d118a236446f88d7043b19045fd8860842312c40d1802908a601dc31a845108920fec2948555210a12cc85541f78052045c38181350da22f420d1c1a303ee01dc08b8bae83ef0ae403b802906a5068e01481170d3504d603b8029022e1c0c05d87910f161c7c4b9894f0346189c03b86050bb602ec01481170e061e443c589730e3e157c09a81f70422545c427882f228e101a108c0bb0052045c38187910f1625cc38f845300ee18d402d8e71228e481c9c541f7826a01dc30285db0052045c38187910abe114c31a80011e12071e22e951726460b4209ac0bb0052045c38187910f1625cc38f855f08a601dc31a83fb20fa016c73484632776213c426882f21a604d48a3840700020acc05941a38052045c381878b01761e444b9871f0421053e7d5909f20fa4bec738407780ee00a408b870301761c7c2ff85fb0f2225cc09a82b9043a24b209ac117117501de01481170e0601dc3c5412d8572264208bc029025a04d422883f9022e14b4253411788a600a409a82ab0d6e18d4096822504fe053c05d828f0f120f0424a813911420abc48c801b005e0abc10c81d3038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102410685a50cda185c9258dae83a3079c75480ef012a313c3d0883928c6176c8ac88510f4620bc3f48237006e117433284810cda08040e88f9b0c2e2aac92582570b4a07fc7ba42018036157c20484070b4a53cc24a953f1f8638f430b847b191a43320f3cea901de079c100807f0cca19b410e85d5247222e425082250c2e431c925863518624992112cc2f291a3f0a10ec2250e2e3dc2100c623043a080422e807f0b9619b4114861721ee492c12b8daf1f3630c4756927f1c7908a6336866503a236b47e180b127fa355210ec0551ec6368c9c693fd0f5a48d489e87a52115079e077821d03cd08960da8617148d08767508bd70fad079e332866d179e1c5c0f382831801079e0f3807f18323d8c7b786170c6a16942de8409023a50d471640ef81de08463358eae841f19ac3328fbe81df3aa4077820f042200d46bd421188ba35ec9fe93ac841f36ac01a93fd2a75083693786651b59080601a80391b4d07e611a93fa81df3aa40fa820101de185c04a933d0b92291c14293d703f2006c7bd8c4f28661e8471b883908f6518ca1c937b0bb63ec410791fe81df08040fa80ef1d4108060fa8ea9040207e4106420f8e7a4332106c03708ba2f7c7c9420188ba20347b494451ec507e622e81f7a876313a0fac6651d61079e01c8ea683a319947cc41b58cca3dba0d4c6651f69053e994944e823b006c30b847b012e55ac92f41198c5a55c4100411785364a648b941098aea126c419931481ef1c1492640ef85064cf205dc2c105861e4a058c7172a12095c0838a7b08aa4f6204ec09d152e0ac4550409d85720acc54a40898d6e485a03bc7af1b0d00be5988b2f09a22cb2016d3d9081100a63ba82a68047006c8f5859f0e95006e016801b0d2a01dc04485fb07f20ff4255801b0046276c35189be8047006c34f869d1371006e0448077005208fc22983f907fa11241fd802d00361dec2fd85f50c6a194401785330982008c82b90730966271432089ca804700bc014823f0112006c229877b089201dc1fc83fb0bea194401184b320b21974828402f805208fc044801b08a61dec224807707f217d432886d107fa027401784a50b0a41c432e905e805f00bc04480770bf600b438f809d0212133c0f3409d805e12c4014823f0112006c229877b089201dc1fc83fb0bea194401685fb0c6a157c228905720de41cc83084670aba053c3218481017e21345168e5c805f00a411f80890036114c3bd844900ee0fe41fd85f50ca200b42fd86350e5e157c011905720de41cc83084670b0a162408e848120d23e5c6ee884f109a0524919883908360272011c029047e022400d84530ef6112403b83f907f617d432886d1005a1b1422883fd004600bc2a484c12352467c2c482fb0606472437994cb029e030c82c8f991cbe418c835914f285d00be04480770bf600b40d4401b817600b40448077005208fc22983f90bf61b4431a80f701de006c017811920de06a401680b107f20ff4265887f136a045a08cc453011201dc01685fb0c6a00a422883f907f6046425990570162134c2b0856d0212414c0fb8f8e823300a411f80890da21b1403b85fb01ee03bc00d91c90db217d40168751139227044e189c50ac2189c2cb86fb0b6a208c45a401b817600a41fc801b07f60b1463c94df190230e4259811881df03dc04486c5005208fc22883f923b21b3c8e480ef191103de04486c5005208fc1fe83fb098209fc07b40bb8112180403b402f805a02243628077005208fc22983f9005e006c1fd85fb0da218d410b91c90d9e02ec7f18fdd1fc212cc0d4c9c90c4e270a05dc029047e022436286d123921b3c03b85fb07f20ff408c84ab017504664b889c303f2249205dc453005a18d401483f907f6045c4cc80ba822f273426589b881df00b404480770052114c1fc85fb0c6a197c642402d811201dc014823f08a60fe422487750f020d9407b85f50ca200b417b82f9191232040a783af017e0aa2016c08900ee17d43008029047e1e043ba80f706ca07d43c186c508a20ffc1fc83fd005a0cbc38a81170e0e234c08c814f01de0ebc09b90671e8e3b8c0a2867515a2073c0d44119805208fc04484530eea112403b85f50ca21e0407b836507f20fec83590592b6241c2058c9d50c4e2732044c07708a606d408c80890be218d2044c119016200a411f8791011201dc38f88d913be02c408c8029047e1e2c4b984d51389046605881b50112084408c899b03a20b14163897506a2261a0e8c089023207444e781b5005208fc388845107f21124a698f190d96463c4f189c50a6a320a0e8c0890232277c0da8029047e188c1fc87531ff626eca6986cb099a271208cc1b5005208fc31183f90d923feca6940b1836a00a411f81190f0a1c5c0e886c901610746014823f02321de404489e3036a1c6438b878503a202c605894d283a300a422883f908921b2c8c789dd1906072c1c3411980ee1c7c0da83f907fa04640da84530c6a022403b85f113be236426d89ba836b083c335821c823b0fe41fd802920ae08fc22980cb018a3e5c72e92fb0cca41bc1f5907281630fe41144089811204740588029047e114c1fc83fd07f62f945f38eeb29a621c431a80a90b96360ca8a81b50abe36fc77641b588a618d42e38029047e11441fc83fd0f22074c390820c811300a41fc80891de5) (ReplayFast.packedGroup 6 0x348a1cfc66520d50e6e6b4805918ba504423b8dba87330e6428a84e709d6080c23b900b1c4d0e660a58e20872f185c22e884d21a6385c02c8c5d28224f9c23b903a872b526ca0843938b4a100caa18634871f176c97a438d827a47121c3cc3d19e50dfe61e8cca8123024498d437d8cca356a1b9c66520010dbe6dc90eb19a500b60168ea886cf1c8c31a43658ad245721b0c47708ba43b48ae87ad0abe31ba1abc1730522196a0d8c30f081d006e00d81b0840b006c1024353803652d21a2c01b23310cbe00d851a8447006c11140f9803603e2196c01b27510c6e00d842281e3006c07843198036330a188c01b25610bf600d854485ab006c49942d380362fca163c01b22210b0e00d9280857f006c32742bd80364a2213fc01b230109e600d937a8477006c9b14239803630aa114c01b21dd080e00d845881df006c1014031803600c2016c66b005a03bc67792f71d5d089639e858e805b19ac016421180fe4b5453f420189fe5474a5441bd8e46079a080cc471f6d00b6757802d037a04043918ea703cf11740f38257227a457c53d84950abe54f20f3d523109e545c2af95088203040475341e385023002080c20103c500b6016810103ce3e5c7c2801b1b4e19947cc82111c660894791814d01323e4c499827e844b490c7ba4211984601fc108927f1f2508469fe814d041f0284919884f0449079e080802d037a3abc0f382010c2e01fc9fe866d049e3ab42d2924b1c7a30c493f4201a7fa3ab4100938f1c6d08069c687ad10724ff489e803d08ba4574336847b271e11747db919b0e7a132c8bc90cc83cf078c01e845d0451078e332938f1f6906f60168d7a82033a9c0168d7b1d42040402d939503c638e2080c101112e11741148617037a09e43d88831081216941438636837b01fc60f93fd036a3ab471841019d4a040445041b58036330c22b81e683530a540054117894617349eb402d83520aa406a8041012a00b4a008b5b276e095c08b82fd05a606d4107866b00b23dfc14a92250f761ef487a883d238e4a14306854b1f71045e17e82d30cd63e5c7b68f7f007e1f02016c2a901aa00b408b92f705f9045e15480d5005a2fdc15480d5035200b408b92f7051206d41009465037a10d499294790b9a149c1738adf15f60d7475790f11d4508067b98ae51dc904ae2d39224822f0aa406a802d25ee0b4a016c02d1d51002e19b84ef03024a6c3dd87cd21ea002c095402d855206a406a8117058e00b410841b58cd63db2016cea70c7e00b40f78283155619b45e7402d8036185c04a893308ba06d401f866d005a0a5491282d503c21eec86982c321ea20bc42685a5049a101c240924b092a157c622935518cd00b67be8f831eb200b20dac01b012a24cc11d4117841e080415f8041057a48943dd90f5022e06d414193ff1d12212c7584117a44a1eec41790f504b60a5402c81172a8e3e64306803f081219b42d2924b1f85080615486651c7506a60d4823904010b161749224847307d4586866d1d6506a60d4820184020b143358fa128a6213486992251efd080615482d2837b080475741a9837a06a41638ea900364ac411c84630622513c8bf84808623213486992251d4506a616381a9062219947d1431185d2489415e42e9a1a62134a2942c7855238220dec2a901aa06f497b82a9058e0ba417ec66b1f410ba674482d305d20514275843528f20bb624a82eb8aea47dca2942e99d121174169805909d63b944318f7285a719ac71c42c7a5ee0b12160c61707d507fe37b857b241e4eea0dec2a905820b140de8fa11d120aa471a84631f0e09d40068f76837b3a24275845d058e016416981ff10c60a549128519037a3b92169c66b1efd0b1e22e83f509d638c471c8145088e38ba162c66b1f650b0616082a9058a3e3c1548e3508c63e7c40684ed1ec90b1616282c71d4648943dd90f5052a3a2440682d505a63e1465992a11ec50b4e91287bb105e04b43368faf101a185c31f82d285ab096412d8f60858700fc161412d830204b2169cf6b07d62f3a163c45d1c6620342768e2c858b3a2471b8f891ef60a5412d8337244a1eec87a824d03c220347b442c3a1f610241588b4a8583083c74482a901aa0af497b949d01220b047d18f8f1f0e3e7c425861307e613ac8ca42c183520afc12d8145066e04a471d8295244a06f63dd87cd21ea06f4005c00b04990afe3328f8c857b19947c042af89d2158c28a400d801a5332155c49b0aea48aa154c0ef018a33ba08ec01b0c2e330c23d80951266047422b85e10c6a492c153d08d219904a630984eb066e04a43f7429b8e0e4abc250802b051f47843498811218109fe5b88f9484d700dc02a83f5109a02ec074c84d01d220e4360946284732dc47d841838d9248f2074c08f006e015422e83f5109e213442890d310724564614930128c64e0c03c8221076a03a411c82eb013e1f6444685df0b32203c9c884eb03050986625955e847f4b042ae423b96e23daa112c45d2711087601c8073109e213441788390812518c21b87f2841b13cc9a640ef8cd603bc757420184be32e20ffc25f1d5d079e143935883a355749c140ef80e6035c00d809503a23aa422e81e7189e1e8441c938301de199433681ff0c2e24cc2e4924b196d07fe03f85c9044a4f5a0e8c1e71d52313c3d1882f24de00dc07781d11b4e)) (q (ReplayFast.packedGroup 6 0xfc2038495012a0b5402c845d095a4d542af951727a22132256c581193a05dc74d43af812a016462e80bd075d00ce019802d29ae01fc26c8e0a806700b425684d1007e01fc26c803302b613e470c93c1109e20bc203849526aa14bc2c987171c3500ce01f807f09b2069470c85712782524c427884d0b4a20bc42284d70c2e00cc925859307f20fb48928aa289b305ec02d44d7842638a2269c6172495134604a82d50983016c70d44ad80fe12940bd8e0a894b100420244679c7e30ec08e44539a3a337c5b3811c87fb3b0c16a8ec0875f3f4416a8fce870f01fc0e480d502f7185c08e847b219d05460bd8150838f0ebc67b417b8cba05ec7628ae51dad05ee0168ec5268e4f746814151a9b605a41c381510cca05ec77a92f71a0505ee03983be82a305a41c38665005a05a476281510b021c5c01f9517109e120c41785a5080e492c24a950302b60ff20a8c03f17f600b402c808f015a141c1fa80d500822d6c1fc8581193a545c0e3817702fa05ec427884d10ae1b04241882f21a620e48f1840718524ef424b8221099e133410481c1110e22343ea80dd013e05443c982cf03e21f121fecc9d02ee3a721cbc3ed07f22cba1c3c20b070e0ff41cb86651d050e5e0628d00870f3b0c105c3970416119c1c383fd08a601fc33287171a821164523438788ce0a1438b802d007e4d1424193c70b4a213c4178407092a166c1c3924b2a06056c0628e191c0e56847074387a1ea0e1a24fc5710f95119e0168467093e114a241c03f28ea4f1a233c02d08ce127c2418cf6893f00fc9e3884f105e10242d2953888cf00b42338717268a00dc967863d0cca172483844838b9254e2233c111012a00b403f84f30b0a166c23384a30942035423c849d231e18641614467886e16040818a2488b318bc22c4453818a199497b8e5e88a3199470e43ff8cca340a1fdc49d08f213cc2294397805a01fc2338717072e0fec24180c516ce344c2e4954f27ad0fee1ff83fa872f1c5c03f849f08a20a141cb85c927ae291c99989dd12d5114603f928b0cca114224fd3450059127604a84f308f2080a241ce3f25ee337a233cec50cc23b1a22cd3d72666092e17a830504964cfa22bc0490b9247cca3244538b9251949eb93330a46463a228cc491fca172463a420b8cda068e3328f1e80671c8c1428b5b006654620b4c1690346082c04041698cd6068c1058d7500b637743328e0102d200b46fa8dbd268e335c21a857d1b960a2c6d881e108a211ec0168df50afa117427f819d14fe0a449958af7109e165487a873d049a157419a80f5026d11462c78af682d300b46fa8dbd268e335c6cf8db1027e10d4145816914a5082e335820a875f0314708420b84160ba41d7444984b20a5494387ba85d30ba4223d2251da910fe17493e6875f0ebc0628e1a88430314722441b80b641ca202ce4500b63f8a1fed34700590efe05680d4875f19ac1d743b589fe0fc433e862104050ebe0168d010cd64d1c7614393a6ba313c60687a0871f13b4678437388ee09e41f041a38726068c1b9838f01ae4bdc6c1439989d212cc2a084190e620e562ed90cc871f00b41c7845d2656215c8f1884d21a6213c8d692f70afa01fc1d780c5072a4fa40b983991c224bec912901c8733025430b8477062230d4101941109fa13ec1cc9131247d0ebe22e932b109e46b497b8041012a185c58682852aaa031487b9367027205642e385bd0dea1c341df83e12016326c7a34395a5ee185c0628e5325f60e521c7c095005a15f430b845d2656213c8d6838f0092172499e8a4716c6105414286f509ce13a424a8c951976052c771438f805a1174995885122b23ae46278cf686e7068c30b8393005a0dcc6ec8db925ee334c01b8c4f259e1e846f988390cda11dca31838f1bf10dce1b992f71ddd0dce30b802d076a291c2e4933d0dea4f5c12b828506e600b49a38cfc86ff0a447ed4373805a34647e68fd9020616041e883731e6a0c442c78ffd284a12cc59a90c5145d0dce09e838d038220843f241a3872600b41b981a306fe4bdc016839306e6068c3328dde86ff0dcc22e8d7d268e4cac66c884f21ea0dfa0d1c02d03464bdc1cb845d2656213c87a8ef5187a3b2a1cbc6651fc9068e1cb802d08ba4cac42790f503460e1e1c38d02872f00b422e932b075e01242e48415092a33c422e932b0afa21444239159109a20e4081837da8c601ec27285db04661b34302437386e64bdc1cf437386e6160422e848110a24564627837c872711741fe8397084200b4a03857d08020e4c586841b0b2a129c21b849b16850e4e0169407109a20e4427882f235a15f430b845d2702126c000803f080a144c942839302963b8c1888f2c872f0ff41cb8d888847178455a4397805a4f1c9a28cfd018a0e5a20dc84d21a6213c4178041050a02ac0628159093655fa1fec41b07f910862768d7c8837117427684038cca3b121ffc0c51c150ff601693c7109e43d41b98f11187a3b421fdd34519e1087642891590802015401c927b04390fe61e8922e87c311dc86790f904050efe3368e60877319b477b43b78e2244b21dac6171a763f7c62787a90f421ffc41c94630bb60ed48248b0d0cda41b21dac037046e0f4413682bb0cda0a448368655113a11ec83393b51cb1068e0d19406875f3ae44289159109e43d46278d41187a) (ReplayFast.packedGroup 6 0x48a25dc039286a48949ae84090f7a1a8c8ac883d03f22d3a256d0eb0f461e848ac882f1072214428e935c892f1c5c8a8933a8837188c0528b61267619b4687438f8cda35920e3c09b082e02ec06380bc81d311741c740bd81d202f422e8ce103ee38fa074c1ad01d2106c67b8665038d106e4488cf1007e4894a1887ba81d306b40748fc71a4651040e3c41b038d03a66798eb517ba19940748483aa2e0e4ea1a839288af026c20b80ba887f435c875441b8c2e18fc20d944f277615ec17a843f28663f8221fc61708ee0b04a088fe70f42313a20dc08f109a09ac86992251f8d0fee92990408737339c6278e44863b11dc0f983730e52178497a42f5a03a0fac81141f388ee07ca171c4fd040504a60a28128858b34b467482c51ab50b7602a845d05ba3f4c800843f1c8d0b7622e8c4f22b2214416e943328a640f216ed3891cf5071e02a90211fca397c86b8c4e819f071c06794c6834f11e4aa240cf917250042e8804700fe1f5c14180cf060e0bd4180830527fe115c1fd82e30546069c22693790185071e0e3821181aa016c11386650835071e01693c72802172c141953907f24aa409c885723c616040e0810307fd02ee02b802d0176071c18e839b0422034c2e8843527c61254123805f230a03f4a038851108e15f4a2684e4821b4bdc146810c84230e6c016831d00ae02ec0e3808108ba4cac33582d10b960842168cd7500b63772108c211048e15f416882810106078c9ac8795073a0e142c88d7914920ad452b42d18afa05c46c084a70b1e2e345424211909a20e422e8477042235ac9c0800105a2176c866873d05af19b46bb4211848e4cfc863807f00d2120c140808303c64d6493982dd05ae1c34349821125ae12ecad34483909a20e4123857d08ba05c46c084830bb60b4400086851b05120e23b8605219a202c39e859507ab0fe453c43b58c2e1f3a1cdc0570176071c06b437d88f6025c30b9239148e49f424a86f529790d9e9128dc6863b015c05d81c71b1107c693e91cd148d071e335802d03e2071c406845d26562134869844683e713f430f820283e307c44068e1a83e300b40e381f1101a2fdc68085d127ae12542be845d2656213c8d6851310ae478c40693f91dca56440ac8e9a83e3071c016845d2656213c8d6857d0412185c18c82832552139c09c935f0a29071e4068f0e833f2da4a9940bd9122337205dc0bb0179033e5fb80d4817b02f40168665280e21348698e1d244a3b5a05ec02d0cca39ec05e903c8177015c05d80cf033e015c05d80cf03e610040f88665038d08866fd92f719a9071e70081c719b107c601681f100ae02ec0678055280e213441c92851b1507ce01681f100ae02ec067866508ba37f46ef9407109a20e4a96938083e3015c05d80cf1b1107961408794819f19ac33281f3019e07945fb81f11ac107ce06781e50cca00b4a03884d107207c4a1c90b683e317441b58495255204e49e98f16819f079401681f103e6033c0f8420980b63bca067c0cf018a501c4268cf31aa233fa0f9c02d280e21340f983f500b641bc42e901e83e700b4a03884f235a0a0c954813903e605ac80541f3a68a3bc20f8c5b703e2556ca0341f1a68a41c20d0c05b20d1067e32e8d8e8177015c05d81698cca363a05dc66b005a02ec0b4845d019e17445fb836b1a02125414192a9027233f465d816b8dea30020b4c02d0b0211e404b81690ba20dac24a816b1e1e501c42791ad0a260ed474d416b8ba20dac24a8283255207c431b863d26b2186c30c816b280e07ca0b5c6b30ba211e403f8693090e08240ce819f034205ac10d93ee841345d42ae87770b2907ce3328cb483e3040c2c0884d10a220e48ac884706f905a601681031de601cc21b85cb1dde501c426885110724564a31807b0bb608cc30340cf818a19946a040bb818a00b49a283fe80af00b40b48151075e19ac02b807f0176033c0f8956d03e64bdc6ba92fb1bf507ce66a92fb198d07c66ed92fb1ad5033e06781f1268e363497b8cc883e337746b5817d858203763368de0819f36f46d992f7019d02ee6c6809f88f6185c18c90cf06cd015e9e3884f105e533c9e3884d0c7e01fc1cd84830b4a12b46b393c7109e20bc01f8407092e120c426883921a621542c0845d07ea023c02c8c9d15ae30a402b93bd271602ec0be86c3099e13341108209110e223406e809f002207c40f983d506390e6e6de8b890c2e0e6c18c924f095b11ec02d8617219e18d439181b48843025c16a805a86cf06d49278366875f05446be8d8f02a200b49e3884f21ea30f46bf41c7a5ee377a0a8c16902a200ce33583af006600b40e3842125f6119c78a4421a5f63bc20e3c02d00660ebc03f8421038e4d1c2338e1b018a3404233c07f02f6114e97b80d4838f01fc2299307038d114e6418e5b023a41ba210c4670b0212b4268845325ee1082268c4b30092040ca1c883f1092138424a84150b923b0a256d00502f6390a233c4671fc50ebe33584ad012a0b5401983af1de602b404a823b0c1a0b5403f80d509a210d458844d198c611262249224895b19ac01983af005a01fc04a82d5268e12b4268809505aa031421a8bcb1621134604a82d51a0112b672e80c51a7d0ebe04a853307f900ce0168033075e016462e93c7109a434c61482951da50ebe019802d0cd611dc279943f075e))) (q (q (ReplayFast.packedGroup 6 0x56c09292a904220244091815b024a4aa41764125806603a404d8417075e031c22840cf8122054420b8125018e031401980ce82a304940638150824b0244091815b006603a420b841b25520494065820a80670244091815b00664aa421181c700b609820e3c03301d20244091815b2552071a019c091082e115c063803288af03a4048812302b613e420d80910136105c22b80568847108c5fb84170122108c065803288470244091815b01d213e4211831901aa115e5b584478cda387a211c09102460124aac809505da035423d84230cd62fe4a9044238122105c01942ed81d20bb220dc0e9038d0ff60158422824b13e40ad804916b651949549559012a116406a8203058a11f2074c0910246056c07484f92552105c04d805716d6032c3368ec71a0a50cc76c40e98cd6536c04880e90cd60ff422387bd107a19b49de81251e390ff620b80cb005a317c78a4393aa264aba174cb711abd0b766278393268503a605680910246056c20b80d501d25004162866b00b2111c2688f14858b2d542c3818f26fa03d460941a18e0e14b2074c66b01d23b0c2878d0081d319ac0488123015a035402c8095082e03a47618d011e2a04b68ce8c4e81d32d5411d8587031e03d48ba40bd834239e2048c66b012204b405e809b082e02ec0a980e884ab1d1432b4209852a078419b825483ff1724673412d817a048c04d84170176054c95480c7025a071e3358e1a825b19ac05e81230136105c05d815325520ba205ec12d017a026c20b84ef017504b604d84170176032c04d84170176031c09680bd0cd6071c70d412d817a026c20b80bb018e032c09681ff0cca33a20ffc66505b904b609180bd0136105c05d866b02a6032c0638049025a1174a1d839a817b115c33580bd03fe199405682dc83ff02f406580ad0cca0b1205ec209017a07fc26f4209817a01cc1fe820909c90ff62568fdf2866406a104c073038d02f605e80cb1a0207fe0918153009204b617586170092172452384150d66562425440bd815a032c67e80bd1a010496258820c824719ac0968091024607fc1fe841b00e60244a008ee5009201fc20b802d012a3a6c5fc80cf0ba210542c08125161e3c520ffc3fd024614240ff812307fa142410441ff83de3bcc70d84bb03fd14260488073025a1422091c3fd02463a6c048812d0a12031440685190cca38aa28cc091082e04b4016880d280219947a083d1050650042e59539054a3cec1f6829504b62b52284c417101a033a091c09102460ff420d8bf71a01106e95492390baa0a0c293863c87fb04b40a8438d87a2096c1c64123824604b4048815107fa105c0628cf7070e033a1fece1b101a11420a8c09b082e0542091c417025a00b456b90d3109a1eec87a87cd0122025404d805728020ff409181fe87fb3b949e086651dc60b54773412384b6048a0ffced5101a1422096c66b025a3a6c04880c701960584954812d0836381c74594331d1904b6048816103fe031c09692a90092029404a8e1b17f2174460b8665082a3c545878f1a825b031c065812d09ca386a096c0a502c251940658459018e095c28c851b025a1144a198402825b146c0248b5b012a152c1fe812d259a38621fed433052a0ff40058eb68a37025475a8e0d2882305c76b854b1da514665ae933b0cda3412135c66d1c9107fe0488161019609ac0f792a9018e34040ff8ef284d7031c052809102c2032c22e826b176a04b470d933b22b2387c428857e8a1f510478d426b8196139413585090a1e3ae425d8cf08a1f1424a1983fe8a13199476b44e59a02137e76194331da909ae04880cb012a0b5413592250f7a456441e848509bd09ae02c8ecb19e63ad413587b921d503a69548f0e8123026c20b80bb019619ac07480911da233f478784e509df031c70b44e5a8663afc33285d5050643dc78840e9812203a477744d985823f9a1e3c15f2b210bae0af95548253031c01640918122026c20b80bb05d604a40638e0682530bac04d8417017604a4176c66b09b104a6954815f018e383c4068e0d1c3a096c09442eb8cca0bac74e880d0cd63a6a175c0e90cca139427582ed0cd617441b5849505d604e49fb83c685db199427292a9247204e417644e59dea2034130c66b1de5024604d8417012202ea096ce0b189e3372048c0cb0cd604b426c80e9025a098422e80911d1607dc67640918cca1174272938909d611741fa884f109a21448d68091107245643069463189e176c75c8ec51c16289c2e48ec70af62d8a272c0c719b909861308e99180a33b226fccff189e3b02130c26109b3031c70d426188ba098467f81f71d810986275845d07ea158ca27884f235a024430684d700aa33dc2e48b62825b117420b8261025a00b2130c0cb04c109ae74692551da509860d6866b01d21364135845d04c109ae22e9389011e213413590d3244a3ad226ec2b1169d136667b8ced1a0213ac2e4857528a619944278d03235a185c5b140e98136105c07480ba825b4cac42690d3193630a414a8e8c81d319ac074812d1e1e19944068f10825b224409641ff9c3612ec76a412d81d204b40658d00825b4aa409c815f018e032c67684eb19ba33d4096866503fe33fc68182c11a0903a626c80e9095b015422e84ad1d7d136644880e9819603a467e44d788ba2dea268d1372509048e0bb8337027a) (ReplayFast.packedGroup 6 0x7e43cd4211819e1174137841704224b4c0164211819e117401e826f1d5a071c0da866527021174951826f0cda44f48af87ad107249bc6ad8ce51aba53fc2658aa71aad06d60e380cf0cd608840da8ead04ae19b415682b518521eec3de882f22b21b5c3cd85a51a3a54e468f41b58442071c33280cf0cd606d4139866d094a079c39190e8836b117433580a50066457c9d7855f0f6219b48ac821103ce02c4391900d189a06d47244221838e199422e80cf0cd60294019926f254609bc3d8915f1d5a45642af866d0422079c05887231aca2dfc0da8cea838f0884067835708ba00f40e34221819e19941ab836508ba19ac200841722be3ab4336840504424ebc3d68839227a117401e839907364e048014365807a1174335826f1d5a4a8c8af866d06ca1eb441c841704423ab489e845d007a0e641cd80c9270239f21cdc0c9072b44f422e915f093653fc2658e77083211dc39e83948733032425a436588020d8622e938101790d5e33280cf00660d5c1b081e70e461c5c336900d2b3607dc7568e4886c319ac200840519463f421abc66508ba033c335841704de457c756824f0cda13041108033019e3ab42d2845d22be157c05881e70e465154121c0c91d0d08862c0802c8423016c1cd41c7a70205d601988ee819f19940ba80cf1de9070e382878a82eb19940e181c7019e49bc68192f702e9071e06784028387033c0d8c665032700cc6c7417d8d7612a2067c0cf0066117420b817d032606c401d826f0386071c0fb866b0421070e06781b104de49bc01d817d032611740e1915d019246220e1c45d275a34ea0d8c0cf02fa064c01981b103ee19ac7f141b188ba105c7ef85750902213c91981b101920fec01641b19fbe15d422e82211a25064e22e8417036200ec13781c3038e4a8c919884f04de49bc01d803308ba105c0c9857f0cd64574aa98581005a027c65f8d5e83ff11ec04b840f0822128c2df9500838706c49519233109e09bc937803b08ba105c0e181c7a2ba1604064802c8387117420b81930afe19ac8ae95530aea16046ac8b751aae357401686170632291c513820509f60eda0d8c47b012e00cc0d881f7038601141218435264a103c2e685bf17b654020d8c03308ba105c0d880c925ee00b42c08481109e48cc0e38fff1b62500a0e3c27728063afa0d8c47b08ba06c40e18617267a291c12b86f5266a346468d8575062212041ab8d06838733c401a9331176e464a0d8c45d180a15a468c8481109a19ac41c8845073234720bec0cf02fa117420b81b11c7e00ec137866b22ba064c72e866d0aea396c73081ff1cb106c6067817d08ba105c0e181c71c1600ec951826f2466213c0c9857f0cd606c20ffc71729f506c602292f7086a3a140d88e7e838f071c93792a30f624564335866d073607fc2698cea838f337c01a866b266239141b091928387382c01d926f254609bc919884f0386117497b866b22ba15d473c41c388ba4e24672419388ba0d92067c17d0066105c02b80cf1ad636cc0c98dd903ee19ac6ee4193806611742ba848110a2456462780c91999033e20b80570066070c04b80c9019e071c0fb819308361fdc94e84f31b3a161c15f92bb00ce44fc22191a8883700cc3358dfa83ef188c052809e832700cc0c9866b19ad071e5c3809f0cd636f2067c41700ae070c064803305c2033c0e38cc900661174627915910a219b49c48df8838f07dc0cb8097144e22643358c350bc2115427e84fb014a071c1f088110e2218d20fbc03308ba37cc0fb8cd4819f00cc067866d19b6064e2598440819f00cc33580cf0325070e01982d70066108c6b88d69082e162c20d8d7309e60c3c41581c30a55106e01984b30836110622e8c4f23fa4e0a211c0331ad211742ba848110a24564627841b998e4bdc3358d7487f71f4c7e343b589622e9a110c03522ba09747e342119fc649bc69f41c78066117466b8d751bf6313c0cb87a10cda20e47018a1f2549064e0198df519ae053c627417d8422071c0be81930cd6105c5b88221005a0ed4a37884f109a48cc86992a315ae3f8c1888f2e876b11745528fe08443088427984770b0e22c433687ad254613647f1422196e23f8483792a30c2e1eb4869866d244a0bd20c9d2f7008a10d4992840f0cd62dc405280ad0066105c11080d308ee13cc25081928443401495183fb0f59064e2c3918f10221d0c6a681930aa505f60e382110066105c02b82210cd637741da817d1bb50ed60198c170cda365c6f084f902ae2daa110c41700ae01cc01992f7008a10d4992840f0b9a128433580a51756106c1da8220883700cc20b8533096615a4a12866d168a162c70143b598e214fc145894086c3095c99e42ed8e460a1a170c0331af908461768211038e0164056845d06c23f7c95187ad21a60b840594361a5ee00cc5c7866b1ffe2dc401d836121550ebe30b889c85db2dc410881c705da19ac1308fe11fc611dca29861717610d5e8fa94ac85db4bdc3358ec304c3300c9514211838e00cc1088dd91b724bdcad48df48423071c335803316e2514c42690d3244a08446ee83b51bb5084601992f71b95082e02c90d3107202cc1ab9300838f00cc0a8c0ad01a10496427885124664564091d19301d30ad48c640cf8c2e110499e409188f65482019c091018a00cc07484508123033c01980910246)) (q (ReplayFast.packedGroup 6 0x3a4067807f037a48cc9d78123019e01fc0de9233275e01740f38717065d06f622e87a31076213c0e893b0824709cc77240e980fe01740de80cf00aa015c0f7805b03f219b415a812501d23a143cd951702721c6c3d1855f0a6220bca1640cf86c2033c019c0ad0066064c06840cf8326033c3358122819f0174067807f03ce1c5c0c98665071d033e02e807f03ce1c5c31180a50326015c33680bd99d62dfc93f407584e62ff202ec05d00ea02f4067820f0cd641a2107c05d00ea02f4067866d04220e7a067c05900fe2df40928ead2a2e0ad460687a10f3502f60678075112219ac05e40cf80fe01d41b28891072901d602e819300ea34ec03f8193194634a203ac193019e33da02ec19300fe01d402e820f209234ec1399334841f017403f8075072a0d9402e8075032601fc69d8d3104e6083a02ec05d00ea224403f805703de0df40fc405d85ae01d4335807f0326015c22e83671a6a09cc9d7913d22be093c3d6883900b90d9e0a68bfd06cd0b5e335807f26fe48cc42795170f5a20e495688a100ae017635181ef08ba19948fd84cb00b9048e02d8ce680eb19ac03a80bd80ae3bcc14085cb0f2a0ee203ac07500ae0b5c05e82810732048c31e871900fe015c0f781f90cda3702091c05500fe169436b883723621eac091439980ae0a040c9807f1a52097412782f50b4a1e5216bc07f032611741b3889105ad0d9e89e850b22bd01d603a836106cb305403f407580fe4dfc3d891590f5a20e40c988a1007a117403a88a919f90d860c98cf685eb19b46ae40e980fe4dfc3d8915900aa03a216bc25d19e5082e22a820a858348cc87a8912832719ac0c940cf819e01fa0c9c665032648b402b424382923c420d8c48909521acc31a419383623bcc0d881931dea015c2e584d307710876056821c83630d9c2608193014a01fc0de81e70e2e0d9403f81e70e2e06f422e841703620e6c8af866d0b02090c01641b180fe079c38e87170e16015c863956f088d064e0d88ef303623bd40d8819305ae19b4108d06d0582084216bc61700fe2dc416b839524860d843a882f4872b053476d436180fe490c336902285af015c2e5824700fe0a0404181e326b20e741c28b9724863b2a0c9c41705ae01fc22e8eef03264caa0d8c367036201fc01e8360836306c41b3c07f1d5a2df41568c290f7a434c41e884d25b906c61b3807f082e0e540d8802d07320e6e139825d20290e661cc913c836354ac0d8439580ae172c20b82810f2a0e5401680c91c390e5603f915b0cda42d21b3c07f007a117420b8367073600b4064866d076e4e041be93af0f5a20e41ca43b798d201fa1cdc36700fe11748ad92d306fb09cc12e901286cf015c2e582810f2a105c1b3802d0192111a1b3c07f22b619b478942d785ae00b21b2cead065f19b4acd42d781923842168c25d25a5064e4279233032506c603f803d22b64e5c81e41939d961f4c77740bb8e46558203fc66503260d940d881ad00fe02b401980d280ff185c05d81b100ae00cc2e584d30c6a0b5c2e581ad09a6185c0f883ed07f201fc04b847b06320b54197851f05a20d9c2b88a7886cf0d9c30b85cb03e204f45c8927e86cf0c6427c8b8524fd0b465d4927e83e30a04a7e40bb882e06c40d680ba836319ac16881f1036200cc1b38b711bf608843368e0286cf0b440f881b100ae00cc22e861716e20d9c426857f0b96492c6c842d18cd60df40f881b100660b4430b80a500ae00cc86385cb249618d4385871d2ade0b5a1bec66b03e202940198d8d00ae22e40d880330c2e0d5c8638a470e162e0c34943678362105c016803321a620e49809225277a05cc25887b71b910b7604b809083e319ac0f88033036211745b882dd1bea37cc1608df906ce15fa16ec1f128a6213486981f1006648946bf41f18cd600cc0f881b1082e00b402b845d014a0b4430b90c70b960b7402a84d706fa35c46ec8df3012e32c42bf8df911324ce4388837286fb00cc4488d8285bb00cc20b802d05ba33220f8c66b03e200cc6c4945316e221348699225036200cc6e484771b96185ca0841f18cd606c402b90c7006602941be8ba51ae207c46fa437d80ae06c4019845d0aea4e2442791ad1b1a0df46b341f18c2e48e404b847b03e10d96335836486cf2134869836686af128491c42ed89265204171c01727850b8630d82e285bb03246b3429b866e24e2110c82b041a05cc2588bb3260108760d680d284232dc483341f78b4a1b5a0e3c3cd0e0106d62c5815709f24d5c2968819053505d627b8202819f00f4342405782ea0b8406781750cca19b402b81b50066071c0fb8cd919b60b045b88cd483ef117416e41c7838e00fc22e81f70f4645644178851080e545c9c0803319a6132c22041f7807e00cc22e8356838f00cc0fb41b58cd600cc20b8cd7036a087424140578cca033c335841702ea015c1b2866d007e00cc22e81c704420bb430b8b7106de0fac108436fa70237ca176c03308ba0bb2110c1c7007e00cc0c9861706de10242d2822086df00cc7ac8c6b1b15071e01f803303ee00cc22e80c9038d07de6c781f71acd0d960198d8c86af4e041b742eda70237da110d0f705da18d2108d3811bf1071e9c08d70836b016c6ba4175819e117401e9381019e071c0da821102ea44f48d181f9a75e1ec48ac87ad107244f412786a30cd6) (ReplayFast.packedGroup 6 0x15c77c435788be118c73342eb8e32555a16ec28128f90abe88382ae846b112c9578634823b185c0ab84f9023a0ff4957421183e204720a2c4f9063104760ab84f906ae18d203ac03b1d79015e02b880d00e902460a28d9a80eb01d40484057823a015a093c561024e2a720dec1f3226243da0d9c76d14f904f617386bb0e3a14ba096c055025904760198075027a024470a8bed17e2047209ec075006604f418881bd036604ac10841bd862200cc78381bd05ba08d2127c68b0642038c95b423580664bec6d441bd89f211a401980cb02ae2dac6db8df1096615ac6e281e104b2489422482950f761efc22290f510ea150c1268173066a53ba09ec0ad027a035430b8075027a0d8404a823b006606f40d9cd4f03663fd20dec075027a0d8401981bd1dbe0bac024832f046906f601981bd00fe093a0dec059006606f492a87bd107a0e3c12c81a8837b00cc0de8f38871f50e46934235806608d47a24361806636dc66882fda866371209ec07500660244065804116b63b7c09e812726021efc43a807f06c2093c2248295088a002ca2d8e88827b00cc03a809100822d6c76f8617012a08ec0658ff51ea63ea413682fd02ee04f43dd90330f9a43d45de43619ef2084c79c424f849e3cca16bc285281d093e0d48fca846b01640198d0b1e6610fc79c412782fe448a03ac03300ea015c11a82d7024e2a4c0ab84f903de185c86385cb0c6a093c0f883578e3a1c2ca4892ae824f0d5c09382d706c2015c0198617071e095c139825d1dbe1c8c0f885d5072a00f4a8c882d0da640ca1c7c05706c20b5c0198617071e0e542ea81f11d9e3b7c921814182823a521cac03320be0cbc7a2438f86c200cc1c742d786ae049c1b082d6865f016419742d780663c1c01986d30f5a0b5a1c7d3af0f5a20e465184852065083e12b8273041d0e3631a840b0a510d861ab823500ea015c04d8033082e185c23b823b03324f2c2c38edf04e60d841438027002a185c91685cb048e134c10b929f2af22654832939b1ce90df62d284d286c3066430b822927962b1c76f823b0b0e2aac49c921107a624f40e5914b07d21edc8d082f3227d0d5e11a80c900e90cfe3e19224858f026c06942358136034c11a807500ae00cc30b8097063208ec27c833f058e0d841ab8edf25ee3e4482f8f45203241942b987ca867f01d402b82350136188c97b8ffb013d08d619f807500ae026c0198235049e034c1b3d27f013d0d8618c84f709a6170c2e9956e86af185c39182810c710cfe02b92a30f6220c401e84090b4a07bc04d861721ee2fac143420fa81e3b7a03ac03319f649bc0198cfb00ae083c02a80330c2e188c31f8beb1dbe09cc03a420f80ae083c04d80330c2e4cf45238723050e185c523870b0e3a0d5c863830797e22fb434942e984e63b7a127c6c9060e0c043628c43067e46ea11ac623153e1b7a104d403275e3e4203ad3af24ae422c89e87ad0f6208d4351883922b2498420e93b080af00cc782805700ea08240198eed267a4bdc12b8cfb23261eb486992251d9d082602b824f00eb015c30b80331c2a025c23d807519f6015401a82091dda4cf4523927d04ae43b43d8915906c22fd475e42098066567ca45407580ae00cc97b8eed01920ba202bc03300ae3c1202ec1f307c1015e02b805d00ea02420ded4331a1501d640680331d7a33eca198ece80bb015c0488041101a016423480331d7a01d474a81bd1d560bac76f8ecf00ba08220dec4eb00664bdc776813f25fa2b5a03ac04101960c4434c8eab1e0e06f476f405786ce0df402b80910c2e00cc70a8cfb1d2a0c6403a8eed02471724091407580663af411b805521d601d43d185a5103a18d431b8ecf0dea0a1476f838d018e3aaa1bec36700ae00cc70a8d871d7a33ec063803706223aac9678f0680af00cc02b8e1486cf00cc4068d8686cb49f45238361a7e648e2197c5a724a90bf602c803325722b5c7a942e99f1622a2104c20927cd0b76065831100663aac97d8f0685af4a8c75e424f994608460198ece841f00cc77641f9a9163bb20f3c149096d0746137825d1f9506f62b389f480470bf401141b18eee4d920c9cbc90ca9049e0198e14824b3b7c1fc853a824706c49eb40e986221d2c0cd8701019f007c09740918066361a03fc25b04da3f2a03ac039260a102202ecebd04b23b3a02bc0c51b0d00ce335807500fe00cc02e80cf232500ce04880a529b6015c01985d101d201fc03a803300ae4cd4139825d1ba62f8476488b906ae54ba048c0a501d200cc02b809100963c3c70d8bf905b903a603f807500aa11740744091806601d4048807e81d304949c44091a67a095c99a407580ea064c1ff40758cd60244019819300ae19b403a85d509a6341203ac0750326358c11082e88123024403a819328a633f205ec28121ed024603a884d21a6064c9128cf280eb19ac02b80330096064c0528075012201d405280570066064c2ea86650cda340c26980bc80eb064c67e845d272601d2048cce716f2025c33280911ac101d6335805700fe064c01980e900ea0294025812716ba337467a8099029a33f404883fe80eb01d405040e98326340402b82810066064c332933d1a05033e15a82ad0f361ee4614405d80fe01543d687b121a6456461482b1231900ce03f80cf006a4cc4067807f006a4e5c765866b0066)))) (q (q (q (ReplayFast.packedGroup 6 0x1794239809700d6027c16a8690826b11cc30b90cf0b8e16f493192a6821307e4782407d8c46029403e809f0349037630b90cf04060af492784d280fb02bc03e8cf100fa3afc03e8d7d00fa015c75d80af01a2037403e81090ac613a40ee410988e62f542f28fe1219a1cf43368fe681bb01f401a948501ba042423980350bca433439e946704d50426721916504ba3f3a06ed4a500d611cc31180a50bca433421680dd0e8612e4898948b04ae18f437a810881bb2f8c7e7407d815e04d406e818700fa05246ab8bd523a634ea0a4c4730bca433439e82f480fb01f41b980dc80fb037403e804f24cd01f6057813501ba061c03e826305d6052413088b321450bae459906684c72f5472c407d815e04d406e818700fa0522130c4730e7a1794866407d84de201c03e414988e609840a485e5219a1cf43368e7c829311cc62b82910292179433690cd0e7a40fa130d2790522052481d4187815e061c06841dd88be01ac23985e5219a10b439884b1226a12020c3c0dd05d6037409a80af030e077462b82910aea077401d84730bca433439e92a304de1ed48ae8799087a471c3368d2e83bb09bc459948b1a79061e2ba813501ba02bc0c38c570522035c05f88b30bca45f40a4826f0cda522c8114187826a037493c829111660524ab3901c829300ec0f082632326457413087b481cf434c57940dd9b120374274856308be04d40d2806b08e6513c42688450bca0d8206ec575026a2f540a48237026a069431180a5029202bc01b83b5035a529403580ad08e6015c31f92790bca0a4414e829f219a10b41b78197144e0dec3a1854709724b5c89880dd15322b3c3028acd06560cc42cb8abd13f217741d680e711161f6c0c340dd862e511c0ee8139036e03721b7c0371b92376c12c836f262a10f4a7843b5815e035a1b0d0cd076a10b2130c43d23b9069605780d0829302bc6644135826a015c77d4135834a559c13081a5076e15d4057813500ae4a8c3d991050f6a1e641378237007611ec04b861722ba48d4336843b087a00243f585a50292415482d83af0522443480b4149948e0d8437a8149029a050c288802d092a105400b8efd1dba517c74943b7834a0bae2b1845f05d50e3e137915c826b015c01d92a32466213cab3944f02690d8693e8a4709ce288209acd47062204d2130c0af00ae0d8495187b122b209846a28b511cc90986137948b00ae4a8c3d991050c2e0dcc1308e551cce08a47118a470dea4b221b9d3a525450d866b68de5199e053e231938926522d420a2c14f16a104d630b8d091a6e291c0a184eb0dea4aaa057d375015d049e0a18f38815f015c77c937500ae3aec05780c526ea02bc02b8361005a0514093813508420dcc95187b50f3209bc20083e1087a19b484483af05220f521b9c145007e049c1b09109005904d60578361005a049c0a284010c46029402b826f06e6027c1c74127828a00fc0578361005a04d402b8d99076e10840938de4876f00fc31180a51bce117c04f93811bc9051602b814486c3032405741a580ae36120a2d2f71dd504d605780570192069409a8361033a29fc9ba8291028a0edc6c292a30f6a1e64969948b087a0f568e3902686c34dd40578145034a04d41b0826f00ae10041b9838fa106117c1f043738afa00fc87f4361815e051409a8057007e379ca428de4826b185c11481a5015e4dd40a2805725ee375482a813520a50bae1379140834b02bc0649375005902be9ba80ae82af4f6c9bf41358076117c99040af815e0d82093c57d027e06da057c0571c26055c0168057015e3f2414a946f109a434c9d0817702fe3cc41888fec815f055c01682eb0082025431180a525ee015c30b80af050a2c341cf93b721ee4d9c2ca85c70b7a0dcc0d28127007e04d2093d01720a6415412c8126815f055c17592f7015e025416a802d00ae3b34ab283e6815f00b404a8623014a015c30b80af007e04d423b822903e6433c101834b09f606f48988635063a1c4435a83ed0b020fe42ca8b1d164a0e3c336835b1dd104d6a33946f265a04d2057c02d202e411c8299189052a0f440a580af1e860c441ea9054826b409c09a908287cf3bf409ac29502690f866f292d320a50f560bf93e9257a4e821dcc2f107cd0ede13782591b850e7e020869887370e6c7eb825b1f910e6e136825920210e661f6859307a90e3e1f683f9015229e2175c15701a50a6e14d8e5482af032c0ab42ab807e0aaa14dd047202e3d0c0d4905482af4dd41b082eb00ae4bdc14d81570c2e2fac02b838f04de09cc7eb438fa75e1ec4418828703ee43da133c57f211d055e14d8e551fba00ec95187ad04ce055c82a42678c2e08a47a19017052a099c9e5904682af31ec31180a50cda416c99d813902ae3c847a1429b9ada37545cc8623014a0a6c0b1933b0cda37aa14dcdb50c2e3744136838f1bce0b540cc82291b32370c1438ac705350e3e6da803f0ad24eec427882f08121694a2a42eb80ae4bdc1758fe9071e41421cac2870c790e3e02b8de304de522c83c42eb80ae4bdc1ca8399007a0e3c02b92f7072a0e6402b839b2ace09bca7f866d21060bac844439b807a015c30b826f275e48cc42795671cca413423194ff0afe420c844913b113a3d2c1488267204d0e6672a8fdd04c2414a1cacd6d1baa37948978db4871f3904a338fea86c3) (ReplayFast.packedGroup 6 0x1cf410d8605253e1aa496194150d2501b623986170bca267486690cf0b9649e40f4936503624d2c3bc921301d2091410d84bd00d90af630b80070b9618d215dc1d312950aae493810084c32bfc503402384c2008a154c48d04d7122443e4263864e0b720dec7670379098613082631e0d09862c18c470ade3ec20d9c1b304c1098e2b28f0483671dcc0d9426195161dbc53c402380463c32126c35f1dbd08963c882250f15092e7fc8100845b29d415b8a5283f3290c15c8a5083d7486476f41dd8316528c09785010dca0b2c5ab82e28327064c5958b1906c62c8a0dec76d0ee62cf20d2c1a516a61dbc59c41a58ed21d9c3b08b3683272a0c536835d14cd05165858b090eca2bba09ac03d227104a60cd870082471b2ca4c4115838649343c54101aaee0a8432b40e98f221ce492640919dbe3d440488dec81bb1cf42c4878e819f29d43b78a8080a301441b4836d16420d64594409f97162d043b18761167d01461e78b1b06d1008e8578100800f014402b8ef9000e025430b8473254e008c16a84f50bca43344ce809f01b902be057834d015e0bbc1dd89d1075102be1d383a5063e2742011c007012a4a9c23980af0c2e1794866899d01d20a1458690f7019e452401185c7037a13ec21284a9022a17ec43e40e9800e025495380e9026a01ac0c940e988e6185c2f2899d012a4a9c27f850101d2027e17d82f915b5014e027846d169e1ee40594051800e025402b86170c46029402882d5013e05ec16b80531fda39047eb81231e623f241cd81a88247014c02b809f000e01440578d150c4602940bd8e41187e185c16b81451fba00e4a1a83870812169408e863480a702bc04f805719f2185c028800705ae027c02b81230736188c052817b012a0b541ab81dd0b92134c02981a50251077604a82d506ae014c11b81a51caa04a41be930e834b08dc01b943323ae060479b412380ae027c0288007015e048c0a2c61700a2001c16b8623014a02bc2e48a4708ce092c08e412382b600dc04a82d50c4602940bd83570c2e0b5c0298237028a3954823804f276a475c091802d02e645ec9c341458c4602940bd815b09f20e1c5b58144813f001c04a805105aa188c052861708e64a9c27a80cf219e0b4c269405180ae014475d8007013e2c341428623014a025495381bd019d027e0288057013e3aea084c6f123c903a60748109032503a604a92a700d603a409a4051800e188c0528051050a06940dec617012a11dc10184fb219e06f20d2c0af00ae07740d28cf883bb015c0d28efb034a001c0288b0d050a015c99e90f70b4a077402991610cda416a0eec28521ee2c3430b847b0632031c5e08591188e17cc2f88237158106960038051161a025495380cf88e6185c2f28bc080a3027c0288057015e33e2028c0070c4602940678617012a11dc10184fb03e6014404f8057219e44c431a831d0e22051609494330cda40ba094c66d1cd5033e028809f00ae033c02b8e13028a014a091c257202e078414a87fc80a7014c81440cf9cca50cc8134053a866399a028c0070632014427d809503e6015c04f8623014a02bc30b805316e644c431a831d0e2219b46a54053800e0c6430b8123000e014402b809f0c4602941cd80950c2e08dc0299053261e169431a831d0e2219b4844405380ae001c04f8623014a014476e831909f602540f984e708f6185c86791310c6a1bd4094814b07a215f48d9405180a2001c18c86170245014602b809f000e02bc06780511a8e34cc6928d09093e04a2028c057013e3bec30b8057000e027c18c839b019e3b74273812900a2415480b849f1e8501462be814b07a208dc01b930f245616942d985ab093218d437a851510d6219c882882122b2214c1bc837717ea4f04167805100a63d348148c991849033e02b809f000e0c6427380af018e0aa40678d451a6634dc0a582aa819f027c00380c705520c64280850300ae188c052839b09ce11ec30b90cf030e44c487b86350dea3b7411b83d1019e420c9e0866d10aa42243ff871105760dfc93140cf87a2052c2be851510d621b43ff91e30576476c148817314ba02a40674109812a4a9c280850308e6185c2f290cf178244c40848634830f3fe4a0d91e482131c440a4926281d3025495385010a065294239861724f21794898829f26b218d486691e5015203a404a92a70152185c31987110211027e0c3809f000e064e04a92a708e6185c93c85e5026a08b40c94187800e0254953809f00d604d623985e5219a10b4375854e813f11cc30b90cf000e025495385010a06188c052809f226218da04fc007012a188c0528135013e001c2398617219e025495384ff0c46029431a814924c61c445e3414988e617ac2d181eb0325027e0038095254e13fc2398623014a185c054809f0c66042438892790bca0a7c8f590cc821311cc86785030e52498c44f85eb0b4621e432a802b017e04ba04fc007012a185c31180a5026a18d203ec3cd26c9001e003807d1d79001e03e80571df201f4057810919a2001c17e8d6e800f2f5403e81091bae2e6c5cf80af19a211cc2f29279052201ac04f842d1b8a37b42588237262a126c0f08259106a20b441b90fb0ffe1e643d585b30b56471c12684450c2a08dc5fa82bb00f6001c0288053062a0eac1fb84c4821302bc0688bd500fa027c1378108813f)) (q (ReplayFast.packedGroup 6 0x8e00a847b003e4334003806d00ae20342e581e503d217dc2fa8aed05722ab200fc01500da188c02b82f50c2e11ec867817b000e203400f80c9004600b405e81711b020e6200fc2bd002a11ec15380070c2e01b4311805705ea025c867817b06ca20342e58083017607a474b8025004e040437093651ff201f488c81c72586007c9bc85f906321414097958d165e1dbc5a4410180da015c00a862305ea185c23d90cf02f60af40038097218e20342e59313157e0a7c06b80bf03aa21e418c82790a0a077409780df043502ee04182bd002a11ec15380070c2e01b4311805705ea025c867817b06ca20342e582810e1a02ec21b85770b1a2afc18b8af681770c549b281c7003e1f749bc83410bf24c5c116835f1df5020e15e801508f6185c036862300ae0bd404b90cf02f61aa404182790e51020e15e80070b960a041b0402785fa41e42b2907a804b42046f5905b211213c484740158106009400385cb0c2e040405d924b07da042c0cc82d507d2005401394f68217001c406939d0c2e001c2e581010c6e0094925863503f20aac227806d0c46015c17a871d0e16431c07c8693087202ec1f6811d101a095c0ae8043021612540c683e92af20bcc96182e3098e0baa0aec0070b96185c0368635004a508c0f841018c2e057423b8025124e001c406805700da172c155873d0e8602f40f4824b10160fb41f482f3064e0c7c194810123fe3a5c0ed91a910f904061f681d303b604020aec007101a172c01282bd036201b402b81e90c2e0e040e287790556188c17a80f90e22431c38286930312112c071813702ba08d20e2c2bd004a0e04003880d0b9606c4036805703d2185c1f681f90556112c1b6824703120e441718137038a08d20fcc3c126c907c621b8b8082f705ec1b3410d97ee0432074c01701d102f62e580bc81131b2c04441cb8d4e55f2010c42f0041070e0318222811f023c30741b78aea06da0d8c61705020794386921b240a0aaa0c4c1c3053505760e28f2682170a6c89e81888203072c1b981b1151903e61828300804b0094041c007101a4bdc0684025800e431c2e5880d0c46015c03682f50c2e0db40218247267e020c26981f10c6a07a438e870b08721a4c085847705aa4ad40c38027042e4a7c080815d004a44f407c8deb1b8636641e9833712f9009601284950926151c4ca8f0282bb414480b905b1caa3754231829502ba15fa080c0070c2e020c0858477101a04040cc80d28217015c036800706da203404186170b96134c123933f218e188c17a810b0422034a085c1f103d20a6c0858188831b0bfc17784c705d9042e9d79233109e0d5c77c94ff04cd020e003836d048e203430b8083021611dc39e810106b20ebc23b80070b964cfc863862300ae01b417a86d1031a1e0438290f90e810636003880d164e034a085c05700da001c1b6880d0b96020c0f281e9048e4cfc863862305ea063439c8ff902161bd438882af0d26070c748926305ad070e1ab81e9059e0624a4590790ad2420a0c4c1e903f1042e003836d0b96020c0f2818d1ff21ce439f8247054218142f3933f218e2034311805700da0bd43c89339044a157c08581c31d22062418484a706660b6c1b141c386ae07a4167829a831b015c0368357000e172c1b682470542203404181e503d24cfc863862305ea185c3c581c30f1e045437a87110abe163c15782dd06de0b3c071818d0b610d5e1ab907b08da398a1b7c007101a015c03686170202116c22582cf1d220b5e07195a6859f07a40fc93af22be1eb483d8e631e92024479042a1800e172c1b680830c2e0b5c2fa82a10eea18d2150c6d100ae01b400385cb03ca091c99f90c70c460bd48668653089616ec34982a105fe0b3a150c2a106060b3e26382ce85af020c36886d5000e172c1b6824703ca4cfc863880d0c46015c03682f50c0e179c16b82ff098e0af4382869306de498c167436f80ae01b4003880d0b96020c0f281e903f2015c0368007101a172c04181e5057a07a437a82af275e1eb43d9910506ee139c544836f21b6145a1bbc05700da001c406836d048e172c04181e50c460bd499f86d50c0e179c16b82ff098e0af486386d10e0a1a4c167d26d094e0b8c24942afa0a2414c6ea904720aa0b3c15780a085af091c02187e70216034a0fcc2d71ba1020e02b806d000e203404181e906e607e402b806d000e20340f4831d863a36121b9d0891bd6522c82d41f98cda4142041c0070b960db4123805700da203414081e301060e749ac8385059607e41658e9f1b0a436c450436fa1063d2c7908e6486db001c40680d086d33744823948b20990c0618082a103050d8e421869285bb21e40c38acb05fe112c07182dc86c34a7c871824500310d7e5d68d84854f185c153435981ba034a1a8ca6d14ce0d4453a426388f6185c49380c904c50b2e6c2876b05960c7686d913c862f32a46f54315a6ca0f341e58a7e85fb15ec2b7908285eb0294648426387da098c1f7417d82fa0b8a016c02d1f390baea7392da85bb131cad342d79bce370c6b681a91b3106c617181b0859f37540a690528597361412e8ecc83d307a46e8825d202107a612d82731b8503a624780e8836304bc54441a5837a069207ccdd1227a411a074c0f9099101b60038623057a4a5423985e5219a1b8430b899d219e172c0f4806d06f6) (ReplayFast.packedGroup 6 0x1d405b842f095e51e407880ed013a0584250865f194e329485480218b1600840d08810813b027406781090176013cacc87f48213197c84d40f1885e12bc2df804901aa03a619c842f067502de03a802f011e02dc07480f11df2031ca1c88411c2a0cfc76740f19a86031c671812b1a4d03a62e8836b092a33ec7558ef9287212cc41f8849020615b427040b780ea00bc04780e919f603c475e816128ca095c08b80c7025a42046488c931cc60d5c027865f20fe06d48128f490c22078414a80b681e303c40968ef881f7013cacc40e9805e03a404740f19fd23fcc1fa8465287213a441d92f91f9503a667d8eab1d7a4c1c77c40e189d2079a03ac075005e0344459881e810b338c2368084813b197c6a94075805e023c67d8d8700ea3be2042c5ad1a4d01360268e6c80eb50dc86c406fab323712017c08f005e01d4070806526ea032c0628435095e2fdc04a80450cbe3eb40bf808500de10ac2f9809d0861021621a808528f1027615281ed065a06ac194809c810b12bc5fb808481c34dd406280bb8cbe39ca042c095008a2b4c5648031038607b203ac02f018a385477c802f17ee3af45728ece80c71e2c2c9402fa45a00ba026c5ad206100be32f808f005e4dd46f7804d01920186739846d0291013605d80d2805f00bc6db8de300c203240264061805e378c04781091b6e12cc32f8def17422e746d4856d009a011421a81ff0b1e03a4a93828b160501366b78ae51b8900be026802f011e01d490487ad21a60424064811d1df211942598e1500b202cc158828b155d01360428435011e00bc40f80c901e203ec070804501160184031804d019203ec08e80f1086a01d477c920908ca1eb486988390966385420f80b30bb60acc15886090c0e2aec2e683dd2af503ee0c18c43178a324c1488b9281e32f0c6208c9118b22e4a070c08f005e047406480e101e2042a070c02f011e207c064807524121eb486988391df203ec03080e081f711941248e1509660164614841f0522176c329873f1e19038608e9325086a01142e685fd1446073407d80e10952103a0a4c5ad206d03c621a8c270b160572017c149103e10d404294e3005e034c022843524d607fa017c0d3029210d40429527008a03c4992816d0572163c0898329066200ba0b6c149010a173421a8045103e03c423d80970b1e549c08983290662182456184a91e1a12243c78649040503c604b830301e207b4115860682930524069415d8bfa288a0a4c045086a49ac02f808b0466207c0748c2703fe16940a440e9886a011402f808b0b1e03a4a128a230bfa4c92074c435008a017c0458241012e104c2fe81ed006203a443e4149988645ac62d411d886a0472097d079090a39b208ec045284a103a085ce7508da16b481c410984e209dc6db410182920d4a077c29121bd03b621785e508e62d3444440cf809210bc0dc84af28f24f3c2df83f1011102f626182f305fe064497492c4811f023c78a40bb886a011499285bf245a0cea047c66b1e0d021e3e1808e81071cb451a85d7082901f6010953708ea2d62036c15b09f247448bd80d5156e066c060823880d319b4776405d800e363a02bd05f0cee40ca013c6630cda001c785402584620982011d03920ca37c485486771ce9007e01a803d1a7100560848ac70132080a003c05700da001c2e5862305ea005400f880d03ca07a423d8617012e433c0bd8365063a3baa00fc01b002a01b4311805705ea185c23d90cf02f6001c04b90c7101a007c011802d07da0fe42ca82bd045205b46c9802514f2160484040258c2e05b46c981b30d520172011c00700da188c02b82f5002a203400f81e90c2e006c01190c708f6025c867817b06ca032415e831100ba1aa421b8b81237a0b2c0b780cf06e5008e23d829f04a9006e00a806d0c46015c17a861708f6433c00390c70b96006c493802303ca0af438887050f0a1e0c349802523860aa418c402580da188c02b82f500460af43828617002a11ec8678007218e1c44349801b00d20f941ee819500ce03840eb80fb091a0c62011c617002a11ec00d8927000e01b4311805705ea025c867817b06ca172c131801f07d20c9c19581f0803f02f4003401b802a01b4311805705ea185c23d90cf02f6001c86385cb057a007c388870503ca1a4c00d805f048e03242c780231566484c5c080c3010e4b7c135831880470054036862300ae0bd430b847b219e05ec003801b048e007c2e580c90b1e010c15e8711218e1c1434981e5030e227c034880d219a4c4c3c786d50bea1f9ca5983c92a4e03b48b690bd2a222a1c5348a3d233641ea00dc06d0c46015c17a82bd003e1c4430b801508f6433c00390c70e0a1a4c2e581e5113e025c0bd8365101a006c559802306321244012402383d2035c559806908f6431c01182450436065403380c3086e430c3014023956611ec93987dd242648dca888a510566292a00dc01f00da188c02b82f5057a1c4430b801508f6433c00390c70e0a1a4c2e581e5030e227c04b817b06ca2034866931300460c64248848d003600960f880970436019c077401b83d2025c36a85f506d252cc033801b01ae02fc07d81cf2a220d42011c00700da188c02b82f5002a20342e5801f03ca07a423d8617057a1c140c38097219e05ec1b280230f1e035c21b836915da2b9c0ea835514a5))) (q (q (ReplayFast.packedGroup 6 0x361c786800d00590136021808a805b02dc00fcf0b00023b3a006cf09003600349ba80c9003e0f8c593871b0059007e064804d1c2a3b7c13b801f0141013676f913b0281007e3d690d10f6a1e6413b913b003e41e47a4882b02e64fb4812400d80364dd489d80c9001a39c483e8f5502860422006c00d009e013477c404f87c62c9c37a82772276032471284eb0286013c72b8e4d014218443da87b322ee441431685170b4a12549df404f893604d2026c27722763284093801e801b09dc283913b01923b7c048804d1cc63d2405087b50f3200348128295234d0136283913b012209dc0648e15003f1cf42c48469003e02840b987ad0416226a016d09920f239b4234804c8037032c00d40238cca00cc780401b80164bdc0058023005a006c0b4402d9b0e008e06480230016006c016802f0016006c027805700a6199485c405788c61182029c58b0161013e005845f0ad253fc2408257109e548c39187172b3500b6011800b003600b40278e5b20e2000480e404f807a199485694671d0100b6011800b003600b4017c6651de900b6011845f001600f4a7f938104e609bc7898ee11d7e1c640f140238192002c00d8023005a38542c5871722a200bc02b82990b161c5ca3991510c46013c7fd8f45267604e40b182e91125013e14c858b0e2e51cc33b804f03c6300479c8edf04ae4eaa027c58b0e2e51cc027845516d6074479c81391125013e2c5871722a2492c107838d17da493a017c58b0e2e51cc00d90a120c632947ab933b0272055a000c29908de184c12e82c10c4a1eec000402d80363c2c0168e6d1cae39bc24d90e7105a3544726402d80363c2c77686771d9d008604e8aa8803f4c64050400b805a016c0378e1b011a0724027806f011a023c22f800b1ac6410c07389f28017007c0598161012a023c010804f00de0234019956908be162c332802f001603bc01c943526ba102424a85a526aa4dcc43493510a6213d42e08053277208cc99f83528017058402380ab04ae5004772902b052a002c05d8f4e805f013c047801f00de023405986650b16058404a805b006655a422f802f1a0200e4a1a935d081212542d2935526e621a49a8853109ea4ee40298233046e4cfc080900880a7475c02981810522437c7ae402f9a9200bc7f740ef82c2011c055825728023b9469582950176002c68640b396be0236027806f025a013c074806f8cd6013e0278f0880c32d1c3cb404f809e0724027808f00b6385403780608117091ca4740619d564bec77c404f9e1a013c02d8e14809f007c030805b0042023c0458161011a011ca0080ab1dbe095c05d80ef01e2013c32f903703523d5a027c04f00720584236858b07e6431c07c80fb0166014c3dd8233105e101c20484950b4a4dcc298871324a210e207dc291052a437c79c860d262103c6077846d01e20a544f9800b0f7a31fc7a440f1a04a0cbc79c40ef9a4e06a468540bb82c2162c27c935528e61c4c1c9408da58e345c69382950fe101c617d82f900e209fa045cb5f00c3023c042805b0cbe022c9ba80608117385423685ad007a09dc87687ad1072121481240858196361a00fc021003e3bcc00f80851e1d021ea1a93c8810b016c00f8e1b010e023c042801f22363aba000c00121e5021e047808508be016c00f80870116117ca27884f109a20bc869931528ce00049f38d2a8117511467340878196023c042845f003e0084046808700ca010c2b182470866022c0ec81d7094e547c59982b91589021e0198086811b007c02d808f010a117c04694511ae9023612994691b79021ea288de8810b007c784402d8042323a00fc66b00423bb4782805b003e023c01680fb19c500b604784e907e6007c2368087011a349c027802d206e4c5441690d30f8e0214059408d88da13a4308825f052a30840049598810f016c00f808f01f606bc6a1402d87e6021c8c3401f80423bb4782802d00b6007c04780cb017613a49ba846d01e205fc077808d206d03c632f8fac81df0fcc07740bba6ea02ea077c0871f79016621984270fa208ac18d402d9e0a016c00f808f09d201641ab8e63019600b40bf9025011b46dc14a87bb01690166047805b011a385402c959914ca3de204ec79107821e22046c0cb003f19ac077808f003e016c04e8277003e016c077808f275e1eb441c812f17fe007e00f80ef0042023c82e8dd720a21194046812b1cad023613b808d019208243d6943d0c224062077c66b003e01be9ba881e803f0084047810b003e01bc66840858c1a03ba00fc149003e48243d8883101e24c5404241499bae395c236812b8b5a4062085c02100b63bb2017d43320550086010810b005e03a60198efe8043042c017812d025601240859569005e052421784af0b7e03a406a842f095e51e425080ed02c2199485d8cbd00410526095810b005e10bca3c80ed232e033c0a486651ac240240a78e828293356473c8fff288242c2095c10b005e04ac096d37529b504ae0178665021604ac047845f01a210bc5148e011ac20ce401a838f201104ae0178569011d047633c8686822f00cc6c2410b8cd600be0178f088213490c81a40fb9e0a385407d8ece80df35bc027806e81e339b4236804c801b41e47a4800d204902de0648e14813b35bc6f1805900df37b40378d6e809b01346f6407587420932017c08f005e) (ReplayFast.packedGroup 6 0x3920c8d44100b1006600c950e80eb006403a418d803207aa03fc01900fd050600c8140824b0064092418980320c1a0c3c01903a101de00c80768307006446a41818032480a0bdc0192b3d05b600c8f8a82d300641a3415d803247ba0abc0192961053e00c8fa68293006476f412f803237ba096c0191b8904ae00c8df0824f00647fb4123803241f208bc0192069044e00c909e821700647d5410980323c22082c019213903ee00c906081f3006482f40f380324192076c0191f2103a600c8eec81cf00645f740e580323b3a069c0191e0d034600c8f0a8197006478640bd80322fc205bc019213502d600c8e94814b006479c409180323d52046c0191ead022e00c8f48810f006469340858032409203ec0191df1019600c8d1080bb00647b3405980323af2021c0191c2900fe00c8084807b006467d403388e213cc101402d80323c1200ec0191d55006e6c38019803202d401e807d003619940168007048606dc00d8665022e00b200dc0b500360064332802d000e04141688ed68037006400e800d0cca00b4003808d27fa3e6405e866d1f850066332802d000e006400e80c51b1d0066332802d000e387400e8019013602b40484019803a006c016800d0066016495482830cca006c01680071e020074123802d0b960064021803e80b300b4332805c807f022c1919369022650a40798426803701f400d80ad035a0b1a018cbd31535006e03280310cca01f405b803f28de006c426403f803a10cc03e8665006216040168027035a001c01f8e050b2601045ad8396807f02d4332803101a200fc016807d0b02118c38b80a5276600b400e868f00b100c60188065816a118c276866501a100c6332802d000e007405b84710866109c7888471003a0194214866500fa00b400384f30cda08741158095008200c410180870c6202a48818f1e816f199406540b5805a001c33280b68037434c231802d000e42b40bf801b0169034601680071d89032e01980cb005902f6016800729fe325c7dd407d805a01f400381f4805b00b400e866b025902de0468ef4816713e40ad852c81631694992408f88f6067411f931c811b0234335808e814b02b400e8091801a034a046c08d26ea0072047c08d000e03a2046d4c725ee007203ec00d003900e6334800a805f15642ab84fb005d0076335801c805f13f405b4023835a035200ec033003a3bfc011801d811e3404017807d011a00e404780a5003a03b4059408d805e0ce4017807d011e00e4052806f0cca0232047c02f17d201f60688039805e01ac43b94db005e2fa401c802f014a54dc21793cf090e001c06b94a508ea02f201cc02f17d200bc19c802f18ae029401c8007085e24549e7822f011e32b41514039a94a025c03e402f80723bcc01c8007005d02367419009029e42c2043d3ff01c900e633580b10122039c04380390cd6541c046829522d1021e04880b30cd6039ca1a935d092a02440858091010e039e3358091098102c668080918cca02c40484023800e008a058c665016200cc065c0071e0102c607386650162001c06540b181ce02c433280f902c24aa4003866d01f6188c05281018b16125a07dce87201a50cc82240cb81963872073c007020a199433680071e3e03e40588623014a03ec084806b08ea529404b82d3090e039a07dc71724961154084849526ba20c442884810abe040429640b1800e19946c78665024603ec019800702560d240588126825700cc0038665024603ec64b81278cda4252091c0fb0066001c332812304ba40b2091c0fb0cca00cc003948b210d03ee00380fb0cca049c01c91930f5a434c3d89159024619940038e1c81f703ec12e8665000e3b5a07dc09b01ae44f424a908b0b4a1994a5280f90136188c05280fb000e19b4a8694ff2171049e12e8e4f0072118c15682b50ce64292091c4dd059103e633280f9022f001c78840f98072001c07c40fba53a03ec3fb410b98222d7a084c71702121c5c01c95030a62492c2af93b2821300e408085a5081220c442884810abe14a405494a6820302a431e40fb89e611e404b82030c320b840038c5709720f2c948874923d20a8c2cd822f0d5a022430240f9820a4e02058c7170162157c240954d22bd032e01c80ca81ef05848b38c110b0e13cc04a8477231e0d1418780950476187423981611822161c8b38c1d068a12e410640ed8092297c04a847109e649f421784af28f216fc06a862102c2161c3719426803b21dc444842f00260074365840f161e03b2078c16328d503be0bb92be81cf192c9e740cba73e3ac205dc18f29dd02de89f8370816719b40054091800e340a047c42f2a6e1724531860a802b47943778014811b4e7c7bf406f885e12bc2df9479012a222407681f30111015e58f8ad480a71d44005402d8cd603a200fc28d00490036006866d0192385401680cb003e361a016c02d0cda0032016cf090cd2003200dc295053240f2006c0cb001a014c00d80070345006e02992f70036014c0068623014a015c0328471024616240164057801a045c006803300a6001c00d80c91c26118c332803320b200f49c08c97210d014e0068053025a03a2029c66b0019013e1ef83db06110036065800c805b10cc213802d0fa100366c3800d0192007c70a402d897e12e42f1802c803f001c00f402d8bd20f7407b850c801b)) (q (ReplayFast.packedGroup 6 0x35400480e4801b13cca41400981a2002433180ca8013010c004805b01d5002603880cf09f203dc05d800d0e2e166ca3685290292055c2af801d01f20f44068825d01d2034c9d782c10f6a1f7c41d879903821cd407e8009009a4a1403e40f980b2491c06840cf80e202ec067859b017603dc07480d104ba4ebc3d683f3016a184c98680d2819f033c02140f7803603b6062804281d702ec07440d5800e033e02d80e880e3000403840cd819a281458284db15f903360668a0309aa2c02066c4cf099a282205dc045086a103a048c10b0246044c0bc809081730a1ca3b40ad803a006c09d80b4810300042838080814718440f0811880870004021408b8d320052042c001000e01c2011c0230059020e0a38134810318fc038407ba37e094203cc0851096022a038c00f008500660a180b4801f00b40078018805f197c068401981a202ec03c807b003201c4088801d006615e404080d7050a025c23c82e10b92033c3ca93d70b2a0474503808300b202e4051847925d202fc5d1802e81070964072408180e2007400c807901ae0a14019858f0af20444503946502b21004311834f0b92033c3ca8a3327ae0fc4a128747145e28dc04081ef0b7221ec441881722a61fec13e808301470ab45084083a83a02fc2ce8a1713e2286c1d883b3067a14f41eb8732810300f403e8059260e034a00cc079003a01c403d8019094e15e408880331456165438c81e30102280c142801a81030adc15a82ad143227dca238a0e80f303ac97b8117003901c603c805b00e2007400d80c50292020c019810907a2052c2bc827501024242041c22701f501e6038807900f7031400d4079803a15e40a483d10066052c06b807901d201ec1419239092a300437a886480f715e40a4814b07a207043f09159007a00fc03d4079807a4fe48f3931480e301bc0a4809b00f2035c038807d25b24bdc0744071aa1601c203cc149029e09cc05087b3220a46bc04d817101d64bdc253801d0af20f449f480e902e6006497f9303212e2a1453b84e7016a14e4a65813280e34bdc076400f805a003c037403f846e0162007c07101a200fc041800d001e00f4140803501ca184c14b825d272e0b043da87a30f32443400481df231a08cc558400f801a00f401a807901ca184c14b800f04ba4e5c3da87b10f3220c41289315066a055407c407980f202d2041c00d007a061c8c987b50f32039461e805880f3050c041403f807e01be05d80d0807f01bc063801b005a03440a4800d007a02b42ea9239092a00d40a68273232600fc3da87b10f32456407292ed0e6a0cd400480790332034c119818b09fe028c09b40ad829a020e45180e880df03440378071818e006a037c0e500b2026c0c69246801f097401a846b09d24a0c9cb800f2489008e09f80b48003008c003810902ba035404a803902a203340398477000202b41e38071010600b40378001078e02540f9834b029209d40b480b501ca1be419b815e80df0f1c23b8153031e043c27f95a529523fe42ae806f01e901c61e38049012a03dc985807082bf2bac0548a7282a3057c066815101d1057e07480cd0002035401c838902c200b40af8149262a20d43cc8001024a039489d904f066e02d20afc00101aa057c9fb4161a80203da0aec0cd00b250cc0724151a2020162093c67f252d03be001861d01dd0356066807302a10336023800081332bd450084d515f1000e04c84f90405000600e8023000e000400180d0810346b437c819f111d00162458489064253ac11c4003800602b4074808101aa04249ba807d17ee016457280e480070efc20080cd024e00b408480190af2000c05a815d01ca0a54572800502c201620aed37500f9049e084937500fa4bec0698221024b19a406540cd815a03349ba807d0036042465080e4810709e404140ab80b20784072402381a20006055863f015a0a940ae809b0532049c05d8001005a008c2e592a905065004a9c8139029204941f6805704b60392093c17f02ee15e424d8127016905fe0ae829902ee100428384a7093602ec000863f015a03541cf814902960a940728a6104b602a456c417d84be03920bbc0e9000202b422980ba82c32b740a4415d80020202093c1770a264b845dd4117a89203a2002d533022e219c00291de822f54cc13492ef10d502ae000801c807f216c8e04001807e02ec00080ab02be0a14a3280e88157011c05d8001022e02d40a980aa822f461c3dd90f5032a052201fc0ad035a000404d803f177e011a000c0ad0001020e025808280a7001c02940ef89465402051c48b02f9021e10a92410431000600d846f001a00040c1817b115d00060008086808f003401e403184f6028a011c03f003600c40114041877a0ee2019c103007900c602080950c7e197c01893ff04ae011c0a48b5b024e045c30992bf089205cc0bf81232972044c2198471068600cc3e885e30c41011e12b815b069e0a2402c80e5257e198c0bf80cb2a36034a018c03102922d6c093811702ba03bc048403180fe0f441a781830c7e0a940d6818100ae455402380308177197c084404782ee02d201fc02d003a00fc00d804302c200f402380aba5520642023c03d008e198c005404782c230448b386b30322011ca0080ab0292066c16280bb031e11c47fc919f22e1066e8c387bb21ea066605a81959096) (q (ReplayFast.packedGroup 6 0x1e42019c01f0056121c0cb85891e7e11e404b804b003213cc0638801234a22e493e873b006606e43498063228616840434033890e025c07a913f05f6019c9bb402b832e1624000802b009648e423c809700e213cc8d2841524fa1cec2e2402b800203a4026805a803f16240cb935b003301c4000c0190002019c0358197113646ac2c493268003065c04b92bb000213cc15f8d4c8003065c06a84790002006444d85890e7a11542ab8a630ca217d42f7840c8033001c06580178cd20422000c0c7000e01dc00b8019024e204c00081db03ae4f7c012400188f2031c06a80010032005c10280070e4a1ad43408679024e204c37a8091019200f403b801f0abe00ca00fc077003e0dc4145401f803e01d200cc017018e065c003889b0b1213ec409801901b9007e0e78024803301dc1f181d7003d005e00b85890e7a1e2200bc0cb018e000400c801703b6074c5464017818e000400c820508f202440038077002e0524146816f14e21dbc5284017840a11e40008091018e001c03b8017074a07540de8144802f4aec04f864d018e0004102847901220354003828b0ba2181410383a303aa0692000c20501aa001c95d829d032e530c06392d109fe528406f8c2d002e00ac071803f000204e40c695a5006a031ca61819725760a7410292d109fe528406f8c2d007e00040c6813925ae038c015913b01aa001c02283a90e4a204c35480c701aa065ca61820509fe5284003807708f222cc07a855503b20332022c2d9051d00fe0e9804f23ca5692000c4ff185a4b4495d819729860814a5080df25ae44ec06a80c7000e025c00081d5057e482a000c30b09fe5284071802b002e037c08d80770a6656948f28001006b0a2c1c191430436085a000c34f035a294451c83ad00021f643ed8805104e0f6401a87250d6a204c3548a4d14aa29640e5877113da076452b403594a20ea452d929f0eca296200cc01b003200b2019c01b006a43b43d99105016a52b40164031aa12095c9d781070f62115441881f70c69000e0018007001a010c01880c725520a0c09c801d01a2039405a8613066e0f4412d829702d601ea018c06f001a000c01981ad069e02040168045006201cc1c4818107a201fc01f805713ba0fb4862871700ba02a44fd8a0b06ba033c345887080bb06b40414057801a01fc01883d1000606b402280730302015c054881a80af01cc0d691b4808b040c018403f801a01fc1e8800700060e241a78033010200b40c0928d05ce07ec16f86790cfe19ec17882ef06960a8c02b8045007e02a4947403fa9ea0392001c0850006009e38b8005804e032a001c043018e00341a7806d000a056c01994bf049e522400140058086531427c815b08f206740d380a702660f0c04540038086031ca5f80c5016600341a7815b255213e409e9559298a00cc003936b0b26022423a8003000a186c30c84ab0d5a0234a5b9361022a0f3c01f815b296e05cc02180c70166157c006801d0062040c0df87e323f100fe01f805d046e019201fc03f006102367fc8a3f022902261a784370326473c8f283c3078a030c226924a80df010c063801c8067001c0388089006601bc2938389017a553a037c5c927ad00ce02180c7003a010c06280c70222003495480310066060403740898086001c03880c7001a0d3c04a815b00da13e45b285c9011249f431a849d249603043858521043e449c09991e505de512c55f80ca8113001c038815b09f22d9425184a10c3618640c4406388ea52945ac400d801a01240a48285276e0212006c00d02921c3430d8312801b010c04a808502920a149db940102ca1c8c00b80130112018c006953501350226225844d285202240574063810a052414293b70026005c02180c7018a1c8c0b29401000e0234a5f80ff26822adc0889227017e2ee40508063263e02643258436813302641568b13162a135450640638e460594a008043018e0a141d4832500c50286a438148811b0524391808d0c79026e04883a7074a1aec1724091a83a0d341e280c2811b052439180ae8113080c060813081070024037c059046e27ac004807302220d3c9f59183195a0f440048103069e27bc509837506b6287443c8a14808b023414b80a4801300f402180970012028c037800708f6016c52280e90106011405e80ee808b010c02f8083025206b4003805b01d20114522847b0012125433e83f1023a05b401681090af209dc05084e301c21ed427380d30f32067404781a701ca121c044829104ca12a402c86bb0121020e05e8083000e002424a802d016a04242bc84eb04ee138a041c043000e016c0749375148a025c0048b0f035a026c056808301421eb442280b500fa084c069406f807a01bc07480a3001212540bd913c80df01bc97b803c814703dc01e40918c220944978833503be530411e8216810709dc0484041808211fa018c03d0062020a043c28d010d020e02c80a30086017c1a78083021a03a2051c0ed0075020e0768009092a020c00d403b84e6096c096400b810a002a018c03d00860314004826d092a006c0a38031026a03a2018c26d003600c497b81088063051c01d80310f6a45dc3f68799016200ec05180e48163010c311805b016203a2040c0e90102010c068800700b5033e4fe922313fd00e63118038809b166c038400180020612004c0bb0086) (ReplayFast.packedGroup 5 0x1035a000c0044001800a001c00e80010015000e001803a800f001404280168007000c0074005801a001c01d8005001d00360008039000a0422003c047003d00160028007001a058c5718100801b0074003834f001a0042003c007035a000c008c03b0011001e003801d0b160012003c027000e1b140018011148e17241ca949724e2012c999860129bd0046001801b004e00c40744007800a000c003858b0049001e38b878926a6027400180070022008400a85bb0171004600180070002560c01d804102ce006401a400f80de0424072803d005603a4092802f007e002405e83890022014c00980b5266e003c24a802d004615e4289886710da45648f18736802301640558039001208dc01b80e70126004c05a803300fa0fd402a82cd0f461e9c01487e921ea00448d785a90b5e07f4a68938501b603640908293023e309418681ba807f040c004403d82fa042201dc07301ad006600c803c805308dc01d400f8052003a01dc03717ea43744394035834e010a007c00f2a5100ce45980428057016c021402988f6010a00cc05f00850056007874f0dd205d2009c00f00860c4423c84ff033a4644968800100b603a400980ef0176005406b8049297e52e432c93fe802b010c0ce8479000229fca6280c28027010c000831100b603a427f819d08f2023c00c8049116603d4a9a813702b200547fc82ff053e44fc0099478804b035c039801f8012007200cc0430622000427f808f00b603a400c8a630176035a00cc0430002067453f84ff011e0c4402d80e9116603d4a9a8137003e006459d85950f1608040b8401f8716496a00cc043001e000427f819d057e29fa009c6530be21052007c0970085000602180010026141c0074013804a007c0008479012e00a400c84f30b0e1fdc93e86e90e920bfca3d801300d646a489f84150a5203c42e48ae0805300a400f8001018e04bc331812a805300943638029003e000423c8097005601aca3d87490d1619ec3448071058600d2015c0c9007a007c000802b003e00cc01ac05b00d203ca019c7f70962007c00080250dda53b49e5814904e6050457887b50f5a1e6441c80d1292a01e2015c1050cc602da012c001004900a600f800105ee1a343a48025a53a01c200fc479000201c42c48197234a007c0e9868322cd007e23c800100e213cc9d38197018e00ac0a4803b0b1246947fc801f050e00a44c5802b003e504c063814900760a1c2c493f1004900a603a8051039e00a429380248057065c0008071018e007c0b1871b07c64dc49e580612831007e019802b003e00040388ab9228a1acc27985890576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32075 : (runProg 6 (evenMask 217) (s32075,get4 s32075 0) p32075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h72 h74 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7555,(R u1 Z3 1)⟩,⟨Z908,(R Z4956 u36 36),Z908,Z908⟩,⟨Z1712,(R (R Z6228 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u116 Z2693 116),Z7034,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u72 Z174 72),Z3780,(R Z7775 u104 104),(R u72 Z174 72)⟩,⟨Z1139,(R Z5154 u36 36),Z1139,Z1139⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6550,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z7165,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4200,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1389 91),Z5478,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R (R Z6761 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3182,(R (R Z7263 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z739,(R Z4476 u36 36),Z739,Z739⟩,⟨Z1530,(R (R Z6034 u10 10) u74 74),Z1530,Z1530⟩,⟨(R u44 Z2453 44),(R (R Z6906 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3302,(R Z7421 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3603,(R Z7595 u85 85),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R Z5012 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z6310,Z1791,Z1791⟩,⟨(R Z2748 u85 85),Z7057,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3841,(R Z7810 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5224,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2148,Z6598,Z2148,Z2148⟩,⟨(R u57 Z2953 57),(R (R Z7188 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z630,(R Z4276 u36 36),Z630,Z630⟩,⟨(R u91 Z1422 91),Z5606,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R Z6807 u85 85),Z2367,Z2367⟩,⟨Z3203,Z7296,Z3203,Z3203⟩⟩,⟨⟨Z770,Z4548,Z770,Z770⟩,⟨Z1547,(R Z6072 u104 104),Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z6931,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3351,Z7458,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7624 u85 85),(R u65 Z62 65)⟩,⟨(R u116 Z1025 116),Z5072,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1882 37),(R Z6370 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2811 56),Z7086,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u72 Z335 72),Z3885,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5375 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6708,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7210 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z679,(R Z4330 u36 36),Z679,Z679⟩,⟨Z1476,Z5752,Z1476,Z1476⟩,⟨Z2403,Z6846,Z2403,Z2403⟩,⟨Z3247,Z7351,Z3247,Z3247⟩⟩,⟨⟨(R Z803 u8 8),Z4624,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6134,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2571 116),(R Z6961 u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3388,Z7487,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7745 u104 104),(R u65 Z116 65)⟩,⟨Z1100,Z5106,Z1100,Z1100⟩,⟨(R u37 Z1961 37),(R Z6438 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2867 56),Z7136,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6738,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3132 121),(R (R Z7242 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z4404,Z712,Z712⟩,⟨Z1509,Z5968,Z1509,Z1509⟩,⟨(R u44 Z2436 44),Z6881,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u56 Z3275 56),Z7400,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u1 Z836 1),Z4704,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1645,(R (R (R Z6184 u10 10) u74 74) u85 85),Z1645,Z1645⟩,⟨(R u116 Z2621 116),Z7000,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3471,Z7526,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3569,Z7564,(R u1 Z10 1)⟩,⟨Z921,Z4963,Z921,Z921⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6242 u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7038 u10 10) u74 74),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3787,Z7786,(R u72 Z186 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5171,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z6562,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4224,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1393 91),Z5491,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,Z6770,Z2341,Z2341⟩,⟨Z3188,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z751,Z4504,Z751,Z751⟩,⟨Z1535,Z6048,Z1535,Z1535⟩,⟨Z2471,(R (R Z6911 u10 10) u74 74),Z2471,Z2471⟩,⟨(R Z3311 u120 120),Z7438,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7600 u85 85),(R u65 Z30 65)⟩,⟨(R u91 Z971 91),Z5021,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,(R Z6320 u104 104),Z1814,Z1814⟩,⟨(R u56 Z2766 56),Z7065,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3861,(R Z7817 u104 104),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),Z5315,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6626 u104 104),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u91 Z1426 91),Z5661,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2376 u102 102),(R Z6812 u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3207,Z7304,Z3207,Z3207⟩⟩,⟨⟨Z774,(R Z4564 u36 36),Z774,Z774⟩,⟨Z1552,Z6084,Z1552,Z1552⟩,⟨Z2548,(R Z6938 u104 104),Z2548,Z2548⟩,⟨Z3357,(R Z7463 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7691,(R u65 Z68 65)⟩,⟨(R u116 Z1035 116),Z5081,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1894 101),Z6396,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2843,Z7094,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z384 72),Z4072,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5390,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R (R Z6714 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7216 u10 10) u74 74) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z686,Z4344,Z686,Z686⟩,⟨Z1496,(R Z5771 u36 36),Z1496,Z1496⟩,⟨Z2415,Z6853,Z2415,Z2415⟩,⟨Z3259,(R Z7362 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z809,Z4644,Z809,Z809⟩,⟨(R u91 Z1596 91),Z6158,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2579 116),(R Z6966 u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3437,(R Z7492 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z7756,(R u65 Z126 65)⟩,⟨Z1104,Z5120,Z1104,Z1104⟩,⟨(R u37 Z1971 37),(R Z6448 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7142,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4144,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1368 27),Z5447,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2278 37),Z6746,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),(R (R Z7247 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4424,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1513,(R Z5978 u85 85),Z1513,Z1513⟩,⟨(R u44 Z2440 44),Z6887,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u56 Z3279 56),Z7405,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u65 Z866 65),Z4732,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u88 88),(R (R Z6198 u10 10) u74 74),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2630 116),Z7006,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3489,(R Z7531 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7579 u85 85),(R u1 Z18 1)⟩,⟨Z930,Z4972,Z930,Z930⟩,⟨(R Z1761 u102 102),Z6282,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2710 37),(R (R Z7043 u10 10) u74 74),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,Z7794,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨(R u121 Z2109 121),(R Z6570 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4252,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1397 27),Z5536,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),(R Z6785 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3195,(R (R Z7281 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨Z1539,Z6060,Z1539,Z1539⟩,⟨(R Z2485 u104 104),(R (R Z6916 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3316 u120 120),(R Z7445 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z7606 u85 85) u104 104),(R u65 Z34 65)⟩,⟨Z985,Z5033,Z985,Z985⟩,⟨Z1848,Z6348,Z1848,Z1848⟩,⟨Z2788,Z7071,Z2788,Z2788⟩⟩,⟨⟨(R Z322 u8 8),Z3874,Z7840,(R Z322 u8 8)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5320,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R Z7200 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z666,Z4312,Z666,Z666⟩,⟨(R u91 Z1430 91),(R Z5714 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u102 102),Z6829,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3211,Z7311,Z3211,Z3211⟩⟩,⟨⟨Z783,(R Z4584 u36 36),Z783,Z783⟩,⟨(R u27 Z1565 27),Z6100,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,(R Z6946 u85 85),Z2560,Z2560⟩,⟨Z3375,Z7474,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R Z7733 u104 104),(R u1 Z90 1)⟩,⟨Z1066,Z5091,Z1066,Z1066⟩,⟨(R u101 Z1898 101),(R Z6408 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2853 u120 120),(R Z7106 u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4088,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1329,Z5400,Z1329,Z1329⟩,⟨(R u44 Z2229 44),(R Z6723 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u116 Z3089 116),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R Z696 u10 10),Z4368,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1501,Z5820,Z1501,Z1501⟩,⟨Z2427,(R Z6860 u104 104),Z2427,Z2427⟩,⟨Z3264,(R Z7371 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z815,Z4662,Z815,Z815⟩,⟨(R u24 Z1620 24),Z6168,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2583 116),Z6983,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3447,(R Z7498 u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z139,Z3752,Z7761,Z139⟩,⟨(R u24 Z1108 24),Z5135,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1995 101),Z6510,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),(R Z7149 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4156,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z5458,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),(R (R Z6750 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),(R (R Z7252 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4440,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1517,Z5994,Z1517,Z1517⟩,⟨Z2444,Z6895,Z2444,Z2444⟩,⟨Z3283,Z7410,Z3283,Z3283⟩⟩,⟨⟨Z887,Z4930,Z887,Z887⟩,⟨(R Z1658 u88 88),(R (R (R Z6204 u10 10) u74 74) u104 104),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u116 Z2676 116),(R Z7015 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3517,Z7538,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7589 u85 85) u104 104),(R u65 Z22 65)⟩,⟨Z934,Z5003,Z934,Z934⟩,⟨(R Z1786 u36 36),Z6296,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2732 101),(R (R Z7048 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3835,(R Z7805 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1158 24),Z5201,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2122,Z6583,Z2122,Z2122⟩,⟨(R u57 Z2949 57),(R (R Z7183 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4260,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),(R Z5588 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),Z6800,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3199,(R (R Z7286 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z760,Z4532,Z760,Z760⟩,⟨Z1543,Z6068,Z1543,Z1543⟩,⟨(R u57 Z2499 57),Z6923,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3326,Z7451,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R (R Z7611 u85 85) u104 104),(R u1 Z39 1)⟩,⟨Z1003,Z5058,Z1003,Z1003⟩,⟨(R u37 Z1878 37),Z6362,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7079,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3880,Z7848,(R u72 Z331 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5352,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2207,Z6680,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R (R Z7205 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨Z1456,Z5736,Z1456,Z1456⟩,⟨Z2392,(R Z6840 u104 104),Z2392,Z2392⟩,⟨Z3239,(R (R Z7324 u85 85) u104 104),Z3239,Z3239⟩⟩,⟨⟨Z790,Z4600,Z790,Z790⟩,⟨(R u27 Z1572 27),Z6110,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2564 u52 52),Z6953,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3382,Z7480,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,Z7739,(R u1 Z101 1)⟩,⟨(R u24 Z1096 24),Z5099,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6418 u85 85) u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2857 u120 120),Z7131,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1346,Z5422,Z1346,Z1346⟩,⟨(R u44 Z2236 44),Z6729,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,(R (R (R Z7226 u10 10) u74 74) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z705,(R Z4382 u36 36),Z705,Z705⟩,⟨Z1505,Z5954,Z1505,Z1505⟩,⟨Z2432,Z6871,Z2432,Z2432⟩,⟨(R u56 Z3269 56),(R Z7376 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u72 Z821 72),Z4684,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1629,(R (R Z6178 u10 10) u74 74),Z1629,Z1629⟩,⟨Z2592,Z6995,Z2592,Z2592⟩,⟨Z3463,Z7516,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3763,(R Z7770 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z1112,Z5141,Z1112,Z1112⟩,⟨(R u101 Z1999 101),Z6534,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),Z7160,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4180,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),(R Z5470 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),(R (R Z6755 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3178,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z728,Z4464,Z728,Z728⟩,⟨Z1526,Z6020,Z1526,Z1526⟩,⟨(R u44 Z2448 44),(R (R Z6901 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3294,(R (R Z7415 u85 85) u104 104),Z3294,Z3294⟩⟩,⟨⟨Z898,Z4945,Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6224 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2683 116),Z7026,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3525,(R Z7544 u104 104),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7556,(R u1 Z5 1)⟩,⟨Z910,Z4957,Z910,Z910⟩,⟨Z1732,(R (R Z6230 u10 10) u74 74),Z1732,Z1732⟩,⟨(R (R u116 Z2694 116) u120 120),Z7035,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3783,Z7782,(R u72 Z180 72)⟩,⟨Z1140,(R Z5155 u36 36),Z1140,Z1140⟩,⟨(R u57 Z2067 57),Z6552,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z7170,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4204,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1390 91),Z5481,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R (R Z6762 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3184,(R (R Z7264 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z747,Z4480,Z747,Z747⟩,⟨Z1531,(R (R Z6036 u10 10) u74 74),Z1531,Z1531⟩,⟨Z2455,(R (R Z6907 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3303,(R Z7422 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7596 u85 85),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),(R Z5013 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z6312,Z1811,Z1811⟩,⟨Z2753,Z7059,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z7811 u104 104),(R Z272 u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5261,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2160,Z6600,Z2160,Z2160⟩,⟨(R u57 Z2954 57),(R (R (R Z7189 u10 10) u74 74) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z639,Z4280,Z639,Z639⟩,⟨(R u91 Z1423 91),(R Z5615 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R Z6808 u85 85),Z2368,Z2368⟩,⟨Z3204,Z7297,Z3204,Z3204⟩⟩,⟨⟨Z771,Z4552,Z771,Z771⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨Z2537,Z6932,Z2537,Z2537⟩,⟨Z3352,Z7459,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7631 u85 85),(R u65 Z64 65)⟩,⟨Z1029,Z5073,Z1029,Z1029⟩,⟨(R u37 Z1883 37),(R Z6372 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2813 56),Z7090,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z352,Z4052,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5382,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),Z6710,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7212 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z680,(R Z4332 u36 36),Z680,Z680⟩,⟨Z1483,(R Z5754 u36 36),Z1483,Z1483⟩,⟨Z2404,(R Z6848 u104 104),Z2404,Z2404⟩,⟨Z3251,Z7353,Z3251,Z3251⟩⟩,⟨⟨(R u72 Z805 72),Z4628,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1590 91),(R Z6138 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R Z6962 u85 85),Z2574,Z2574⟩,⟨Z3390,Z7488,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R Z7746 u104 104),(R u65 Z117 65)⟩,⟨Z1101,Z5115,Z1101,Z1101⟩,⟨(R u37 Z1962 37),(R Z6440 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R Z7137 u104 104),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),Z5441,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6740 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3136 121),(R (R Z7243 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,Z4412,Z713,Z713⟩,⟨Z1510,Z5970,Z1510,Z1510⟩,⟨Z2437,Z6882,Z2437,Z2437⟩,⟨Z3276,Z7401,Z3276,Z3276⟩⟩,⟨⟨(R u1 Z842 1),Z4708,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1648,(R (R Z6190 u10 10) u74 74),Z1648,Z1648⟩,⟨(R u116 Z2623 116),(R Z7001 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3472,Z7528,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7565,(R u1 Z15 1)⟩,⟨Z922,Z4964,Z922,Z922⟩,⟨(R Z1737 u38 38),Z6250,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7039 u10 10) u74 74),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z191,Z3791,Z7788,Z191⟩,⟨(R (R Z1144 u85 85) u88 88),Z5175,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6564,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z596,Z4228,Z596,Z596⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨Z2342,(R Z6771 u104 104),Z2342,Z2342⟩,⟨Z3192,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z752,Z4508,Z752,Z752⟩,⟨Z1536,(R Z6050 u85 85),Z1536,Z1536⟩,⟨Z2477,(R (R Z6912 u10 10) u74 74),Z2477,Z2477⟩,⟨(R Z3312 u120 120),Z7439,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7602 u85 85),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z6338,Z1815,Z1815⟩,⟨(R u56 Z2768 56),Z7066,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z298 u102 102),Z3864,Z7834,(R Z298 u102 102)⟩,⟨(R u24 Z1202 24),Z5316,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6628 u104 104),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,Z4296,Z644,Z644⟩,⟨(R u91 Z1427 91),(R Z5670 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u102 102),(R Z6815 u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3208,Z7306,Z3208,Z3208⟩⟩,⟨⟨Z775,(R Z4568 u36 36),Z775,Z775⟩,⟨(R u27 Z1554 27),Z6092,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,Z6940,Z2551,Z2551⟩,⟨Z3359,(R Z7465 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,Z7695,(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z5088,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1895 101),Z6398,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2847,(R Z7097 u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z390 72),Z4077,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5394,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2224 44),(R Z6718 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7217 u10 10) u74 74) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z687,Z4348,Z687,Z687⟩,⟨(R Z1498 u85 85),Z5789,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2416,Z6855,Z2416,Z2416⟩,⟨Z3260,Z7364,Z3260,Z3260⟩⟩,⟨⟨(R u72 Z811 72),Z4648,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1597 91),Z6160,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2580 116),(R Z6968 u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3441,(R (R Z7493 u85 85) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,Z7757,(R u65 Z127 65)⟩,⟨Z1105,Z5127,Z1105,Z1105⟩,⟨(R u37 Z1972 37),Z6494,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7144,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,⟨(R u27 Z1377 27),Z5452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6747,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),(R (R Z7248 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4428,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1514,Z5986,Z1514,Z1514⟩,⟨(R u44 Z2441 44),Z6891,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3280,Z7406,Z3280,Z3280⟩⟩,⟨⟨(R u65 Z872 65),Z4905,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1655,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1655,Z1655⟩,⟨Z2632,Z7008,Z2632,Z2632⟩,⟨Z3491,Z7533,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R Z7582 u85 85),(R u65 Z19 65)⟩,⟨Z931,Z4980,Z931,Z931⟩,⟨Z1762,Z6286,Z1762,Z1762⟩,⟨(R u37 Z2716 37),(R (R Z7044 u10 10) u74 74),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3823,Z7795,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1149 24),Z5193,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2112,(R Z6572 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4253,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),(R Z5543 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),Z6796,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,(R (R Z7282 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z757,Z4524,Z757,Z757⟩,⟨Z1540,Z6062,Z1540,Z1540⟩,⟨(R (R Z2486 u104 104) u108 108),Z6917,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3317,Z7447,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R Z7607 u85 85) u104 104),Z35⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨(R u116 Z1854 116),(R Z6350 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2797,Z7072,Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z3875,Z7841,(R Z323 u8 8)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5330 u36 36),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2175 44),Z6666,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2978 121),(R (R Z7201 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z668,Z4314,Z668,Z668⟩,⟨Z1446,Z5718,Z1446,Z1446⟩,⟨Z2382,Z6830,Z2382,Z2382⟩,⟨Z3233,(R Z7312 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z784,(R Z4588 u36 36),Z784,Z784⟩,⟨(R u27 Z1566 27),(R (R Z6102 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2561,Z6949,Z2561,Z2561⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,Z7735,(R u1 Z91 1)⟩,⟨Z1067,(R Z5092 u36 36),Z1067,Z1067⟩,⟨(R u101 Z1899 101),(R Z6410 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2854 u120 120),Z7118,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4092,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R Z1330 u10 10),Z5419,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2230 44),Z6725,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u116 Z3093 116),(R (R (R Z7222 u10 10) u74 74) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z699,Z4372,Z699,Z699⟩,⟨Z1502,Z5850,Z1502,Z1502⟩,⟨Z2429,(R Z6861 u104 104),Z2429,Z2429⟩,⟨Z3265,(R Z7372 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u72 Z817 72),Z4664,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u24 Z1621 24),(R (R Z6170 u10 10) u74 74),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2585,Z6986,Z2585,Z2585⟩,⟨Z3449,(R Z7499 u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3753,Z7766,Z141⟩,⟨(R u24 Z1109 24),Z5136,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1996 101),Z6512,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),(R Z7150 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4160,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5462,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6751 u10 10) u74 74) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R (R Z7254 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨Z1518,Z5996,Z1518,Z1518⟩,⟨Z2445,Z6896,Z2445,Z2445⟩,⟨(R u56 Z3284 56),(R Z7412 u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z892,Z4937,Z892,Z892⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6210 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2677 116),Z7022,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3519,(R Z7540 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R Z7591 u85 85),(R u65 Z23 65)⟩,⟨Z935,Z5005,Z935,Z935⟩,⟨(R Z1787 u36 36),(R Z6298 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2734 101),(R (R Z7050 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,Z3837,(R Z7806 u104 104),Z247⟩,⟨Z1164,Z5208,Z1164,Z1164⟩,⟨(R u44 Z2128 44),Z6590,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2950 57),(R (R Z7185 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4264,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5596,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2358,Z6801,Z2358,Z2358⟩,⟨Z3200,(R (R Z7290 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z764,Z4536,Z764,Z764⟩,⟨Z1544,(R Z6069 u104 104),Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R Z6924 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3328,Z7452,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z7618 u85 85),(R u1 Z41 1)⟩,⟨(R Z1013 u52 52),Z5059,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1879 37),Z6364,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),Z7080,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u72 Z332 72),Z3881,Z7852,(R u72 Z332 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5365,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2209,Z6682,Z2209,Z2209⟩,⟨(R u121 Z2982 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,Z4324,Z673,Z673⟩,⟨Z1461,Z5737,Z1461,Z1461⟩,⟨Z2398,Z6842,Z2398,Z2398⟩,⟨Z3240,(R Z7330 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R Z798 u8 8),Z4604,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6118 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u52 52),Z6954,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3384,Z7481,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7740,(R u1 Z103 1)⟩,⟨(R u24 Z1097 24),Z5100,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1958,(R (R Z6420 u85 85) u104 104),Z1958,Z1958⟩,⟨Z2858,Z7132,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1348,Z5431,Z1348,Z1348⟩,⟨(R u44 Z2239 44),Z6730,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),(R (R Z7238 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z706,(R Z4384 u36 36),Z706,Z706⟩,⟨Z1506,(R (R Z5962 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2433,Z6872,Z2433,Z2433⟩,⟨Z3271,Z7387,Z3271,Z3271⟩⟩,⟨⟨(R u72 Z823 72),Z4688,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1635,(R (R Z6180 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2594,Z6996,Z2594,Z2594⟩,⟨Z3465,Z7519,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3775,(R Z7771 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨Z1115,Z5142,Z1115,Z1115⟩,⟨(R u101 Z2000 101),Z6536,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),Z7161,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4184,Z560,Z560⟩,⟨(R u91 Z1385 91),(R Z5471 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3179,(R (R Z7259 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨Z1527,Z6022,Z1527,Z1527⟩,⟨Z2449,(R (R Z6902 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3296,(R Z7417 u85 85),Z3296,Z3296⟩⟩,⟨⟨Z901,Z4953,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6225 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2687 116),Z7028,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3534,(R Z7545 u104 104),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7558,(R u1 Z6 1)⟩,⟨Z914,Z4958,Z914,Z914⟩,⟨(R (R Z1733 u36 36) u38 38),Z6234,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7036,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u72 Z184 72),Z3784,Z7784,(R u72 Z184 72)⟩,⟨Z1141,Z5158,Z1141,Z1141⟩,⟨Z2086,Z6558,Z2086,Z2086⟩,⟨(R u121 Z2936 121),Z7171,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 Z584 44),Z4212,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1391 91),Z5485,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R (R Z6763 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3186,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z748,Z4488,Z748,Z748⟩,⟨Z1533,Z6040,Z1533,Z1533⟩,⟨Z2464,(R (R Z6908 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3306,Z7434,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7597 u85 85) u104 104),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),(R Z5014 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,Z6314,Z1812,Z1812⟩,⟨(R u56 Z2754 56),(R Z7060 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u72 Z284 72),Z3858,(R Z7815 u104 104),(R u72 Z284 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5313,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2164 u108 108),(R Z6622 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7191 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R u91 Z1424 91),Z5656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,(R Z6809 u85 85),Z2371,Z2371⟩,⟨Z3205,(R Z7299 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z772,(R Z4556 u36 36),Z772,Z772⟩,⟨Z1550,Z6080,Z1550,Z1550⟩,⟨Z2541,Z6935,Z2541,Z2541⟩,⟨Z3353,Z7460,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7632 u85 85),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z5076,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1885 37),Z6378,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2815 56),Z7092,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4060,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5383,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),Z6712,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7213 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4336,Z681,Z681⟩,⟨(R Z1494 u85 85),(R Z5761 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2411,Z6850,Z2411,Z2411⟩,⟨Z3257,(R Z7354 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z806,Z4632,Z806,Z806⟩,⟨(R u91 Z1591 91),(R Z6140 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,(R (R Z6963 u85 85) u104 104),Z2577,Z2577⟩,⟨Z3403,(R Z7490 u85 85),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R Z7747 u104 104),(R u65 Z118 65)⟩,⟨Z1102,Z5116,Z1102,Z1102⟩,⟨(R u37 Z1969 37),(R Z6442 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7139,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R Z455 u74 74),Z4136,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),Z5443,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6742,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3137 121),(R (R Z7245 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,Z4416,Z717,Z717⟩,⟨Z1511,Z5974,Z1511,Z1511⟩,⟨Z2438,Z6883,Z2438,Z2438⟩,⟨Z3277,Z7402,Z3277,Z3277⟩⟩,⟨⟨(R u1 Z849 1),Z4724,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1651,(R (R Z6194 u10 10) u74 74),Z1651,Z1651⟩,⟨(R u116 Z2626 116),Z7003,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3473,Z7529,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z7566,(R u1 Z16 1)⟩,⟨Z926,(R Z4969 u36 36),Z926,Z926⟩,⟨(R Z1759 u102 102),Z6254,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,(R (R (R Z7040 u10 10) u74 74) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3792,Z7789,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5176,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6566,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨(R u27 Z1395 27),Z5510,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z6776,Z2345,Z2345⟩,⟨Z3193,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3193,Z3193⟩⟩,⟨⟨Z753,Z4512,Z753,Z753⟩,⟨Z1537,(R Z6052 u85 85),Z1537,Z1537⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6914 u10 10) u74 74),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3314 u120 120),Z7442,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7603 u85 85),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z5026,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,Z6342,Z1817,Z1817⟩,⟨(R Z2778 u38 38),Z7068,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3866,Z7835,Z300⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5317 u36 36),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2168 u74 74),Z6654,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2975 121),(R (R Z7196 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z647,Z4304,Z647,Z647⟩,⟨(R u91 Z1428 91),(R Z5709 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u102 102),(R Z6816 u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3209,Z7309,Z3209,Z3209⟩⟩,⟨⟨Z777,(R Z4572 u36 36),Z777,Z777⟩,⟨(R u27 Z1559 27),Z6094,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,Z6944,Z2558,Z2558⟩,⟨Z3372,(R Z7466 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7699,Z88⟩,⟨Z1063,Z5089,Z1063,Z1063⟩,⟨(R u101 Z1896 101),Z6400,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2850,(R (R Z7099 u85 85) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4080,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1307,Z5397,Z1307,Z1307⟩,⟨(R u44 Z2226 44),Z6721,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3052,(R (R (R Z7218 u10 10) u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z691,Z4360,Z691,Z691⟩,⟨(R Z1499 u85 85),Z5793,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,(R Z6857 u104 104),Z2418,Z2418⟩,⟨Z3262,Z7365,Z3262,Z3262⟩⟩,⟨⟨(R u72 Z812 72),Z4652,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1598 91),Z6162,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2581 116),(R Z6970 u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3443,(R Z7495 u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,Z7758,(R u65 Z129 65)⟩,⟨(R u24 Z1106 24),(R Z5128 u36 36),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1973 37),Z6496,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u24 Z2879 24) 56),(R Z7146 u104 104),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4150 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),(R Z5454 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),(R (R Z6748 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3144 121),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z721,(R Z4432 u36 36),Z721,Z721⟩,⟨Z1515,Z5990,Z1515,Z1515⟩,⟨(R u44 Z2442 44),Z6892,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3281 56),Z7408,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z878 u85 85),Z4906,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1656 u88 88),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2646,(R Z7010 u104 104),Z2646,Z2646⟩,⟨Z3495,Z7534,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R Z7586 u85 85),(R u65 Z20 65)⟩,⟨Z932,Z4991,Z932,Z932⟩,⟨(R Z1763 u102 102),Z6288,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 Z2720 37),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3829,Z7796,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1151 24),Z5194,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2117,Z6578,Z2117,Z2117⟩,⟨Z2946,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4255,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),(R Z5548 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z6797,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3197,(R (R Z7284 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z758,Z4526,Z758,Z758⟩,⟨Z1541,Z6064,Z1541,Z1541⟩,⟨(R (R Z2487 u104 104) u108 108),Z6921,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3319,Z7448,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z7609 u85 85) u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z995 24),Z5039,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u116 Z1860 116),Z6358,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7073,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3876,Z7842,(R Z324 u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5340,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2179 44),Z6668,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,Z4316,Z669,Z669⟩,⟨Z1447,Z5725,Z1447,Z1447⟩,⟨Z2388,Z6833,Z2388,Z2388⟩,⟨Z3234,Z7314,Z3234,Z3234⟩⟩,⟨⟨Z787,Z4592,Z787,Z787⟩,⟨(R u27 Z1570 27),(R (R Z6104 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2562 u52 52),Z6950,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3378,Z7477,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,Z7736,(R u1 Z92 1)⟩,⟨Z1068,Z5093,Z1068,Z1068⟩,⟨(R u101 Z1901 101),(R Z6412 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2855 u120 120),Z7128,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4096,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R Z1331 u10 10),Z5420,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2233 44),Z6726,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u116 Z3096 116),(R (R (R Z7224 u10 10) u74 74) u85 85),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z700,Z4376,Z700,Z700⟩,⟨Z1503,Z5851,Z1503,Z1503⟩,⟨Z2430,(R Z6862 u104 104),Z2430,Z2430⟩,⟨(R u56 Z3266 56),(R Z7374 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u72 Z818 72),Z4668,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u24 Z1623 24),(R (R Z6174 u10 10) u74 74),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2586,Z6992,Z2586,Z2586⟩,⟨Z3452,Z7512,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3754,Z7767,(R Z162 u8 8)⟩,⟨(R u24 Z1110 24),(R Z5138 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1997 101),Z6526,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2923 57),(R Z7151 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R Z5465 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R (R Z6753 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R (R Z7255 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z725,Z4452,Z725,Z725⟩,⟨Z1519,Z6008,Z1519,Z1519⟩,⟨(R u44 Z2446 44),Z6898,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3291,(R Z7413 u85 85),Z3291,Z3291⟩⟩,⟨⟨Z894,Z4939,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6214 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2681 116),Z7024,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3522,(R Z7541 u104 104),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R Z7592 u85 85),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z5010,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1788 u36 36),Z6306,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),(R (R Z7051 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3839,(R Z7807 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,Z5215,Z1193,Z1193⟩,⟨(R u44 Z2131 44),Z6592,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2951 57),(R (R Z7186 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨Z1420,Z5601,Z1420,Z1420⟩,⟨Z2361,Z6803,Z2361,Z2361⟩,⟨Z3201,(R (R Z7291 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z765,Z4542,Z765,Z765⟩,⟨Z1545,(R Z6070 u104 104),Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z6926,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3337,(R Z7453 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7621 u85 85),(R u1 Z42 1)⟩,⟨Z1018,Z5065,Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z6366,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7081,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z333 72),Z3882,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5366,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,Z6704,Z2211,Z2211⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z674,Z4326,Z674,Z674⟩,⟨Z1467,Z5750,Z1467,Z1467⟩,⟨Z2401,Z6843,Z2401,Z2401⟩,⟨Z3245,Z7343,Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),Z4612,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z6126,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2568 116),Z6956,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3385,Z7482,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7742 u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),Z5101,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1959 37),(R Z6426 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2862 56),Z7134,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4116,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1351,Z5432,Z1351,Z1351⟩,⟨(R u44 Z2242 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),(R (R Z7239 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z707,Z4388,Z707,Z707⟩,⟨Z1507,(R (R Z5964 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2434,Z6873,Z2434,Z2434⟩,⟨(R u56 Z3272 56),Z7395,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨Z1642,(R (R (R Z6181 u10 10) u74 74) u85 85),Z1642,Z1642⟩,⟨(R Z2615 u52 52),Z6998,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3469,Z7522,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3776,(R Z7773 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1120,Z5145,Z1120,Z1120⟩,⟨(R Z2009 u104 104),(R Z6538 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2932 121),Z7162,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨(R u91 Z1387 91),Z5473,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3180,(R (R Z7260 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z732,Z4470,Z732,Z732⟩,⟨Z1528,Z6026,Z1528,Z1528⟩,⟨Z2450,(R (R Z6903 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3297,(R Z7418 u85 85),Z3297,Z3297⟩⟩,⟨⟨Z904,Z4954,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6226 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2688 116),Z7029,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z7559,(R u1 Z9 1)⟩,⟨Z920,Z4959,Z920,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),Z6238,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7037 u10 10) u74 74),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3786,Z7785,(R u72 Z185 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5165,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z6560,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7172,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4216 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1392 91),Z5488,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,Z6765,Z2329,Z2329⟩,⟨Z3187,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3187,Z3187⟩⟩,⟨⟨Z749,Z4496,Z749,Z749⟩,⟨Z1534,Z6046,Z1534,Z1534⟩,⟨Z2465,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2465,Z2465⟩,⟨Z3309,Z7435,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7599 u85 85),(R u65 Z29 65)⟩,⟨(R u91 Z970 91),(R Z5018 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,(R Z6318 u104 104),Z1813,Z1813⟩,⟨(R u56 Z2764 56),Z7063,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3859,(R Z7816 u104 104),(R u72 Z285 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5314,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z6624 u104 104),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2956 57),(R (R Z7192 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z642,Z4288,Z642,Z642⟩,⟨(R u91 Z1425 91),Z5657,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,(R (R Z6810 u85 85) u104 104),Z2374,Z2374⟩,⟨Z3206,Z7301,Z3206,Z3206⟩⟩,⟨⟨Z773,(R Z4560 u36 36),Z773,Z773⟩,⟨Z1551,Z6082,Z1551,Z1551⟩,⟨Z2547,Z6936,Z2547,Z2547⟩,⟨Z3355,(R Z7462 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7688,(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z5077,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6394,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2824,Z7093,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z381 72),Z4064,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5387,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z6713,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7214 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z685,Z4340,Z685,Z685⟩,⟨(R Z1495 u85 85),(R Z5765 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,Z6851,Z2414,Z2414⟩,⟨Z3258,Z7357,Z3258,Z3258⟩⟩,⟨⟨(R u72 Z808 72),Z4640,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1592 91),Z6146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2578 116),(R Z6965 u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3425,(R Z7491 u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,Z7754,(R u65 Z125 65)⟩,⟨Z1103,(R Z5117 u36 36),Z1103,Z1103⟩,⟨(R u37 Z1970 37),(R Z6446 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2873 56),Z7140,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4140,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1358 u74 74),(R Z5444 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2276,Z6745,Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R (R Z7246 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4420,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1512,Z5976,Z1512,Z1512⟩,⟨Z2439,(R (R Z6884 u10 10) u74 74),Z2439,Z2439⟩,⟨(R u56 Z3278 56),(R Z7403 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u65 Z859 65),Z4728,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u88 88),(R (R Z6196 u10 10) u74 74),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2627 116),Z7004,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3475,Z7530,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R Z7578 u85 85),(R u1 Z17 1)⟩,⟨Z927,Z4970,Z927,Z927⟩,⟨(R Z1760 u102 102),(R Z6262 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z7042 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,Z7790,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1147 u88 88),Z5177,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2106 121),Z6568,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4248,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1396 27),Z5521,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z6778,Z2348,Z2348⟩,⟨Z3194,(R (R Z7280 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z754,(R Z4516 u36 36),Z754,Z754⟩,⟨Z1538,Z6058,Z1538,Z1538⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6915 u10 10) u74 74),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3315 u120 120),Z7444,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7604 u85 85),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z5029,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1847 116),Z6344,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2786,(R Z7069 u85 85),Z2786,Z2786⟩⟩,⟨⟨(R Z321 u8 8),Z3868,Z7836,(R Z321 u8 8)⟩,⟨(R u24 Z1206 24),Z5319,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6662,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7199 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z665,Z4308,Z665,Z665⟩,⟨(R u91 Z1429 91),(R Z5710 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),(R Z6817 u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3210,Z7310,Z3210,Z3210⟩⟩,⟨⟨Z780,(R Z4580 u36 36),Z780,Z780⟩,⟨(R u27 Z1560 27),Z6098,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2559,Z6945,Z2559,Z2559⟩,⟨Z3373,(R Z7467 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,Z7702,(R u1 Z89 1)⟩,⟨Z1065,Z5090,Z1065,Z1065⟩,⟨(R u101 Z1897 101),(R Z6406 u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2852,(R Z7105 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4084 u36 36),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1318,Z5398,Z1318,Z1318⟩,⟨(R u44 Z2227 44),Z6722,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3074 u52 52),(R (R (R (R Z7219 u10 10) u74 74) u85 85) u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z694 u10 10),Z4364,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1500,Z5799,Z1500,Z1500⟩,⟨Z2420,(R Z6858 u104 104),Z2420,Z2420⟩,⟨Z3263,Z7367,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z814 72),Z4656,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1606,Z6166,Z1606,Z1606⟩,⟨(R u116 Z2582 116),Z6982,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3446,(R Z7496 u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,Z7760,(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),Z5131,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1974 37),Z6498,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R Z2880 u52 52) 56),(R Z7147 u104 104),(R u56 (R Z2880 u52 52) 56),(R u56 (R Z2880 u52 52) 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4152 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z5457,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),(R (R Z6749 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3149 121),(R (R Z7251 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4436,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1516,Z5992,Z1516,Z1516⟩,⟨Z2443,(R Z6893 u104 104),Z2443,Z2443⟩,⟨(R u56 Z3282 56),Z7409,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z883,Z4910,Z883,Z883⟩,⟨(R Z1657 u88 88),(R (R (R Z6203 u10 10) u74 74) u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 Z2675 116),(R Z7014 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3512,Z7536,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7588 u85 85),(R u65 Z21 65)⟩,⟨Z933,Z4995,Z933,Z933⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R (R Z7047 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3830,(R Z7803 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1152 24),Z5197,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2119 44),Z6582,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2947 57),(R (R Z7182 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4256,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),Z5587,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),(R Z6798 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R (R Z7285 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z759,Z4528,Z759,Z759⟩,⟨Z1542,Z6066,Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z6922,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,Z7450,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R Z7610 u85 85) u104 104),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),Z5041,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6360,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7076,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z326,Z3879,Z7846,Z326⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5341,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2196,Z6670,Z2196,Z2196⟩,⟨(R u121 Z2980 121),(R (R Z7204 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z670,Z4320,Z670,Z670⟩,⟨Z1455,Z5735,Z1455,Z1455⟩,⟨Z2389,Z6839,Z2389,Z2389⟩,⟨Z3236,(R Z7323 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z789,Z4596,Z789,Z789⟩,⟨(R u27 Z1571 27),Z6106,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2563 u52 52),(R Z6951 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3380,Z7478,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,Z7738,(R u1 Z99 1)⟩,⟨Z1095,Z5095,Z1095,Z1095⟩,⟨(R u101 Z1902 101),(R Z6414 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2856 u120 120),(R Z7129 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4100,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1344,(R Z5421 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2235 44),Z6728,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3101 u108 108),(R (R (R Z7225 u10 10) u74 74) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z701,Z4380,Z701,Z701⟩,⟨Z1504,Z5872,Z1504,Z1504⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,⟨Z3268,(R Z7375 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u72 Z820 72),Z4672,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u24 Z1626 24),(R (R Z6176 u10 10) u74 74),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2587,(R Z6993 u104 104),Z2587,Z2587⟩,⟨Z3456,Z7513,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3756,Z7768,(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1111 24),Z5139,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1998 101),Z6528,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),Z7158,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4168,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R Z5466 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R (R Z6754 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R (R Z7256 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z726,Z4460,Z726,Z726⟩,⟨Z1524,Z6010,Z1524,Z1524⟩,⟨(R u44 Z2447 44),Z6900,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3293,(R Z7414 u85 85),Z3293,Z3293⟩⟩,⟨⟨Z896,Z4943,Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6222 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2682 116),Z7025,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3524,(R Z7543 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7594 u85 85),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z5011,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1789 u36 36),Z6308,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2740 101),(R (R Z7052 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3840,(R Z7809 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,Z5223,Z1194,Z1194⟩,⟨Z2134,Z6594,Z2134,Z2134⟩,⟨(R u57 Z2952 57),(R (R Z7187 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z624,Z4272,Z624,Z624⟩,⟨(R u91 Z1421 91),Z5602,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z6805,Z2365,Z2365⟩,⟨Z3202,(R (R Z7292 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z768,Z4544,Z768,Z768⟩,⟨Z1546,(R Z6071 u104 104),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6929,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3339,Z7455,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7622 u85 85),(R u1 Z45 1)⟩,⟨(R u116 Z1019 116),Z5066,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1881 37),Z6368,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2806,Z7085,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z334 72),Z3884,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5374 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z6706,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7209 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z675,Z4328,Z675,Z675⟩,⟨Z1470,Z5751,Z1470,Z1470⟩,⟨Z2402,Z6845,Z2402,Z2402⟩,⟨Z3246,Z7347,Z3246,Z3246⟩⟩,⟨⟨(R Z802 u8 8),Z4616,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z6130,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2570 116),Z6958,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3386,Z7486,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3727,(R Z7743 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),Z5104,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1960 37),(R Z6430 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7135,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),(R Z5433 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6734,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3118 57),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z711,Z4400,Z711,Z711⟩,⟨Z1508,Z5966,Z1508,Z1508⟩,⟨Z2435,Z6875,Z2435,Z2435⟩,⟨(R u56 Z3273 56),Z7397,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z830,Z4700,Z830,Z830⟩,⟨Z1644,(R (R (R Z6182 u10 10) u74 74) u85 85),Z1644,Z1644⟩,⟨(R Z2616 u52 52),Z6999,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3470,Z7525,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3778,(R Z7774 u104 104),(R u72 Z173 72)⟩,⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R u56 Z2019 56),Z6546,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2933 121),Z7164,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z572 44),Z4196,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1388 91),Z5474,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,(R (R Z7262 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z733,Z4472,Z733,Z733⟩,⟨Z1529,Z6028,Z1529,Z1529⟩,⟨(R u44 Z2452 44),(R (R (R Z6904 u10 10) u74 74) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3300,(R Z7420 u85 85),Z3300,Z3300⟩⟩,⟨⟨Z906,Z4955,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6227 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2689 116),Z7030,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3550,Z7554,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32075 ok32075)
