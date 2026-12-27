import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150341748868272947224) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 891811143248035872) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7852499029) (lf 122056797306916) (lf 7852499029) (lf 7852499029)) (lf 139104664395965)) (node (node (lf 1206988890263601156) (lf 8264952085320225423400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381414440) (lf 122054918258696) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 69825364451359) (lf 7305703374689027883040) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 120955675049996) (lf 12819325083) (lf 12819325083)) (node (lf 197920146899044) (lf 8781713150650979549278) (lf 197920146899044) (lf 197920146899044)) (lf 3211631)) (node (node (lf 88521357631641) (lf 999897532694511624) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295834757) (lf 129751902421006) (lf 14295834757) (lf 14295834757)) (lf 2007219) (lf 139649252048936))) (node (node (node (lf 1335431) (lf 1117002668952191000) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 1112518862144634928) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510272537) (lf 140750105870396) (lf 6510272537) (lf 6510272537)) (lf 9445881518900173848766)) (node (node (lf 113261375774854) (lf 9298023796645367906344) (lf 113261375774854) (lf 113261375774854)) (node (lf 93091568025198314593337380) (lf 8191075019440519381000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9371950412022486253726) (lf 9445723845626832846880) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211569)) (node (node (lf 121508719730843) (lf 1035945575461994582) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 6936696424625011425292) (lf 139101174472891) (lf 139101174472891)) (lf 1941613) (lf 3211649)) (node (node (lf 1351717) (lf 792710503654096908) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 8191075022739054264334) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16980582645) (lf 105565599039546))) (node (node (node (lf 4764803079) (lf 900812294920142876) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 5239505895649074839560) (lf 15906218125) (lf 15906218125)) (node (lf 14832853147) (lf 6936696432321592819738) (lf 14832853147) (lf 14832853147)) (lf 17249067261)) (node (node (lf 14429642899) (lf 9150548923247225389096) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 7305757404690416893960) (lf 1466535) (lf 1466535)) (node (lf 141302345490593) (lf 9445624768634053771300) (lf 141302345490593) (lf 141302345490593)) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 9150593983432754987092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 8117360102938608271372) (lf 8523341883) (lf 8523341883)) (lf 61030076833839) (lf 117657945423896)) (node (node (lf 8412490009117514285188) (lf 16577052686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15705260238) (lf 8781541969884674048014) (lf 15705260238) (lf 15705260238)) (lf 1056889) (lf 136353669906516))) (node (node (node (lf 9740061028098481635332) (lf 9150593953745941037086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702695) (lf 6051171642093026263048) (lf 11879702695) (lf 11879702695)) (node (lf 121510733455517) (lf 8191345245313766752282) (lf 121510733455517) (lf 121510733455517)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 6862999537914772619308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 9445795890026731372552) (lf 12416622761) (lf 12416622761)) (node (lf 16443613413) (lf 8707863098672456384560) (lf 16443613413) (lf 16443613413)) (lf 3342685)) (node (node (lf 8191210140627843104918) (lf 9372063008604333998182) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862469153) (lf 8781641047976964751372) (lf 70922862469153) (lf 70922862469153)) (lf 140203773485231) (lf 13423067166)) (node (node (lf 26940786647049) (lf 12617932860) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972559) (lf 122056126218266) (lf 14966972559) (lf 14966972559)) (lf 17114816699) (lf 5829873772398985314328)))) (node (node (node (node (lf 548869) (lf 7822194189957278826520) (lf 548869) (lf 548869)) (node (lf 15772016813) (lf 806241101328810020) (lf 15772016813) (lf 15772016813)) (node (lf 1761367) (lf 103365904662576) (lf 1761367) (lf 1761367)) (lf 9445872513899808129212)) (node (node (lf 10470137988) (lf 7084387486198430908456) (lf 10470137988) (lf 10470137988)) (node (lf 11879686313) (lf 5903651732698609958920) (lf 11879686313) (lf 11879686313)) (node (lf 105785658228184424664121374) (lf 8781442900588476366880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 33537051025421) (lf 1117002670428586030) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 140746884644876) (lf 35738222026805) (lf 35738222026805)) (lf 1925227) (lf 3424627)) (node (node (lf 106113677893785) (lf 1071931485487259656) (lf 106113677893785) (lf 106113677893785)) (node (lf 14228717700) (lf 6493947546356924235790) (lf 14228717700) (lf 14228717700)) (lf 2023603) (lf 117659287601196))) (node (node (node (lf 872488965) (lf 8265096191712208519192) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 990900781685899334) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120868889) (lf 130855172161606) (lf 8120868889) (lf 8120868889)) (lf 70927023841377)) (node (node (lf 10403111059) (lf 1008916278968844328) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 6936714436824497684488) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690051105) (lf 9445795903220870905888) (lf 53332690051105) (lf 53332690051105)) (lf 3375413)) (node (node (lf 121508719730829) (lf 1117015866312949856) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 8707583855704349605900) (lf 139100906021021) (lf 139100906021021)) (lf 1639378441399517228) (lf 15033172035)) (node (node (lf 88255274414894044227608610) (lf 846775145632071692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575865442438) (lf 8191093037137563779086) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980549861) (lf 136352327729216))) (node (node (node (lf 11208302727) (lf 9371810766343270563868) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 6051162634893771505672) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569883) (lf 8191093043734633545754) (lf 14698569883) (lf 14698569883)) (lf 141304224751809)) (node (node (lf 1253401) (lf 9150593959243499175976) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 8191246156226359771144) (lf 2023615) (lf 2023615)) (node (lf 17248821409) (lf 9445723847825856102436) (lf 17248821409) (lf 17248821409)) (lf 3342663)) (node (node (lf 122606352326811) (lf 9371954913417183887446) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 9445525676248111906828) (lf 12953575599) (lf 12953575599)) (lf 13503584176538450182222) (lf 86871887822876)) (node (node (lf 1368103) (lf 846775145766289422) (lf 1368103) (lf 1368103)) (node (lf 5302181903) (lf 8707863079980758712334) (lf 5302181903) (lf 5302181903)) (lf 1153058410315284664) (lf 139652339056726))) (node (node (node (lf 92919001325701) (lf 8264916056523206393896) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524477583) (lf 8117206978352254140424) (lf 97318524477583) (lf 97318524477583)) (node (lf 139103322218653) (lf 8707863086577828479002) (lf 139103322218653) (lf 139103322218653)) (lf 3326217)) (node (node (lf 87421711769747) (lf 9297996777246626889772) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 6493893502061884063756) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 8707854098070271393852) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 1318945) (lf 1112467182413004808) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 9445732841830971326476) (lf 141300197744801) (lf 141300197744801)) (lf 2105583) (lf 94569274638376)) (node (node (lf 3825541129) (lf 15839158380) (lf 3825541129) (lf 3825541129)) (node (lf 1843407) (lf 90170691190816) (lf 1843407) (lf 1843407)) (lf 70926889492573) (lf 7084261376612771282968)))) (node (node (node (node (lf 286739) (lf 9297933715856727310360) (lf 286739) (lf 286739)) (node (lf 128654538801314) (lf 990890335318802468) (lf 128654538801314) (lf 128654538801314)) (node (lf 1108007568553951430) (lf 129754184122416) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70927023726687)) (node (node (lf 1171471) (lf 8486340035802906968104) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 8117261021547782684680) (lf 434227) (lf 434227)) (node (lf 123710025162911) (lf 8117459193125526880288) (lf 123710025162911) (lf 123710025162911)) (lf 3211553)) (node (node (lf 51129505521677) (lf 9298023806540972556346) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 6936669403027247153164) (lf 68723570860085) (lf 68723570860085)) (lf 15906726115) (lf 3219847)) (node (node (lf 8265006124671624773784) (lf 806222408020246540) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56630687948871) (lf 8707556835206096961550) (lf 56630687948871) (lf 56630687948871)) (lf 1859795) (lf 138550008840236))) (node (node (node (lf 11074084997) (lf 8412724187497681911832) (lf 11074084997) (lf 11074084997)) (node (lf 12685025453) (lf 1153030368271532102) (lf 12685025453) (lf 12685025453)) (node (lf 1549304248956256280) (lf 130856648556636) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 70927023611969)) (node (node (lf 2080579607) (lf 1135017068535447592) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574692) (lf 8707601867903835865096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8657838173) (lf 8117360116132747804708) (lf 8657838173) (lf 8657838173)) (lf 3391803)) (node (node (lf 8117414157133615939724) (lf 1117018065336205412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084401006900703232156) (lf 6936714439023520940044) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906726061) (lf 1144050653250650179)) (node (node (lf 125905692565667) (lf 999897532962947084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646729) (lf 7305703364793423233038) (lf 1646729) (lf 1646729)) (lf 16443547829) (lf 15034024032))) (node (node (node (lf 13355835527) (lf 9150593952646429409308) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 8117197971152999383048) (lf 130304812884133) (lf 130304812884133)) (node (lf 68725987057755) (lf 8707655920994969059354) (lf 68725987057755) (lf 68725987057755)) (lf 17249018081)) (node (node (lf 88520954929289) (lf 9371972902526925963304) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 8191345235418162102280) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15369789603) (lf 8707709976285125509168) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 122606352326799) (lf 9150612004428334268512) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 8781496932788888633356) (lf 17114325179) (lf 17114325179)) (lf 110621361574202983892762670) (lf 116558702215196)) (node (node (lf 11342766215) (lf 1071955127135223822) (lf 11342766215) (lf 11342766215)) (node (lf 1695943) (lf 9445795893325266255886) (lf 1695943) (lf 1695943)) (lf 8389615675) (lf 139653010145376))) (node (node (node (lf 7379454317793297612932) (lf 9371720700947792756776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 9445372551661757775880) (lf 12819226767) (lf 12819226767)) (node (lf 1135030266232520860) (lf 6493992592248802672672) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260685)) (node (node (lf 102815008776339) (lf 8265096202707324796972) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 8707502790911056789516) (lf 16711622809) (lf 16711622809)) (node (lf 1108016365720846502) (lf 9445723866517553774662) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3228009)) (node (node (lf 35736342749209) (lf 1112477078017802248) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695649) (lf 84671925010446) (lf 141300197695649) (lf 141300197695649)) (lf 2105521) (lf 13423149096)) (node (node (lf 101716705222821) (lf 17181335680) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698586323) (lf 120957017227296) (lf 14698586323) (lf 14698586323)) (lf 114852675792889672658419772) (lf 6641584554839210524696)))) (node (node (node (node (lf 1106053) (lf 8265006119719660945432) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1153019921904435236) (lf 1417261) (lf 1417261)) (node (lf 6510272597) (lf 120958896275516) (lf 6510272597) (lf 6510272597)) (lf 141304358756543)) (node (node (lf 81605370723245044522893318) (lf 8265006128515753967656) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1532083) (lf 6051252706886319079432) (lf 1532083) (lf 1532083)) (node (lf 8265145767599913156766) (lf 9445624766435030515744) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309861)) (node (node (lf 103914654638235) (lf 9298167925027583557696) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 8781343810401557757964) (lf 68723839311917) (lf 68723839311917)) (lf 16846282987) (lf 3383707)) (node (node (lf 1335331) (lf 1112473779751305228) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 6493974567954688507918) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007157) (lf 136351119769646))) (node (node (node (lf 1351813) (lf 9371954879332323426328) (lf 1351813) (lf 1351813)) (node (lf 11611185293) (lf 1071986465699643500) (lf 11611185293) (lf 11611185293)) (node (lf 6376087579) (lf 140752387571806) (lf 6376087579) (lf 6376087579)) (lf 70926620958785)) (node (node (lf 10671562903) (lf 9150539916047970631720) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 8117360100739585015816) (lf 1515687) (lf 1515687)) (node (lf 15101321437) (lf 8707709969688055742500) (lf 15101321437) (lf 15101321437)) (lf 3375425)) (node (node (lf 18144022454287) (lf 1144050658216755320) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808193998979228) (lf 8707601870102859120652) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980484269) (lf 92369177608216)) (node (node (lf 125905424130181) (lf 1112519959240359948) (lf 125905424130181) (lf 125905424130181)) (node (lf 12175328519692063621130) (lf 8781496933888400261134) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2089207) (lf 16913072252))) (node (node (node (lf 1122313) (lf 9372062967922403770396) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9445363544462503018504) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 8117459189826991996954) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3162371)) (node (node (lf 101165338640520) (lf 9298275998224501112872) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543145) (lf 8707863076682223829000) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 8781541988576371720240) (lf 1876069) (lf 1876069)) (lf 3195229)) (node (node (lf 122606218043535) (lf 9298276029010826690656) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 8781541968785162420236) (lf 1581121) (lf 1581121)) (lf 16040911023) (lf 126454307012636)) (node (node (lf 11745419399) (lf 10738393120) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 96767358402586) (lf 14966972615) (lf 14966972615)) (lf 16980599003) (lf 139653412798566))) (node (node (node (lf 122891) (lf 9297942731852075089960) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 96766150443016) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 8191093047033168429088) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 981871590655615122) (lf 9150593961442522431532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 90169349013516) (lf 12819341499) (lf 12819341499)) (node (lf 8121016421) (lf 8707863122861712195676) (lf 8121016421) (lf 8121016421)) (lf 3260781)) (node (node (lf 10625756950164884652056) (lf 846775145363636232) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933327044768) (lf 103363622961166) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023669) (lf 125355600674856)) (node (node (lf 6789194545579406164104) (lf 806234503990509600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698569875) (lf 96768029491236) (lf 14698569875) (lf 14698569875)) (lf 141304224768221) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 90117) (lf 9297915701458217795608) (lf 90117) (lf 90117)) (node (lf 828759099802157192) (lf 1062947929088426016) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832804051) (lf 129753378816036) (lf 14832804051) (lf 14832804051)) (lf 139104127525053)) (node (node (lf 1206988891270258698) (lf 8486313014205142695976) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702701) (lf 129751499767816) (lf 11879702701) (lf 11879702701)) (node (lf 69825364418591) (lf 8117360113933724549152) (lf 69825364418591) (lf 69825364418591)) (lf 3326231)) (node (node (lf 18143888236557) (lf 9371981911925203976236) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845856923) (lf 122055186694156) (lf 16845856923) (lf 16845856923)) (node (lf 197918938923048) (lf 9445795937305731367006) (lf 197918938923048) (lf 197918938923048)) (lf 3260783)) (node (node (lf 106113677910173) (lf 1112511162878771208) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369576581) (lf 130851414065166) (lf 15369576581) (lf 15369576581)) (lf 2056439) (lf 105564659515436))) (node (node (node (lf 1335443) (lf 1135017067461705752) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 1112519961656279088) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120885273) (lf 120959567364166) (lf 8120885273) (lf 8120885273)) (lf 9408965512754617893054)) (node (node (lf 113261375897743) (lf 9371810772940340330536) (lf 113261375897743) (lf 113261375897743)) (node (lf 11363716799950966136882) (lf 8707583853505326350344) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1843297) (lf 8707863089876363362336) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 103914654638221) (lf 1117010368754810966) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665309) (lf 7305631306099873546252) (lf 103916399665309) (lf 103916399665309)) (lf 68726792429613) (lf 3309953)) (node (node (lf 55528357437477) (lf 806241099718197260) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583378350214) (lf 6493992582353198022670) (lf 963883583378350214) (lf 963883583378350214)) (lf 16712114405) (lf 138550948364346))) (node (node (node (lf 4764852231) (lf 8264898035527627112476) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 76974940848136) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967070931) (lf 8117288053041151606810) (lf 14967070931) (lf 14967070931)) (lf 17249067257)) (node (node (lf 10671546503) (lf 9371909852132142661672) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 8117414143935113560072) (lf 1466519) (lf 1466519)) (node (lf 17248821469) (lf 8191345250811324891172) (lf 17248821469) (lf 17248821469)) (lf 3227975)) (node (node (lf 88521357615255) (lf 9150621005030519259220) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 8191147079233580695564) (lf 8523341871) (lf 8523341871)) (lf 69826438324271) (lf 123155503644696)) (node (node (lf 8412526037914533249156) (lf 806229005224329230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695823) (lf 9445624756539425865742) (lf 1695823) (lf 1695823)) (lf 141303956283577) (lf 123159664394326))) (node (node (node (lf 1188972293469052934) (lf 9371954882630858309662) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12819243183) (lf 6493893499862860808200) (lf 12819243183) (lf 12819243183)) (node (lf 139103053766813) (lf 8707854079378573721626) (lf 139103053766813) (lf 139103053766813)) (lf 3227913)) (node (node (lf 85232590957989897477251082) (lf 7084360466799689891884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 9445804897225986129928) (lf 12416622745) (lf 12416622745)) (node (lf 15906676901) (lf 8781650074967428808752) (lf 15906676901) (lf 15906676901)) (lf 3162463)) (node (node (lf 8191210140627843104910) (lf 806221308240166920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268288241696) (lf 9445723834631716569100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9372022478413690945710) (lf 117658348077086)) (node (node (lf 3288670245) (lf 13289021510) (lf 3288670245) (lf 3288670245)) (node (lf 16040714383) (lf 129752707727386) (lf 16040714383) (lf 16040714383)) (lf 16846250171) (lf 7084252369413516525592)))) (node (node (node (node (lf 155655) (lf 7895981166252251250712) (lf 155655) (lf 155655)) (node (lf 15772115117) (lf 1112485875990003748) (lf 15772115117) (lf 15772115117)) (node (lf 6376054855) (lf 108863462883376) (lf 6376054855) (lf 6376054855)) (lf 9335178535360133824700)) (node (node (lf 11543879812) (lf 7896044225443127574568) (lf 11543879812) (lf 11543879812)) (node (lf 12953460909) (lf 6051225685288554807304) (lf 12953460909) (lf 12953460909)) (node (lf 105785658228184424395685918) (lf 8117414157129253093408) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277083)) (node (node (lf 51129237069837) (lf 7084387492795500675124) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026797) (lf 5903651734897633214476) (lf 35738222026797) (lf 35738222026797)) (lf 7449976939) (lf 3252619)) (node (node (lf 123705863938201) (lf 1071955126732570632) (lf 123705863938201) (lf 123705863938201)) (node (lf 15302459524) (lf 6936669404126758780942) (lf 15302459524) (lf 15302459524)) (lf 2056419) (lf 123156845821996))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 1112511167039520838) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967193) (lf 140750776959046) (lf 8120967193) (lf 8120967193)) (lf 70927023841345)) (node (node (lf 14161207443) (lf 1026930677478359080) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7305649318299359805448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838175) (lf 9445804910420125663264) (lf 8657838175) (lf 8657838175)) (lf 3391797)) (node (node (lf 846764701413228684) (lf 1135030264822464608) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557073053) (lf 8781370831999322030092) (lf 106115557073053) (lf 106115557073053)) (lf 13429788191944845590572) (lf 16643981379)) (node (node (lf 88255274378863047984037892) (lf 891811141905858572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646791) (lf 8707601871202370748430) (lf 1646791) (lf 1646791)) (lf 16980549845) (lf 138551351017536))) (node (node (node (lf 13355786375) (lf 1035937875927810076) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 6493884492663606050824) (lf 130304812916909) (lf 130304812916909)) (node (lf 16846119067) (lf 7305703371390492999706) (lf 16846119067) (lf 16846119067)) (lf 17249050849)) (node (node (lf 1677910025) (lf 9298167911833444024360) (lf 1677910025) (lf 1677910025)) (node (lf 1368215) (lf 8707754990291166740488) (lf 1368215) (lf 1368215)) (node (lf 1153045214564941984) (lf 8707863092075386617892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162443)) (node (node (lf 88521357582479) (lf 9150621006130030886998) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 7305757406889440149516) (lf 12953575583) (lf 12953575583)) (lf 13503516619794991923246) (lf 92369446043676)) (node (node (lf 3154452519) (lf 891811142040076302) (lf 3154452519) (lf 3154452519)) (node (lf 7449862223) (lf 8781650056275731136526) (lf 7449862223) (lf 7449862223)) (lf 136905708437688) (lf 126458870415456))) (node (node (node (lf 756688309476966532) (lf 8412490009113151242280) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 8190993954647226564616) (lf 105015240155279) (lf 105015240155279)) (node (lf 139103053717661) (lf 8781650062872800903194) (lf 139103053717661) (lf 139103053717661)) (lf 3178765)) (node (node (lf 102815008792731) (lf 9298023798844391161900) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 7305550241306580729868) (lf 16711688377) (lf 16711688377)) (node (lf 7449927751) (lf 8781641074365243818044) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 18144022470681) (lf 12013600776) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557105825) (lf 8781713105571002810380) (lf 106115557105825) (lf 106115557105825)) (lf 1958065) (lf 98967321215016)) (node (node (lf 97318121824421) (lf 16577822828) (lf 97318121824421) (lf 97318121824421)) (node (lf 1843401) (lf 96767761055776) (lf 1843401) (lf 1843401)) (lf 70926889492541) (lf 8264852997332330070040)))) (node (node (node (node (lf 548883) (lf 900818891721572376) (lf 548883) (lf 548883)) (node (lf 128655344124076) (lf 999897534573559844) (lf 128655344124076) (lf 128655344124076)) (node (lf 1108007568553951382) (lf 130853695766576) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 115457138711704186634747966)) (node (node (lf 9961593097067773902854) (lf 9150422822457658785832) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 483379) (lf 8191047997842755108872) (lf 483379) (lf 483379)) (node (lf 122610245099679) (lf 8191246169420499304480) (lf 122610245099679) (lf 122610245099679)) (lf 3277089)) (node (node (lf 51131384602653) (lf 1117002671636545600) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 7305604284502109274124) (lf 68723570860077) (lf 68723570860077)) (lf 16846266603) (lf 3416479)) (node (node (lf 1008911880453079196) (lf 12013633548) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511682) (lf 8781343811501069385742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1859763) (lf 139649520484396))) (node (node (node (lf 1122437) (lf 8486511163792654336024) (lf 1122437) (lf 1122437)) (node (lf 11879686285) (lf 1153057307581481030) (lf 11879686285) (lf 11879686285)) (node (lf 1794139) (lf 140752253354076) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 2080563219) (lf 1144024267790204968) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123072213014) (lf 8781388844198808289288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510321697) (lf 8191147092427720228900) (lf 6510321697) (lf 6510321697)) (lf 3522875)) (node (node (lf 990895282651873420) (lf 1117019164847833190) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 7305649320498383061004) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139104127639725) (lf 1144052852273938499)) (node (node (lf 125906229436579) (lf 1112511163147206668) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 8117360104038119899150) (lf 876623) (lf 876623)) (lf 16443416757) (lf 15302459492))) (node (node (node (lf 13355901063) (lf 9298167905236374257692) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 8190984947447971807240) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725987057749) (lf 8781442897289941483546) (lf 68725987057749) (lf 68725987057749)) (lf 17249018049)) (node (node (lf 101715631349897) (lf 9150620980841263448104) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 8707854069482969071624) (lf 1515577) (lf 1515577)) (node (lf 15772475619) (lf 8117459201921619902512) (lf 15772475619) (lf 15772475619)) (lf 3293515)) (node (node (lf 122608365609119) (lf 9298185957018279116896) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 8117459182130410602508) (lf 12819226783) (lf 12819226783)) (lf 16040943847) (lf 117658213859356)) (node (node (lf 15503532199) (lf 1153019920428040206) (lf 15503532199) (lf 15503532199)) (node (lf 1827023) (lf 9445804900524521013262) (lf 1827023) (lf 1827023)) (lf 8523833403) (lf 138553766936676))) (node (node (node (lf 900812294652502150) (lf 7895990182247599030312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452239) (lf 84671522357256) (lf 16040452239) (lf 16040452239)) (node (lf 1135028616763703452) (lf 6936714450018637217824) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293453)) (node (node (lf 120407194820755) (lf 9150539918246993887276) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 9445372553860781031436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1108012517094375590) (lf 8707863110767084290118) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309929)) (node (node (lf 53328528793625) (lf 806234502379896840) (lf 53328528793625) (lf 53328528793625)) (node (lf 7121298999747529801888) (lf 87970459942926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140753462198448) (lf 116559507521576)) (node (node (lf 97318121808009) (lf 17181892736) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916691) (lf 122056528871456) (lf 14295916691) (lf 14295916691)) (lf 114852675792889672658288700) (lf 6862945483724127797272)))) (node (node (node (node (lf 1204357) (lf 963880281621315608) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 846775148047990832) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120885333) (lf 122058407919676) (lf 8120885333) (lf 8120885333)) (lf 9445881521099734106334)) (node (node (lf 96217938911367) (lf 8412580081105698816040) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466531) (lf 6493974564656153624584) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161194654) (lf 8191345248612301635616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326245)) (node (node (lf 121506840682651) (lf 9371954901322555981888) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810925) (lf 9445426597056309575692) (lf 68723570810925) (lf 68723570810925)) (lf 1958123) (lf 3441023)) (node (node (lf 1351843) (lf 806232303625043980) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 6936696425724523053070) (lf 127008023060679) (lf 127008023060679)) (lf 8389566517) (lf 139649654702126))) (node (node (node (lf 1105927) (lf 9150620972045170425880) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 1112519965682810988) (lf 15906218149) (lf 15906218149)) (node (lf 14967087323) (lf 130857722298476) (lf 14967087323) (lf 14967087323)) (lf 14167680482238421467232)) (node (node (lf 10268893319) (lf 8265105207707556298792) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 8191147077034557440008) (lf 1515671) (lf 1515671)) (node (lf 141302345490653) (lf 8781496945983028166692) (lf 141302345490653) (lf 141302345490653)) (lf 3408193)) (node (node (lf 52229017165851) (lf 8265105231896812109908) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 8781388846397831544844) (lf 4362592315) (lf 4362592315)) (lf 1135037413930598572) (lf 94568200896536)) (node (node (lf 125906229436549) (lf 1153019920293822476) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794255) (lf 8117459183229922230286) (lf 1794255) (lf 1794255)) (lf 2023655) (lf 17047289982))) (node (node (node (lf 22541666164743) (lf 9372080982320913285148) (lf 22541666164743) (lf 22541666164743)) (node (lf 61027123601455) (lf 78074452492296) (lf 61027123601455) (lf 61027123601455)) (node (lf 12839492372788973043740) (lf 8191246166121964421146) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3318163)) (node (node (lf 828750302635278472) (lf 9372062974519473537064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 8781650052977196253192) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 8191345257408394657840) (lf 7315693605) (lf 7315693605)) (lf 3244381)) (node (node (lf 122608365592719) (lf 9372063005305799114848) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221944865) (lf 9445624755439914237964) (lf 35738221944865) (lf 35738221944865)) (lf 17114718415) (lf 136349911810076)) (node (node (lf 15503581351) (lf 12013830180) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 103364428267546) (lf 16040714439) (lf 16040714439)) (lf 16980598971) (lf 138555109113976))) (node (node (node (lf 221195) (lf 6862999535715749363752) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 103363220307976) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701911) (lf 8707601881097975398432) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 8486529189186280128556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105016045559963) (lf 96766418878476) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040425) (lf 8781650099156684619868) (lf 6913040425) (lf 6913040425)) (lf 3309933)) (node (node (lf 10625756967207516225564) (lf 891811141637423112) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602263833815416992) (lf 108861181181966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056437) (lf 126455112319016)) (node (node (lf 828759099802173604) (lf 1112479278651703328) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 981902380739747986) (lf 103365099356196) (lf 981902380739747986) (lf 981902380739747986)) (lf 139105067049149) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 155653) (lf 9371702677753190219800) (lf 155653) (lf 155653)) (node (lf 11745468579) (lf 1112518861070893088) (lf 11745468579) (lf 11745468579)) (node (lf 16443482325) (lf 130852890460196) (lf 16443482325) (lf 16443482325)) (lf 9445872513900345131228)) (node (node (lf 9887652997285959254020) (lf 9150395800859894513704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702697) (lf 130851011411976) (lf 11879702697) (lf 11879702697)) (node (lf 105785658228184424664186958) (lf 8191147090228696973344) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395)) (node (node (lf 33537319477275) (lf 1026930677881012270) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 129751768203276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 197920146898984) (lf 9445804952201567518828) (lf 197920146898984) (lf 197920146898984)) (lf 3285391)) (node (node (lf 123705863954589) (lf 1062947927477813256) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674885) (lf 140747018862606) (lf 15369674885) (lf 15369674885)) (lf 2023651) (lf 13423181868))) (node (node (node (lf 89070240841860) (lf 1144024266716463128) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926672416781) (lf 891816092325429308) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120967253) (lf 122059079008326) (lf 8120967253) (lf 8120967253)) (lf 2105473)) (node (node (lf 927837191354310790) (lf 954873083440300072) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103916265447589) (lf 9445453616455050592264) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338141) (lf 8781650066171335786528) (lf 6510338141) (lf 6510338141)) (lf 3309873)) (node (node (lf 121506840682637) (lf 1144031966519083094) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 8117288045344570212364) (lf 139100906021045) (lf 139100906021045)) (lf 1639378441399517284) (lf 11543273516)) (node (node (lf 55528894308389) (lf 792710508217499660) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177416278150) (lf 7305649321597894688782) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712114389) (lf 13423345728))) (node (node (node (lf 9597689991) (lf 9150341751067296202780) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 5682227753418909384712) (lf 97318390243469) (lf 97318390243469)) (node (lf 16846151899) (lf 8707583863400931000346) (lf 16846151899) (lf 16846151899)) (lf 17249067201)) (node (node (lf 14429708439) (lf 8412724196293774934056) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 8781496930589865377800) (lf 1564839) (lf 1564839)) (node (lf 15101304993) (lf 8707854084876131860516) (lf 15101304993) (lf 15101304993)) (lf 3260743)) (node (node (lf 88521357615247) (lf 8486511197877514797142) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 8707655913298387664908) (lf 8523341855) (lf 8523341855)) (lf 69826438291503) (lf 126454038577176)) (node (node (lf 8412526040113556504708) (lf 806234502782550030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 8707854072781503954958) (lf 6375989319) (lf 6375989319)) (lf 140754200477940) (lf 126458199326806))) (node (node (node (lf 1188972293469052932) (lf 7084324435803647606824) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879702671) (lf 6936615357632695353352) (lf 11879702671) (lf 11879702671)) (node (lf 139103322218709) (lf 8781641055673546145818) (lf 139103322218709) (lf 139103322218709)) (lf 3260681)) (node (node (lf 85232590957988797898440714) (lf 9297969755648862617644) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 78074720927756) (lf 16711622837) (lf 16711622837)) (node (lf 16443547813) (lf 8781713125362212110384) (lf 16443547813) (lf 16443547813)) (lf 3211615)) (node (node (lf 8191210140627843072142) (lf 1112466082901360648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421873) (lf 8707863078881247084556) (lf 106115691421873) (lf 106115691421873)) (lf 1958125) (lf 123155906297886)) (node (node (lf 2751766537) (lf 16577511494) (lf 2751766537) (lf 2751766537)) (node (lf 15101190345) (lf 130852219371546) (lf 15101190345) (lf 15101190345)) (lf 16846119099) (lf 900805697581842456)))) (node (node (node (node (lf 286727) (lf 8264916047727113371672) (lf 286727) (lf 286727)) (node (lf 15772115119) (lf 846775147242684452) (lf 15772115119) (lf 15772115119)) (node (lf 122609976631495) (lf 120958090969136) (lf 122609976631495) (lf 122609976631495)) (lf 9445872510601273245884)) (node (node (lf 11544002701) (lf 8264979106917989695528) (lf 11544002701) (lf 11544002701)) (node (lf 12953460905) (lf 6493947543058389352456) (lf 12953460905) (lf 12953460905)) (node (lf 123710025195735) (lf 8707709967489032486944) (lf 123710025195735) (lf 123710025195735)) (lf 3440927)) (node (node (lf 51131384569883) (lf 9297996781644673400884) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 6051225687487578062860) (lf 68723839311931) (lf 68723839311931)) (lf 7315742819) (lf 3449251)) (node (node (lf 864779649745649816) (lf 1071931486091722760) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15302557828) (lf 7305604285601620901902) (lf 15302557828) (lf 15302557828)) (lf 2056403) (lf 126455380754476))) (node (node (node (lf 2483134469) (lf 8265105198911463276568) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 1062958375723958342) (lf 59927477723149) (lf 59927477723149)) (node (lf 1549291054145634328) (lf 122060555403356) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70927023808609)) (node (node (lf 14161240211) (lf 1035937876733116456) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 8117306057544056471560) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510338081) (lf 6936768495413189017636) (lf 6510338081) (lf 6510338081)) (lf 3522869)) (node (node (lf 990879889489084556) (lf 1144037464077221984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 103915996946589) (lf 9445453618654073847820) (lf 103915996946589) (lf 103915996946589)) (lf 1639378441399468076) (lf 774711499381112872)) (node (node (lf 88255274414894044227608580) (lf 1112497969007476748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512009) (lf 8781388847497343172622) (lf 13490512009) (lf 13490512009)) (lf 16980549813) (lf 139650862661696))) (node (node (node (lf 10134610055) (lf 1117002669220626460) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 6936606350433440595976) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029675162) (lf 8117360110635189665818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050817)) (node (node (lf 2214797321) (lf 9371954888128416448552) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 8781541966586139164680) (lf 2023591) (lf 2023591)) (node (lf 15504023779) (lf 9445732855025110859812) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 122606352326807) (lf 9298276023513268551766) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 8117414146134136815628) (lf 12819325103) (lf 12819325103)) (lf 13503584176538449985582) (lf 105563585773596)) (node (node (lf 11342766243) (lf 990890333842407438) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 9445732842930482954254) (lf 6375989263) (lf 6375989263)) (lf 140754200477880) (lf 136354475212896))) (node (node (node (lf 900803497552822404) (lf 8486276985408123666472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745419407) (lf 8707502788712033533960) (lf 11745419407) (lf 11745419407)) (node (lf 1135030266232520916) (lf 8781713113267584204826) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3195149)) (node (node (lf 120407194837147) (lf 1035937877001551916) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 8117206980551277395980) (lf 12416524441) (lf 12416524441)) (node (lf 131407143526599) (lf 8707854103567829532742) (lf 131407143526599) (lf 131407143526599)) (lf 3342687)) (node (node (lf 35736342749213) (lf 16577003528) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197728417) (lf 9445795892225754628108) (lf 141300197728417) (lf 141300197728417)) (lf 2105581) (lf 102265856147496)) (node (node (lf 92919941079177) (lf 15973376110) (lf 92919941079177) (lf 92919941079177)) (node (lf 15034073288) (lf 103364830920736) (lf 15034073288) (lf 15034073288)) (lf 70926889361469) (lf 9150296712871999160344)))) (node (node (node (node (lf 548899) (lf 8264952076524132401176) (lf 548899) (lf 548899)) (node (lf 128655344107682) (lf 1062947929356861476) (lf 128655344107682) (lf 128655344107682)) (node (lf 1108003719927611542) (lf 140749300564016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 115457138711704186634616894)) (node (node (lf 9961593105863866925062) (lf 9297996775047603634216) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417811) (lf 8707556831907562078216) (lf 417811) (lf 417811)) (node (lf 140202699579551) (lf 8707755003485306273824) (lf 140202699579551) (lf 140202699579551)) (lf 3195173)) (node (node (lf 51131384569869) (lf 8265105220901695832128) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 8117261023746805940236) (lf 35738221977645) (lf 35738221977645)) (lf 1941739) (lf 3539325)) (node (node (lf 1008911880453079192) (lf 16577036300) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027664488512300269574) (lf 9445426598155821203470) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1728691) (lf 13423198254))) (node (node (node (lf 11074117765) (lf 9150593950447406153752) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 999920075568562268) (lf 15906250925) (lf 15906250925)) (node (lf 6376104027) (lf 129757271130206) (lf 6376104027) (lf 6376104027)) (lf 70926889590849)) (node (node (lf 84023517438318590189256710) (lf 7896161319033439420456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515699) (lf 9445471630853560107016) (lf 1515699) (lf 1515699)) (node (lf 70925010313249) (lf 8707655926492527198244) (lf 70925010313249) (lf 70925010313249)) (lf 3309885)) (node (node (lf 990895282853224588) (lf 1135033563357347942) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808194401697948) (lf 8117306059743079727116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980484325) (lf 85772107743256)) (node (node (lf 125905692598437) (lf 1062947927746248716) (lf 125905692598437) (lf 125905692598437)) (node (lf 876611) (lf 8191147080333092323342) (lf 876611) (lf 876611)) (lf 1040503) (lf 15436677222))) (node (node (node (lf 13356032135) (lf 9371954881531346681884) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 8707493781512778776584) (lf 130304812884109) (lf 130304812884109)) (node (lf 12839492374438441861204) (lf 8117414153830718210074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17248821441)) (node (node (lf 87971199107208) (lf 9298194933431208296488) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543157) (lf 8781641045777941495816) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 8191246178216592326704) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 105014032031887) (lf 9150621011627589025888) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 8191246158425383026700) (lf 17114325167) (lf 17114325167)) (lf 17114718443) (lf 123155772080156)) (node (node (lf 11745419427) (lf 10737836064) (lf 11745419427) (lf 11745419427)) (node (lf 1958095) (lf 87971265249306) (lf 1958095) (lf 1958095)) (lf 17114833147) (lf 139653278580836))) (node (node (node (lf 900812294652502148) (lf 8264925063722461151272) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 87970057289736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135030266232471708) (lf 7305649331493499338784) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326221)) (node (node (lf 120409073901723) (lf 9150548925446248644652) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 84671790792716) (lf 1531963) (lf 1531963)) (node (lf 1108016365720617126) (lf 8781713137456840015942) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178861)) (node (node (lf 53330676293663) (lf 806241099449761800) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 90169483231246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1007733) (lf 117659019165736)) (node (node (lf 101716168319113) (lf 806234503587856410) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 129753110380576) (lf 14698602707) (lf 14698602707)) (lf 114852675792889672121417788) (lf 7084306412609045069848)))) (node (node (node (node (lf 1335429) (lf 1008916277895102488) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1112497971423395888) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167513) (lf 129754989428796) (lf 5839167513) (lf 5839167513)) (lf 9445881521099734106302)) (node (node (lf 95668115988614) (lf 8486367057400671240232) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466515) (lf 7305631303900850290696) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161129118) (lf 8707854082677108604960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440943)) (node (node (lf 103914386186381) (lf 9150620994035402981440) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919622172) (lf 6051252709085342334988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1925347) (lf 3539327)) (node (node (lf 1368227) (lf 1112477078286237708) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 7305631307199385174030) (lf 118210990497927) (lf 118210990497927)) (lf 7852564533) (lf 105565196386356))) (node (node (node (lf 1006706695) (lf 900806797361922076) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 1153051258992459884) (lf 12684992653) (lf 12684992653)) (node (lf 14832853203) (lf 140753327095916) (lf 14832853203) (lf 14832853203)) (lf 14167680482238152835136)) (node (node (lf 14429659287) (lf 8412679160297501147176) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 8707655911099364409352) (lf 2023609) (lf 2023609)) (node (lf 17248821471) (lf 8707755005684329529380) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 52229017165839) (lf 8486466160781729382484) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 9445471633052583362572) (lf 8523358271) (lf 8523358271)) (lf 1957999) (lf 13423018008)) (node (node (lf 6641602578041397330052) (lf 1153057303689166860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925327) (lf 8191246159524894654478) (lf 1925327) (lf 1925327)) (lf 2023639) (lf 117661971955796))) (node (node (node (lf 1188963496369373188) (lf 8486285987109820284958) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 5682236760618164142088) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441811996) (lf 8707755000186771390490) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3547567)) (node (node (lf 101165808427144) (lf 9372080988917983051816) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120705081) (lf 9445732839631948070920) (lf 8120705081) (lf 8120705081)) (node (lf 15906676963) (lf 8707854091473201627184) (lf 15906676963) (lf 15906676963)) (lf 3277149)) (node (node (lf 7010483411371519295630) (lf 9372081019704308629600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862567473) (lf 8191345237617185357836) (lf 70922862567473) (lf 70922862567473)) (lf 17114718383) (lf 139648446742556)) (node (node (lf 15503515783) (lf 12013928496) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 108861986488346) (lf 13893165199) (lf 13893165199)) (lf 17114816747) (lf 139654620758136))) (node (node (node (lf 1155085) (lf 7084360464600666636328) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 108860778528776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332690001951) (lf 8781388857392947822624) (lf 53332690001951) (lf 53332690001951)) (lf 3260687)) (node (node (lf 981886983818403986) (lf 9150611975841031946284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107355) (lf 103363488743436) (lf 12685107355) (lf 12685107355)) (node (lf 8121016361) (lf 8781713149551467921500) (lf 8121016361) (lf 8121016361)) (lf 3342701)) (node (node (lf 10625756967207516225560) (lf 1112497968739041288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 581699) (lf 120955809267726) (lf 581699) (lf 581699)) (lf 2007267) (lf 136350717116456)) (node (node (lf 792726454291169416) (lf 1112485875721568288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 141304224719069) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 286725) (lf 900814493674995736) (lf 286725) (lf 286725)) (node (lf 12550791341) (lf 1153019921635999776) (lf 12550791341) (lf 12550791341)) (node (lf 134155184283858) (lf 140748495257636) (lf 134155184283858) (lf 134155184283858)) (lf 9445872513900345131196)) (node (node (lf 95118293049477) (lf 9297969753449839362088) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 140746616209416) (lf 12953460911) (lf 12953460911)) (node (lf 105784551419033653416149022) (lf 8707655924293503942688) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 51129505521691) (lf 1035937877135769646) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (lf 197920146882600) (lf 3309935)) (node (node (lf 123705863954585) (lf 1112518859460280328) (lf 123705863954585) (lf 123705863954585)) (node (lf 15302557896) (lf 6051225688587089690638) (lf 15302557896) (lf 15302557896)) (lf 2023635) (lf 116559775957036))) (node (node (node (lf 1089541) (lf 7896161310237346398232) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 1071960077420576828) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510256153) (lf 129755660517446) (lf 6510256153) (lf 6510256153)) (lf 70927023841401)) (node (node (lf 1812127763) (lf 963880282695057448) (lf 1812127763) (lf 1812127763)) (node (lf 134702859460773) (lf 6493992579054663139336) (lf 134702859460773) (lf 134702859460773)) (node (lf 70925010329693) (lf 8781713116566119088160) (lf 70925010329693) (lf 70925010329693)) (lf 3326257)) (node (node (lf 121508719763613) (lf 1035951073020133472) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 8191075021639542636556) (lf 103916399599773) (lf 103916399599773)) (lf 1639370194860933164) (lf 1638467)) (node (node (lf 55528894341157) (lf 1112485874379390988) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 8117306060842591354894) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16712114357) (lf 123158187999296))) (node (node (node (lf 10134560903) (lf 8265006121918684200988) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 5903588682303826657288) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967070875) (lf 6493992588950267789338) (lf 14967070875) (lf 14967070875)) (lf 17249050873)) (node (node (lf 14429642887) (lf 8486511172588747358248) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 8117459179931387346952) (lf 1564823) (lf 1564823)) (node (lf 141302345474209) (lf 8781641061171104284708) (lf 141302345474209) (lf 141302345474209)) (lf 3293511)) (node (node (lf 105014166282395) (lf 9150593984532266614870) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 8781442889593360089100) (lf 12953575611) (lf 12953575611)) (lf 69826438094895) (lf 136349643374616)) (node (node (lf 8412526040113757855876) (lf 806241099852414990) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731143) (lf 9445723835731228196878) (lf 7449731143) (lf 7449731143)) (lf 1153058410315284664) (lf 136353804124246))) (node (node (node (lf 92919001325703) (lf 900814494748737576) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468655) (lf 7305550239107557474312) (lf 16040468655) (lf 16040468655)) (node (lf 123709890928797) (lf 9445723842328297963546) (lf 123709890928797) (lf 123709890928797)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 6051171644292049518604) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260004) (lf 8117459208518689669180) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244383)) (node (node (lf 8191210140077751713934) (lf 806222407751811080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 8781650055176219508748) (lf 106115691323553) (lf 106115691323553)) (lf 16040960177) (lf 139648580960286)) (node (node (lf 3288670217) (lf 16577708126) (lf 3288670217) (lf 3288670217)) (node (lf 1695945) (lf 140747824168986) (lf 1695945) (lf 1695945)) (lf 2072701) (lf 8264843990133075312664)))) (node (node (node (node (lf 548871) (lf 9150359763266782461976) (lf 548871) (lf 548871)) (node (lf 102266259734690) (lf 891811143516471332) (lf 102266259734690) (lf 102266259734690)) (node (lf 122609976631447) (lf 122057602613296) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 94568470126724) (lf 8412553059507934543912) (lf 94568470126724) (lf 94568470126724)) (node (lf 864788446912544936) (lf 7305604282303086018568) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025195679) (lf 8781496943784004911136) (lf 123710025195679) (lf 123710025195679)) (lf 3178785)) (node (node (lf 33537319477261) (lf 9298023803242437673012) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 6493947545257412608012) (lf 33539064504365) (lf 33539064504365)) (lf 8255283307) (lf 3187075)) (node (node (lf 1008894837821505688) (lf 1153019920025387016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 8191048001141289992206) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 136350985551916))) (node (node (node (lf 9463472261) (lf 9150548914451132366872) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 1071965574978715718) (lf 11879686309) (lf 11879686309)) (node (lf 1549304248956272664) (lf 129757136912476) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 70927023808577)) (node (node (lf 945853788618670227) (lf 1117002670025932840) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 8191093033839028895752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010329633) (lf 7305703376888051138596) (lf 70925010329633) (lf 70925010329633)) (lf 3424567)) (node (node (lf 990895282853224602) (lf 1035953272043389028) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905906333) (lf 6493992581253686394892) (lf 139100905906333) (lf 139100905906333)) (lf 15906726117) (lf 109962437615656)) (node (node (lf 125905424130211) (lf 990890333708189708) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512009) (lf 9445471634152094990350) (lf 13490512009) (lf 13490512009)) (lf 16443547861) (lf 14362935382))) (node (node (node (lf 11208351879) (lf 8412724189696705167388) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 7305541231908302716936) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810525) (lf 8191147086930162090010) (lf 1810525) (lf 1810525)) (lf 141304224555201)) (node (node (lf 3825410057) (lf 9298185926231953539112) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 9445624753240890982408) (lf 2023575) (lf 2023575)) (node (lf 15772459235) (lf 8781713118765142343716) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 105014166282383) (lf 9372062999808240975958) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 8707709956493916209164) (lf 12819325087) (lf 12819325087)) (lf 13503584176538181550126) (lf 13423050780)) (node (node (lf 11745435815) (lf 1062947927880466446) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 8781713106670514438158) (lf 7449731087) (lf 7449731087)) (lf 8523849851) (lf 138553498501216))) (node (node (node (lf 900812293645844612) (lf 9150359772062875484200) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040452263) (lf 8781289765007005958152) (lf 16040452263) (lf 16040452263)) (node (lf 1008927827197329564) (lf 9445795899922336022554) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244301)) (node (node (lf 120409073885339) (lf 7896161321232462676012) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 8190993956846249820172) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846534) (lf 8781641079862801956934) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211625)) (node (node (lf 53328528793629) (lf 806232303356608520) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288670369) (lf 9445804899425009385484) (lf 106115288670369) (lf 106115288670369)) (lf 1941681) (lf 105564391079976)) (node (node (lf 97318121824393) (lf 16577839214) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 108862389141536) (lf 14430150867) (lf 14430150867)) (lf 68726792364093) (lf 6346436649659320827928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395792063801491480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124066) (lf 1071955128611618852) (lf 128655344124066) (lf 128655344124066)) (node (lf 1108007568553853078) (lf 108864268189756) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358985951)) (node (node (lf 9961593105864873598986) (lf 7896071247040891846696) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482931) (lf 9445426594857286320136) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161194702) (lf 8781541979780278698016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227941)) (node (node (lf 88521223397517) (lf 9150593972437638709312) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311925) (lf 8191048000041778364428) (lf 68723839311925) (lf 68723839311925)) (lf 16040943843) (lf 3359103)) (node (node (lf 1008911880453062808) (lf 806229005090111500) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736546106338197510) (lf 6051252710184853962766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224480056518695862450) (lf 123156980039726))) (node (node (node (lf 1155205) (lf 9298167903037351002136) (lf 1155205) (lf 1155205)) (node (lf 12684992677) (lf 1071977669606621276) (lf 12684992677) (lf 12684992677)) (node (lf 6241869851) (lf 130856782774366) (lf 6241869851) (lf 6241869851)) (lf 70926889394241)) (node (node (lf 10268893331) (lf 8265096200508301541416) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 7305703361494888349704) (lf 1564857) (lf 1564857)) (node (lf 8657838113) (lf 8781442902787499622436) (lf 8657838113) (lf 8657838113)) (lf 3350935)) (node (node (lf 1302559) (lf 1135043458961997944) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 8191093036038052151308) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15906676909) (lf 86871619387416)) (node (node (lf 125906229469349) (lf 1071955127001006092) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 7305757407988951777294) (lf 876635) (lf 876635)) (lf 2040055) (lf 16644636792))) (node (node (node (lf 7305658333200028598407) (lf 9298275991627431346204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 8781280757807751200776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12839366271999406669852) (lf 8781496940485470027802) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9482770506747171569856)) (node (node (lf 101165808427158) (lf 9371981909726180720680) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639541) (lf 9445723832432693313544) (lf 8120639541) (lf 8120639541)) (node (lf 1053968771944571042) (lf 8707755012281399296048) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178845)) (node (node (lf 122606218076303) (lf 9298194964217533874272) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 8707754992490189996044) (lf 17114325151) (lf 17114325151)) (lf 16040943791) (lf 125354795368476)) (node (node (lf 15503515811) (lf 12013797408) (lf 15503515811) (lf 15503515811)) (node (lf 1695887) (lf 90170288537626) (lf 1695887) (lf 1695887)) (lf 16980599019) (lf 136354877866086))) (node (node (node (lf 106507) (lf 9150368779262130241576) (lf 106507) (lf 106507)) (node (lf 8781505959783715618958) (lf 90169080578056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1826911) (lf 8117306070738196004896) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 837756402579759250) (lf 8486511174787770613804) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751533025091634) (lf 87970325725196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076870067985174806694) (lf 9445804931310846591046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195245)) (node (node (lf 10625612834976808796184) (lf 1112485874110955528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933595480224) (lf 96766553096206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 111830139851395718072385586) (lf 123156577386536)) (node (node (lf 101716705222793) (lf 1112510064575086618) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430134419) (lf 130852622024736) (lf 14430134419) (lf 14430134419)) (lf 114852675792886373586534460) (lf 900812294651707416)))) (node (node (node (node (lf 1204359) (lf 1035937875659374616) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 1062947930162167856) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120967255) (lf 130854501072956) (lf 8120967255) (lf 8120967255)) (lf 9445881521099733975230)) (node (node (lf 113260302033030) (lf 9150449844055423057960) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482805) (lf 8117288043145546956808) (lf 1482805) (lf 1482805)) (node (lf 9371954918370892693662) (lf 8781641058972081029152) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178801)) (node (node (lf 121506572230797) (lf 1008923977697722454) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 6493974566855176880140) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056427) (lf 3178881)) (node (node (lf 1859747) (lf 806234502648332300) (lf 1859747) (lf 1859747)) (node (lf 127008023044231) (lf 8117288046444081840142) (lf 127008023044231) (lf 127008023044231)) (lf 7852433461) (lf 138550545711156))) (node (node (node (lf 2617319431) (lf 8264852999531353325596) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 1153052358504087662) (lf 15906349229) (lf 15906349229)) (node (lf 16846135515) (lf 140753461313646) (lf 16846135515) (lf 16846135515)) (lf 14167680481138641207360)) (node (node (lf 10671546515) (lf 8486466136592473571368) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 8781442887394336833544) (lf 1564851) (lf 1564851)) (node (lf 15101321377) (lf 8781541981979301953572) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 52228882915343) (lf 9150548947436481200212) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 7305703363693911605260) (lf 4228341791) (lf 4228341791)) (lf 69826438324327) (lf 116558433779736)) (node (node (lf 8412526040113757855906) (lf 9530433550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 8707754993589701623822) (lf 1925339) (lf 1925339)) (lf 2039929) (lf 123159530176596))) (node (node (node (lf 1188972292462395396) (lf 963880282023968798) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142112670088899641358) (lf 5903597689503081414664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 123709890978005) (lf 8781541976481743814682) (lf 123709890978005) (lf 123709890978005)) (lf 3178761)) (node (node (lf 17044376608787) (lf 900815594528817196) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526453) (lf 8781713103371979554824) (lf 12953526453) (lf 12953526453)) (node (lf 15369789605) (lf 8781641067768174051376) (lf 15369789605) (lf 15369789605)) (lf 3293533)) (node (node (lf 8191075032088930599054) (lf 9150621013826612281444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567457) (lf 8707854071681992327180) (lf 70922862567457) (lf 70922862567457)) (lf 131407411994799) (lf 105563719991326)) (node (node (lf 1384489) (lf 16577331248) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 120956614574106) (lf 16040845519) (lf 16040845519)) (lf 17114816731) (lf 139654889193596))) (node (node (node (lf 1206980094170578948) (lf 7896017203845363302440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381430828) (lf 120955406614536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 69825498701855) (lf 9445471644047699640352) (lf 69825498701855) (lf 69825498701855)) (lf 3293455)) (node (node (lf 981886983952621714) (lf 9371972904725949218860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845873339) (lf 108861046964236) (lf 16845873339) (lf 16845873339)) (node (lf 8120999977) (lf 9445795936206219739228) (lf 8120999977) (lf 8120999977)) (lf 3162479)) (node (node (lf 10625756967207516209176) (lf 1112510063367127048) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15369674953) (lf 122055320911886) (lf 15369674953) (lf 15369674953)) (lf 2007251) (lf 138549740404776)) (node (node (lf 828755251310133384) (lf 846775146974248992) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241820755) (lf 120957285662756) (lf 6241820755) (lf 6241820755)) (lf 141304224522429) (lf 8412471985918548705304))))))
set_option maxRecDepth 524288 in
private def p26676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b62620c44702ae3992588cc4116422c440838b4c98833104081811118a93106645810b188139de0f380629ceb1984739c7110cd939c60da81fc9cdf0d842f487aa9cdb0d846104e6b80720e2a734c0291c01343614c8d0c9ccf10ec2374e6581f2398e00f809e9cc3177c30f4e5f8bde14a272ec02903ce02046a282808d0b00a43424e5b91b2232c31688dc84e309c41684c438cc2017258ac5bd009a105a182c299069e0c12585cb0b021e04140898b149617310c08a810d1615310e5928109188539662f787aa8a33162c28c84f30ac51ea63d687a70c5a1ea272bc4b508b1385670a80a29cab0a641824e5384e6146c10844158b7a10520bbc69302ed39461ad827e9c9f19b438886611c9b033402e4e4b8a3e165a724c2391c8f066c10a4e458a36084a353c6b70d4d390e1f785969c8313642834e0183ce34c237bc6f70e22380271fce270b2d38f626c85269c7702e46dc4e3986c20fac3d24e37819a018a71ac0cd02f101960f380648cc704dc04f406586b6033414086a30e16198c031c0650002018a718ce3108d9388620284031c4138ce338869302fd38c62028e2f8806388a716c0391c5138ae24b85bd018a10526fecde30932027c1f78dfc9c53066c0e14e278a3a0f02712c51f0a3a165a711ce21078136862de8da09c43146428b85969c3f0d6c0bd4de9829237a270ec4450a320f0270dc4c507d9349e69386f69c33111c07d4e17833e085a70ac5570781380e01a8e029c27146c11c8d7c9c23066c1074e0f833606f2706c1170111382e44a8309110d382625384589c0f0d6413f4e05803603f26b2c2391ac937de01a819b1bed19d635b86749c0708e404746938e0a1a4a700c6a104fd375628d82171baa084a6ffc7110db137f602684149bf71be436e84589bf3146c1e04df7847206f26fac43b093937ce1398df18a3635f26f7c5ab0c0d37b6022809e9bd7146c10b4de9888e03e26f3c1250111379601480809bc716f42dc84a09bc316f42dc84969bbf066c0124ddd8582164c278468580fe19ac336870f0e221a1433080e10016017a6edc127032d3766014805e9baf0bf407d468b8e0a1a2a6eac19b04ad02ce07180e501660acc0a04dd38336085a6e8c1510939373e01980709b9b012c1d683a49a97078c6a54dcb8072372611b819b0381371e6de80809b8b090c1474dc38bde08b408a85291a2a020a6e0c49f0dbd0da61b4837105a136fe14e829b004936f668a85289a9300a40f38d489b7709cc05046a58dd61a926dcc06f00da0bb406b46fb8296053c168449f8dd61bea24dc49f0776126a2adc3bd077e12622aac55b0aaa0f026dbc0c1082536262dc83511b11187e2dc861e85df0bbc1004db5852e0b8c1564db3824e101a6d8c05d0cef19dc387865e9b5f0aec15b81669b5b1c2c3314d638b6e358a2e6c5b70b9936ae38886f69b17362c15145c985e2172238cc2bb056e057235cc6b90e2f1c6438b4da9887204fc0704da7858e0de26d2c6bf0de9368e68c866a9b430fbc20a4d9f8d861c2c33d4a8982162a226cec1d309e5366e5838d9982062f922e3c5b70b8d1abe2db85c88d5b16a429a86048d1b16dc17785c882c716a40b142b385661abc346465d8cba1ab2151c291054517562dc85d50c35365e09f8bd48a7314e430442b1852e0ac26cac29705be0ab20b1c5350c0d057e0af82c702c5364e0bc866d1b231c443484bdb97b6042c60c4d8f8b6e169c17285c69b1b13342794d8b8d761aae38986aa9b13178430f4d8783b6156427a4d8582222f526c1c10b02062fc2155c29705550abe14b82ae85ef0a4c17b4d818baa18726bfc5151afb066c1084d7985da35e26bdc80f084a20226bcc0bd01b1183622080f885530a5c15446098c1a15ec3044d778b7a02f41f784129aeb16dc2d1882a9ae716a43058d718b16139a6b6c5b71ad935be2d5860a9aab16dc6aa437b8b76075c26a84f081bb15ec2c6840681ab037415d80d486ef0dec15b8376913f228c44c862d113d35b617785a50b9535ae0928d69806e0222379c2ed0401196e32d86f29acf094c6b2c0350115358e17585cc9ac323242db87fd1aae23226afc03707151a76159869d0d5f1c343574d5b8b6e356a6aec0370115356e17785cc905f20bc16386209ab30b9c1768194848b0914045482f8b72104c2c6861a8407074c27a41fd83fa0ae4101482b85de172a414c829105620bc20c88349aaf0bc42e64d5585e2172a6a9cd511182232420c88b89aa3354445d841b116d354620f8425116920a6413882d083620a2413c41f084a209a6a7c1db099a13c26a6c5a30b89352e016821d1a9302046a3c27d1a8b19b438886a09a8719c436ec7050db935061f885969a7f16a42cb4d3d8056079402f4d3b8a2a0f0234cc6eb0d3134e60218d3784ba025269ac4470781344e0168d13010301dc0404d33803a34b2698c04100bd17262d085c89a5f0904045409580f20252696c233011534ae13280a08d7f1c3c35f4d298d2a349e38886609a4b07cc0374d23803a0e2a690c0430129347e3358d1d8e1e19da68dc0d105a1346638786849a2f1a1c38886789a2b1bec37586729a2706ac33786978e161a5a688c3d70141343e1de83ec9a1b0d442f08304837306bc0dc80249a17074c2784d0983a60e6c2794d07817a104a40bc05307510b6e16a82db102d) (q (ReplayFast.packedGroup 6 0x2227cac5e9096a11722f0c47108de16ac2eb859686a317841a8861c9f27370477a4f918daa1b127c7c3ef080d3e3622584491f17137427085969f131b741dc4f879dea3d4434086e09f0b147c1e04e3b9c7601b27c1c4190729200620d88009f0304e46ef4f7f807a3d5a7bec40b090d3dee06284169ef301146954f778b52139a7bac43b1a753dce1e5865884d3027c13480a09e3b066c78e427184da09c27b8c41d02f13dbe0ac815b05a109a61a982689edb0fdc20a4ef589523bd27b5cf67038d3afe0e38041078a3afa7b4c43b08d93d9e3308e731bf9103e20783fa9ecb06cc0124f63856e05827b0c13b08720382754c3c71d513d7e79583c09ebb00f47274f5b886e04e476d80e09eb300840e14f57827a12b47a88f5582f23d4e349867c9ea30f3409e80929e9f035439e4f4d80860f2409c81031a3f024c68f807e9e97142c2934c438336310a7a4c1e51a613d1e17180da9e8b03346d44f438a363b427a0c211042a073c1a682769e7f129c22a4f3d806e09040474f3b84a600d40474f398cee017a26bc21d0101067e0cf84d69e6f102c1c94f3588163cce27589209e6309841084f2f879a04fc04b4f2d8816248a6f6c15107c237b26ddc3e31b750e4e1e384eb07253cae28985110b2d1b6e36186da9e53196c2834f27858e3602792c273042d3c461e68f109e4707f43b84f2189c639aa78fcd9f1a413c7611d81c09e3710fc2208e549e3308740f08de51cea376211ac515046a084278bc4490b2d3c4e7898e689e2b39d403f4f139cea3792788c13f01253c3e1c583890782137427083f1088a165a786c40b0f5d3bae11d8eea9e1739cc0424f098cf239cc0414f0785c23c162d982ac849b09346ae4f03807a017a780c03909c60e3277fc3510bc2188a77ec4cd09e13bee12c827c9df3027c02682d09def0fbc2094eb9879e3ae2775c03909c614540cd8eeb038a070417082ac81cb10dc0724ef5886a115a68dc0d31a353b1e21a8ec69de719d403f4ef1869a3952777c4871ddb1ba43624eeb89c214ec774c5ab0719068e28281a30a013b9e3608e7300fd3b9635f865e9dc70fcc0574ee18bca0c1276fc2d1018702fc06180249dbb34740494edb8d1619f40494ed98bce14aa76bc69503553b562f4852c9cff08cc73f4ed389b6140a768c3df1a693b3e72a8c549d9b13641c54ecb87123b262d784e69d8f129422b4ec58096009271ece3d07153b0e2f485289d8300ac0f0805e9d7f102c32f86bf07293af6746806a9d7708cc6ae4eb9807a34da358c3630d621aea1cbc563093613a420483969d6f0994051471d886e038a359c6b30e393ad627684d69d6714a4758c3b708b13abe26f84e50b2d034606881ee9d5b1c1c2a540139a3210dc00980e09d5710d4365401380261962754c4eb05413a9e1508ea38a96385638386c69bfb00a403f4ddf807a024a6eec2251bc936a601e805c988300f404a482f877a0842413c3dd00a236ea391c3dd00a20292389c0430e23102c1ca470f84ba3482386c13f0d7a1536005809283ef142c12e854c83df07bc0fb82d08e17010c1ca470987ba014404f47058096377a059c07b01651bfe1f08dfc8a33160c28c46f187c63852375c22f1d451af603d8da88c2b16e441746138856209a2dac5b50c290e662da8612872f0df41cc40e780f6039a072c07b01c9038e03d80e287270df41c942a186fa0e5a070c07b01c1025e03c809685230a44150409980f20262049c07901250e561be839480ff01dc03f408380ee020a042c07701091ade1f08c408d671af435945778e1a15da05ac6b701691a6e35b869a8d031adc34046cb8e221b2a34ac7110d291ac638986b08dc71bac39146b58dd61ad236ac7050da91b4e38586f08d871c2c36146598e1e196200bc70f002d1b4638786fe8d9f1c3c37145778e1215da1dcc6d107711b3636783b88d971b341dc46838da60ee232cc6cb077102d634180b4802f196400b4d21879201e46904db780660e2a2e4c5b70b91194e3298d629b3b16ec6ce4d8d87ee36da6c0c5b91b01361e2dd8d869aaf16ec6c64d4f8b6e355a6a6c5b71a9920ae2db882a8c3716ec6a742038b76080a16ec5b90c350b6e16e82da8c4716e4311461d8b7218722e5c5b70b9517162db85c48c4316e431040af853a02ba156c297055913ce2dd84f289ef16ec27b44ef8b7613ba685c5bb1a1513c62dd84f089eb16ec27a4d098b7a3422683c5bd1a0d10462de8410882716f420944178b7a105a13ac3e304e916262c48ddc9d4b0f5c6f6468d8c8e1a326bfc23b1afd3a8e132814501460ef46be4ea180a20f746954e9f8a9a1224381c7030dd31c143744e9d845e35f2621c22f038119b6040866d0e22310a74dc039080a3a66272838c9c2f10fc70b4ddf8062377a74bc22f03793a5620583b9072a1b3438886c09d270eec237426984d20b42383c6eb0e0d3a4611782650336083c6be83bd0a3e0c140514e8d808e3a32747c23301193a3602482d09d1713ac2804e89824a3a1e01780889d0b107402e46698d6e19a2741c5c1125101d608d860c80e701cc00c80749d0316a43034e7f8a36099c1084e7d8bde116273dc0411bb139e606684b302fd071e0208e4c837f071c00e81be84eb013c13a80a09ccb0fc42264e17887a165a6c8cdc10a551a1e388868698ab147470b46d99b22) (ReplayFast.packedGroup 6 0x3e6c36450698082102c7778394a0cf10dc08380e0a02f00bc11e808aa013043c0424dcf826e3f02385c3ab070d0f0e35f8d1d00861c2c0498409202d0e460cd82fd04290a8602082a080cb01941c8843b186e0f1461483ab1b9d01966e783ab0722019426283c318520f241e28b83186e05448044dcf872201941e18e1a80cb0f0c0328a8500660ec41c590671b9e30a2833c065150a0ec41c883c3078a419a6e7c04b074a13342788d0b05960ae406b8dce80cb0e441e18065097230dc1e283cd18522e0c1d58051074a0e8c38480a11fef031420985911fed415e112808080cb415c583805917ee0e4406a8d5d1ad2033410c81290e86307c25b8c3f0ae20194609505797ee00a4834807f0cde36b482b83ab038e30a282bc02917ee41a403f866f1b5a016406a80cd103a018c25b81e720ad41a65fb8391078627b44f7810102062f9422083c108de100c28e85e0a0cf30dc82dc4b907d9348e01481111ed50e466918c29078a30dc1e48b8307222a140228ea51bda00cc1d88e3a8723348c6148059078a30dc1c884bf07d62fdc06a8d79819a1cf21c8cd2300b230a41e28c3707922e0c61883c313da27bc82d85711826079c6bc84b317ee054404f80a3009a013c6c38369032a036437982f10ef61df41c884250eea36843b94d7980b230a41e28c3707922e0c1e189ed13de1ddc10187cb07221f0c6bc8743019a2fdc0a89065813e0654026804f06d1416e61f84b10b821f342e28d5b1a9a16943bb88e703ca301282bd05b187d348e6918c37079a2e0c02883c320ae1c241d583a307de418e0628412a0af348c61b83cd170601441e183ab070e0e9430d8d109f6b03343fb4d239a46415c7da5061875e0e227dacfb520b9417e1d7806d074602f46dc505d87560e22779c4591de61b827dacc3b006e3ed401c8c04a0b715c46094fb5960e08ac1d98fb4a0af348c61d83c307660eac82b83a3081a101c2d7838b1abe00e45838c0520b308ac7da505787560f0c00c8055071616bc2038591081a13c41d05055815a0fea787c5ab080d348e1e189ed13de14547c283c10886111c1d58f8b1e1e348c1c38019074a101c2be85ab09e23fdc29d82c5042e08fc72a5053891a0fb2828c1510e11404e8098082a09f0354414504d82121c32825c037071923c647c842911e1412625b84ab1945411e02883dd0745411605e8414a0870b1c15b80daa0831d6c3a8841b0ea53d6600c8f58a07f0f4c1f6466d807a19b2035cf5900d540f61e4870aa07704fc6ef50398472022a81bc3d7013d40d623285ab0c09406e1ab86209f4f04a404748eb882a3e9c20948e99d5e239e01c838c91cb00f47e4805e91c7406c59f48e191c223ac472830911d1238647088e70622238a470c30d062e2382336c0290cd940ce05c8166a063079c0f28a0a817734342b140b7817602dc0124db1807a36c404a502f8ab20e92816c9c5007a25ca785c1270bfe11d2386cd191a3a0f3438646bd9e5e1af433c80051e1540ae01e8043149d334606080249973104c1d44b318b7616e42b142af8b660aba3c7c78f169e2cc4656c22d045632b25a7cb4f19a2089c65a4b4f8442087465c478f95f62cc45a7821b16711e263c58789083e1e3a814c353069e37aa813c5a50b95247e48f9027103a107c410502788461084494491f923e206c21589228133010c1e48098a04b079c0f18ab09663089410f82231661408e32e8714a043010c01e8ab6a03f0efc047801d0429407608480829283014c1d2493f80ae36fa35ecf2f1a2e1af2414c8290c2624ee49d8421083a250249dc93f084e251a309c4290c26108c49d501b88162d0a76ec03d1dba19aa80cc2250a51405e09b84988a9b15340705015821610dc07050139a86115a808c0430541403e0818225010540361eb83eca017184424450098146127437f8feb08d9401e124808ca00b006c0444dbd9b7a0212801c44702921262800c2411fff145410a4ffd828a027a7fdc02304293fe617e80fc9fef15642ecc1db09e107560128dbf03aa0b422ebc5d70bb20f027fac019004207127f9c14f01453ed601684db1f693fc628d8e9c868f0d1c72a4fef80a20f740504fed8b9e0e627f5c64106aa15746c04fe98b5a176c72a82b7069a35fc1554fe78c563f9619e83629fc7155430e493181d60c12497c92f115e22b427c88aa925f24c427f84fd125d24c649984fb12613f8600c83a49c1310d47044fdf88760f7c1e04fdd805a08ac0404d1389b6344a7ddc37d1f753f6e2758fd98a063a4632d86c68dd71bac7484fd786ae188a7eac6590dea14a2122c03504893f4e1de855b092e0d5c30e4fd188763ee27e7c11b088211ba7e6c0291f97044403f4fc99dba197a7e3c6dd08a93f161f08151013d3f0e76384351f113f0612c80a28a23144c2888fbf880a100c2cb4fbd8272024a34dc69b0df93eee754850b0d993ee61f084989f6f36ac2934fb58a4e34540404fb3886e1b2a7d8c27d012e3ebe68e869e9f5b13442668025074e0e941ec8d8c9f5712ec2384fa987b235da7d3c3d907493c9620184129d5b146c79246839d5a1a0a7d2c5db1ca934a669481aa82b3056404f4fa3804208427c2c4451f093e8622284431f153e7e24f86829f3b010c1e480928d9b1b0c3664f9b8d023d427bfc0cd1efd3e6612e80969a6f0f3c69b4f97823e))) (q (q (ReplayFast.packedGroup 6 0x9cc87840bb84e6066c05d8df2a29b17bc086845880eb051403a514b8672081c19a51498a1637f28a3c6871ec1451628583c70cb1450e28583c70d9502ee11b80bb1bd53eae21d8faaa28304dc071431d85ea0c7289fc50b0a5144f62858a84a27712ec2364eb3844617bc0898eb2a273066c11b82a503894276139909ca26f0c8c238432b86960cac1b9513581520092899c2b701ad44c614b829b0385419e0029066a25f142429441ed83ea07b4168512d8816121a895c0b905a139461118e50a2531afc75440f181420ef41f08025042e027405f80f0a24b04ec8925127846e37ca892c1051c3d448e1aa83490cad44161ee91049cbf088c72f4e6387c2055c73180fea243345c012511f81ea085a88dc43722351b660bf86d908b93f562858fd4a03f407c296511d823e380a88dc10708ad44661b084af02f5445e0cd82fd046e083a243c13b0872121a80fd1170501381611e82fd023a407c702808ea22f36ac35051158bc20f02889c34b06e503c61a780f102c144461b082808bfb17f470b510f821e05ea6c2c045006236fa6c1cd831b0a2f7a7b2c1bb1ec905660268158a21b10dc0858458a217043c64f510986d60ce2134c04f04d1441e13580a2a20b16ec2de80510751327e5f8811517d9323e6478115193d2a4e21b843515253bd60888ef4a20706fc7fa8285014143be0f890eea20310e409d80e2a1ff0a7414c80fca1fb0ff480950fb82360514731860ca1f3066c77850f789d60a8278bc44b1e2d3bc610a8ef1042143d60e28fe99fd214ea7fdc5151ff543ce01180f68863170421850f187c205440514ea389d63a8a877c2a5037d3be637d8ef8a1db16f406282d081d70ccc07583389ef30f5c7bc50758172035a76ec3c71db90d8e3148362a0d308b483a4fad8b0a3eb27adc1071eb5004e03d80128dff1c2437f4da38216368a80ec3c520d13e6e1e48f9a9b8701dc6e141538982054a389c3c90e2540260149008995b08b480e4613844a32b22dac0c90c250cf619e85b4a0230f248084f6786823d9a1c8c23707213c2e2638f0a9fd30c947f4506f8a2a41ba875c0370711067e28e819e855f0b8c1574d8d817a368268bc5bd1b190a9e2cb82a70389039e68b80e68fbf1f743d686350fbd43a602583af1a493dce2208f72a1cf0f647ba50e586c209fa85ec5c12179438e21a84869ff70bf47fd80f6a1c3129c805429382160a4a14ac26720e10a4e14a829301c9437e0a38367032543761e883af1c35342e2668d0a9a370eb46db41ef876236da068c441024211ca036c1ef00da034403741ef8092011c68d81ef00e5436e11882f904c6083a86cc2f90425435e115808490bf102c42f4d39895a102c1e284868e07010c1e487031a7134960188d24a1ab0f441d1505f805e012c1e8905ea1a7090484150d187b20f02867c0f90776027a742ce8507293d4601e8f50a143428433746638076198a866c2530a75432e2d285c49c47100c22f8e22a19313ac3da50c7805239a473a9056a18b0df421a83c50cb1427e26c8386a0f3035439c506180821c427f8c51504213dce1e88d3a9dc300cc83040f581ea3b82049c3cd01253b7603c80431f753a961f78410830f01147528033076240340c3806c9bfb10d47b94b11843a021228cc5191ca92c2e1e9909e87330d042e982f70d660e62388c3c50e211c5e05e80d68e2b099c7f846bb96162c42357c5b31b691aae5ec810b15f50a8e2cd82a28c93192417586ae8d53049c86145a18b42171232ec3550c4116d631585cf0b6917ce76e8dfc86c7173c19e86a90d56197438b86bb0e2a16d41b184a90be5368e21b90791b46020a861c5ff08e13d9e2e985b48b4f00a401e8f6700bd0b962d382e50b950aae17285a7055536562d98d94873b031c1ce8da0a1831e9c32987cc9a8b0a046a28082a17f16946aa41538c32054c24e47039b3e3aa22a7c54f0e06121285ec7b72177353c6ad80728ddb1a0437650b989561f0a85bc32b06ed025e04b8faf04fd3df621a8f7ca16b044404150b380620a940fa81bc85b309f416c827e9f4f08f47d34035825200d226bc02d09ad3fe62208ff8a16318042cb50af827e239279ccf391d71429e21d83d3214d42b6081807e9baf11040908dd6a1570bf407b50a980a20092853c4b9093941ae10d906aa14b3ae412e90a2a10b42146f5503b879a40ea851cfaf04f9023611e808c806b00d4851424f806a093c0454e7986b639e2851c24f011d0de61738378a14336b471b509f897e0fb284ec51b0ac5426e180820ea133010c754482f89d622b2119c233105d3f267e4805ca12f18443dd49138c62244a84ac02106f60e927a4c02b1e910a861e382a09d470f1c75182a0a12700c46215091923a18c44aa4dcd87a23732847c4cd09dd423630885c11271422e2e087b6a1133b940305087841e008c07e50859b12158a841c02f0115420607f8023041d34c60208d311dca3aa283fcd470105376e1b58ddaa0fb047c74341438152050c07c507b846e35f283cc10b01c1350e6a180828b7f094428a83908a0316fc6c785050a02077c26c81be9d3f027c050813704b23a7a83bc3e1013d41d62f7850b1b7941ce17180d8a0e30bf410943c387920f0a837c23b1c8d20be132808b0032007441780a0a0db0954046506b86b60a0271dc0451c763a927cdc7130086) (ReplayFast.packedGroup 6 0x48ce26792318a6a3dda174c3a112823bda0c7c18f05d2064a87dc3d721f50a5611882949c8f08dc723522f805a0202916c10b17b948ae84c8e159c2a48a6275850b078e152a913c13f1ddd249e20f89268abb1574912c3550c392d3e00d801f00dd184e3098b4ea447008400e806ea44308741128cc4a43f165420a520d869a085248cc6270c5a2462851c2c30b2a104a7fbd0a30129157e823805107ae0e943848ff71a21076e2af81db23d53e1e77a81111f0e1b8400086751f953bb668d83ad00963eb49064d398e223bb469c409786b6025a90ec4d9209548460198db7071216bc908521b826a3862868c44721a148661d88b0aa42f006402a8efd071548561d8905aa4271454908c51d09cd0236091808c9cbf142c72f505b87a6416a907c157093938867108fdea2df089485a86730ce2127c36e8ec3076e45ba906cd1b1d923b82892c709201a124482342e985d2036226ac6710d2612b489241d783ae1354279520b82723e727c7c0830ce619c424f86dd0a573ac42954eef879a102c777903c8b4b16947c752098b8a17342be82b909e1481e27181eea40b04245b85203a3221f42771c2cb05720362074c0bf01d23b8a900c0a106a6027a2e9c5d305ed07b601881c105c207b47469134a3ff042c03f43f787ee03040574e8f823e3a3a049c03d012547f614d8299045e083a8fdc05107ba0e928fcc61d093947ce3019160a31f07940f18974a0db048c83650a985360a7485450ff823643fa423c25904ba211a123c2c1056a47cc8c782470401463e14d829709c6070a8adc515231d3ffe12c915a9d5b0a6c14c8eac908f0a6c14c8deb147101a612a815c80cf01a403380248fc743fc4fa47ab85360a647ff47a1819a1ce20b9c23902df0b0415f829b0532083c10a851b04ed05ae0b7817302d6211a0b7c81902de1f8a3cec299052e1e743d083110f5547de7d78e50a0030a6c14c900084a700dc12991f2a3eb09641074249849204ba8cac29b053246528f9c29b052e138c0e251f184b237aa8c0c1f323013b1614d829d1d8945c609d84392039398e2238e62808b01146df4255824243fa047c255011d43fe22090fea24301441ee9171212a448276cc4d91db211b28f7c68f02f1475608991d4a3db37f433551eb89a613c2843c231210d44a689486f4a3d3080c847837b0381479e30891bfa37e1b1a8eec02b23b947960ab80a49f73111c0ab8fb8a27710ec89d51e384ca08c417e820ea3c30f1c20590610c22477e36286e90909477606690889a6300ac6984e57886e041c72b51db80823eee1e38fba9a63079469851d986fa10d48c3c6cd20c13f662f49186854313ac0f284db1fb20a82844c04103ca422475451d785fa04d28eac5ef08b9421e2208121210d474e2e0840b128d3cae79591a4a3a3196c2824e3b830e38ea34dc69b0a4d36fe0198dbea38f04ec8e351cf895a102c4a251cd89d6102c3e251cb92b6353c41c474588461d128e3c439238d472600986d6a38f102c69c8eed072538ee01983b11c7546be26d88fa8dcf16343034487817a105a070c40b0276121c21c81050dca1b9c34386c3235e03824ccc3eb128905661f08158932f26644cb82d0846b099411a51818062468247dc8fb10d613f447e4c638222318a65cc265230128ee51c8a3b05a12f7e2ca858919712f6e5ed8109022a2f7a8e2c6110fa1470e0818be2a383280c50282d0a37f1c1c2a440b9817205828dec60322d942c62ff916c8bf717ec85851bb97de040c5ee51b984620842749c3bb1d2637bc2384a89951204440818a90a36f07ac6e251b597ea043c60e509b8b6206f20f5c1f103d60b42674c26321353236646810f022a3272646cc8d022233a28d9c3eb1051435602583af21a946c616582b901ad46be005871083ab07540ec82d0a217327c8858c1982223062843c2fd210d46b60668bf4a327464c389518b826e462a8bfc10b0e1919261e984b922fd17262e48649032d46ae20584ab0c2225228d4c3bf08e5469e1e68fc89c9f040c7274e678972399a631c10318c5311664e810b18894696301853a95132a2454f500b879e10e409f900aa3470b3c15e80d6a3430a5c14d81bc86cb098c1b2828ea33f043c53d4ff982423fe28cec10f02222b0a8cdca75022229fa8ccca7d1f362a028cbc56b150946561338dea9b5319a46d44e4f9c9e01fa8c9c6bf0cd5464630787a90c5e18c43e6518f85320a6c10b50ef848643ba89fc50904ca3a726e2c36b1b8936d62f4913e8b6316c46da43a780960e9a8c6c259222d424e0f99092a317096404c5189898a11c27e4c03d1f91461e2858524a30b0a5c14c8330a307379453b518184620a3a8bfc43b078545f612c828ea2f7052408c82fd1c3145e66ed907322ef065c05c8192a2eb3c5c07f51738cf61b0c3895069822a41a28b8c051074545be0888e56a233040c09d91189caf17a472b516d888204842384e8580823a12725c21718aa392a7b4c4b91ed145ae256912c9ee310647b85169820605e20c8c36d023206428b3c1e71a61459622080fe9ec3040c7b04d479a8e415a8b1cdf3154d45860938474a2bf147c108515d843236ec139851b1f45456e14c829b1bd5433e8678e0ca2b3370429650cf8032006c0a28117219d455e66984eb19bd45562de85b90935454e11185ef0a59454600c8dbaa29f)) (q (ReplayFast.packedGroup 6 0x2222279c299052e382c14c8297061a0c5c43d41c38386400438281c30b26160416082b505360a6427992770ad615a450f82010b8e079c3cf84e71bd6156493d44f3a32a13ca3cfc2971bed13ce38281c30ad20ad416082010b261604279879f049e139c504918f09b61de23cfcc150b1e160415f82b505320a5c1ba8607143617ac3cf879c89e70ad42c085c7058208042c782bf052e13cc12783750c0e1e8c0f3877d0ed61dbc3bf83170c6a3082279c5930b020b0493a84e724f613cc1d5877093a70eac6af49c9a4ea49ea3d1c98f24e225e2382c1c307aa16042ca83b121d648dc20341c38ad6070c4ee46f78a4e0ece26c81ee83870ecc2b485650ad63ab416082b50f46070c0ef81fb0dee0ad416081fb03be0a6c14c8deb24f208dc12c907f13ae174c4ff46f785360a6414e89bb1322266c1b082810d3e37ac3828d1d04b234844d541c39d5a15942b483b30f4627a414d82971f6e00c40de81c309b2272414d8299053a37ac382823704b21bdc5038a31184247dc69046f78dee28944ff8d211f5e43924e4c29b0532274c6f5823704b21bdc4e44fb78aca0ecc4d1c5810b2625d23d1c3d50b2616043d1897589ce07ba423c3b11c351e8e01885810b2a0ec41c48e1b080d0ece2b485650ad63ab43d183b3136a49dc4e788471a910ece15a82c10402268c1d98963131e3ffc6a586f712e625e411b927887670a6c14c83b312ea26421d9c03d05360a640f391f11fee09f41d98fb70d41268e4d1927d89b2136c8988972938f136426d91311389268e26c84db22620a6c14c899f12eb47c46a447a3856a0b042b582010aca3ab44e38a1f134625d401e8de50ce619ac24f8d1d0f4641642938a0909b244c601c91308f470a6c14c83b30f4549ee3be877b09f21de26a8c5950586079c3be877107d60dfc20a8d50a4f33ab40b752379d0e48e41d89236a4ef15944c2527583ce078c4b9527387d620d24bac56b12e91e8e8f880948def17ac1ae86f70a591e7e3cf83090f4549c61ae879c9ebf13847af526f809201ba936d213042548862a28398988b360c6228b0096932d242f48b4498c7161c2034c4595ee041c57a48ff98c631120ecc8ff033a07641074b5fa4422d7c10f8b3491ff0674012484f877e391a134c2cd04d1213652581e5165d2106619810b16111f6e25884a516d1193e327837689ff21c427f88fe8c5318cc31488588fa7210442647c98046085a3b1c7d30fb613fc3bf4483888211b223fc851109e13fc421447d890611f43b3847b0ec511f623e847f0f9149ae1a5816090b718b442d526590a2214c313885497b72f6c9328afc89071f443e184830ec949a61178e10a4cf0e9c1d183db06f5210642084fd1095459609a9165025549965ed8af5021a2c02931c627119949863db84ff0ee140de43484ff11f103c60ce804f01e13e3e11685ef1f1d0e6e027903683a30e6c20a41cd83a20732929c3c30cbd47be1c784eb081613d42438920a34f3f7460e504582721c348f750418756417423383eca05f00a49294561827a12a421a8eee89430efc250855b0ac20d5425e861c9fd712f42b94e33896217a48864e098bd23822684c05107a240bc7f7475b827a469a3acc6490cbd1bfe25c843b02a243c485386ff1fd63da23abc44120851d4e7e681111c651d4609e8f988e971d6c931875709fe1d2c27c874f0eb21d4493083eb0eaa107c3a9839b1b191d463ad8751208210a41cd8d090e6a164482252638e9e0dfc3ad874f0ea2109492f52618e6a10ac92f41cd839a009292fc3eb0ea917762ee82dc962b00e40cd8e9d045e457c28e869d9d5e23a42cb85b30389097e34e825e8c3318641a9849c835b1c2458a809e835314541094007835a001c0d451478bca3bc2896d12d1962079c556512d83c6079455c40e1878a038269cc4ad087204ec1e2912d1a721b940059146a4bb10dc03d91da9ae315ec6b851d99b2211628e8c5910b161132295cdff1b5614aa8b8c3c523b1410e1e883c0873f345c012839f018e105a7f2c5710b993d7e7d08f5e8bef07942d345f587a612fc0a88159014617d42fb84149dcf00a477390108173410c05c4ebf80523afa6c5c43b13c124362569170921708f461045f78b1a110c2ae849c8beb126424d84450ab915d62fa85750bed0b8614b82e105a10c6e321855c862b0b546c58fe486270c6c189890a86070c0c725430b86160c6418a890c9ddb00cc7764ffba3a21b1a038c033075a012c0384f6d83ce078c55449198c5e2462123c039048d0d9611883648657060c195493b847e3fea2dac5b5127507de1e781f693c30f546fc45d3821e27821a0c3410ba5275e08789d6852b146c14a40c181823db274fc3cb1d3d0e5e1ef83968d0b01ec342454f8796153a2f0c3bf0bc1496e2ee83c0a4b309646f852578cb6199a92ac4b3202542260159088a4a73d747e6525187fa3e1a927c5af080d493625e8c1aa28b0df48a2524b82160f3c09c80130cd63f2c00080051eb534a60158d291e0503d61f180f49f3f142c7cf8f4aa49316442735247843e06aa922c4eb0ef5490e11c9082a033142c80c524184ba352a2bec5910afa101a91fc5c109d624ca91ec6771ced48ee1e883ab1c3503d66dd851b04e600841e080a301ea37aa7ccc3cf1f3148e61d883ec82ef05dc33e523788ce43aa91ac5590c35) (ReplayFast.packedGroup 6 0xad42c085710b8e0afc2c781c30c3a13cc27f856f183a28f42c483811ef20cac043859309d613dc14582890486139c50a892f03ca0fac44f88d70c5e234a27bc8ed120624041f5862d11ed13ce02284ff07023de4195808705820afc15a82c3060e1c9c2798655048a15bc4da90f70d8239cc80486eb238113ce183804509fe0e047bc832b010e070c2c982c1056a1c9c27b86550ade1c140ff8a1503ca13ac279886d11aa0a2c2ac4727860e0e040228299052e3fbc143828311c21c162c785810ade15c4303465589fe01142b78a2c8c6f163c2c08299052e0ccc19881270c0913fe022838109fe0a0c7f789e3008a13fc14183811a2200ec15a85810ae2171c144828b03861624043850b0a423de42c983c709d618dc273892f07d63aa436387070a9213ac32a84db0542257c2e0898e8cab28642e090908c6f011411784ff8a4201142c9858105360a6427f84e70ba700e431b44ff856a160402285710b8e0e041eb81c30b123de41608297220607fc2e984ff235e28622e9c8fd10de13ec48044ff808a0e047bc82c1056a0f5c14b910303fe0afc2c781c30ae2187427f804507023de416082b507ae0a5c88181ff0b0215c42e381c30b1218b42e9892f07d640da2e9c2b50b02171c47d4381808a164c2c083810ade174c8c089748ba701142e983810ade268a1c0c3810072011414d82990ba618de8d08285041d174e117804487030b0402282b503fe15bc2c0859309ce15c42e381c30b12174c49782b50b2a0b0c1f583ab0702105406c88288ba716042c984e705820b0c1c583ab127d0cae2b78984810f01140e18581056a15bc2b885c7010e0cac2e9822f1345174e15f82c305820ad451d85890b2616048c084e7235e285a195c045010e15bc2c9858103e625d2043c1c3008a15c415a85810b8e15bc2c4859305360a5c04383eb0ba624bc19584e68ba7011414d82990ba5021e0e1898b008a0a6c14c80870ba70a14144820e810f070c022829b052e021c0f28a17065700e474b4087838601142b88a3f056a16042e382bf0b1e18742b78087051621a4438862d10dd021e51f82bf0b1e18742c0889f0656181c11888690c7221ba022c2b5010e15b42c085c7038616244ee879505820a6483787ab03f614dc02289c886eb14dc433432b913e396c31586350c6e256a0c3c02922cd021e4f48795038616243cc808710fa0cac0c389dd0f2a0dd450090c7008a25ba1bac08710fa0cac0c381c3099227b44ee8795008a0f5c16082b504020b0c2ca84150b020ad42e5837512f6079c3ba8777083e1df21bac50b00ee431c27583c724fa149c37a86bf0da2451479b8549086626043078dd0830f070c2c489dd0f2a160416082b50b2a0b0c4db899b09920dd44d584eb030e258c10085cb082a079c4698463917e107c463437587ae0b0c028905117bd0cae0e1858913ba1e5419589b706ea1e644d5437585820ad4275804512c608040f3877a8657070c4ee879506ea118c195900c88c727740e185890f2a0f5c2c082b50586142c2e990a900a20ea40138d11013e2f7c2e5849520ae371c12c86730bce1a9423145d382d21e541eb83ed0a1627743ca858105820ad482c85d3141e0114100897b0b96354489845d38b020b0415a85950586431c022820112e6172c20a80db22620dfc414432b808a0eac195898a88c7381c32b437593ba1e540e184a3097a195426183eb0abe0dd4339866b0ce2127c35f86dd08c63acc2e9832b008a262a2e9c50b0ba6306c82c8785046e284a2e9c0770e4e37f2231ca37146a3cdc5144375a16a403c91780830202174c8c282370fc628421b9c4a921c50a7616082bf056a0b0c14c829d01fe12744cb89b10276184425788628657431c5174087810e07e611e8d5c810f35746b48795056a35941eb858f057e1654161808721520cac0518209078207e41b98375219e13240928645089a105424d41f988c60b043ca89dd008a0ad40fc876d0f3a1c143b7476d88c60b043ca89dd008a0ad40fc876d24ea13ca231c58f0b02118c305476d83861e540228a2712f221ec60e432b83861e544ee8d650582021c8548045056a07e419585930b02139c93a87a30ede49d414c82970ef21db43b5927d0612289c43dca25054228323d1c985147228b46988a148f330eac8fd479593ba070c3cc87a310f60b0415f827707621e5243dc25d13d91e8e44487991b9a1e8c16082bf038609dc4e889cb22b6273c4e38dbf00761e6e8948f4a8f330b0415f81c304ee237c3cc915b139d1e6646f82c1057e070c13b82b505861e640f3803d0f3e456c51d479991be222416082bf038609dc2c78581056a262c4c2825d0ada18742e3898f10f60fac3cb87990c5a1e6a46fc8890f460b0415f81c304ee237c4848991131649f44b189d78a16149c37a86fd1a3a19d469b80010101264614d829903ce00f43cf89b7218e3794517867307a20eac24f83a5042e00642848e3c921327444b389c71322241e6f289059a2a3d2a46fc7a302e6070c93a88df120a136c50b902d0f3d241629085810b26139c93a877891bf14842c0859309ce27444b389c50542274c4e548898386162243ec1c30ae521ee48388df121214dc27c89048f470ad416081fb0f4606d40b747a3856a0b040f782008f3f09741e78ff68e0b28340f089788ab30a6414b887d0622)))) (q (q (ReplayFast.packedGroup 6 0x43cc10b4a1f87a20eac1d192170741286e0208a19886a3eea509c231046e284a50bce67142b0f4c3734a1383ce07945fc4a0783ce079465942a385aa0a8a279c31709e517c60888a06820b04145f244f38b3613cc81185f0811f047404746b18e3241d229cc32f0a7111461118bf48677114436542f786761ac417b42a3862e0a8a354c2bb059608022e8c415018a127217bc5d106760c3417b44c7877e3f4a25dc127098d0cc625d86a884a7094c19843198096499a078c26d01e10c4e18c831290cf0f148b5425184a2219a3ecc23b0fb128461eb8ffc92f70ec44bd449387ea124a507c01d1a5d07b614b81ec8bb70df48a145ad88da04ca248c49102c10c962d685db064a181a506c3571b0113ce16a84f2941313ac4e34a07827a347a500cd9f241527fe6cf8c4093f700a46d849f983ce1db24fac42708522322044c1230111278e1f08e1c93b70aec6d3442d9f2210b24ebc033088636dc92783888dcf10ec2028403131d14662bf86e684cf099c28c40e1895a03824e8c41321a210524dbd0f716a915d64db8575021e044c58047c98f9203f24e7d0611b521b224e5d0eb1abe0ff426c915908b52726112879f04ba00046a349c7878e3a9a4e2c19b046e42ca4dbcc9f15ed26d66bd8427085623ca4c8c6411b0107d60fa803100e6488c17181bc8aeb15d460c8991169915d664f8b20808f011c89a434b888e0f84907434986960d2405142918aea408c14849b18afa3b224d5c5571fdd26a62358d6e80cf0bb405b806701b1268e21d8470933f12c458d499b960229fc60690c71845265e92d8fe293271c64889499182262bf24c7cf851c7d139e2b284e693170d6c0878d44930304f47d8497b80660e224bcc3bb07d908a621b810d0452456422c45198a3637ac8dc8d0d0a3125d622689e092e70fac1c5495f84a23caa263c4c721852576311865692373b8420184051a36012c1d68033077610fc2dd8ec51f5a165a484cd4d21960e32481c4eb1289240668e850b0cb2003c69b48fda11e248247dce151e6d077627a8d8703ba344247bc4eb237e43da476c2371be123ae20188df9c2e44522ddc5bd0b760e8246bc0d905da32e2460c6030bfe15ca44fc04111131c441e284eb23cd21f64ad895d0c6a246a43dce171c5d21be15d82b702c921b621a85e91e7d21a60f0802b0ed9219e28a83910fb1218e2eb8dee90bb0b1415b82008927124c831409d8696059203ac075028a007c04e46a988761aa242cd223213601ca2acc3ab0ab11eae1fe909e8ef7142c82c474b844a275a073c13f207610e4073468d81ba412a2afc1cf0ef608021d4c0391b9244e447381ef07e6073410042a780723abc153437b8e06325202ac22500aa2fd217fc51f05fe391a02ac2190abe088410e84e300a90be61e984430781015663985650d1a2e5c28a827918fa0dec30d870318ea0f441d583a5212a015410a82f904ed0dee5cb8c7d04ba27ec3d585151fe206a4838802106f60bfc5ea8f8b0752410c1e08c7507a613ac63c815f027e21721d4c3bb07ea0ea43818c748d1b38ec54c80290aca31f48b38c750f320dec30d8ff08b7f0fac3e6455f8abe0864110886317da145403e82791afa066c2df8d83025a219c0df81c5006221a4346874a90ab215442c863110a12156317863910a921a60e7833905ce0802433c21904422fb42df906f0a2a3fa2431c515234a2fb23f1c3f107811f6628a906f0336138c01c90f48fab0eac79047c583ce42923d1d20102c11e7625591d28f2b418436d8ec68ef70adc13b472787c61c9a3bcc3f1080d1db601e8f388ecf10d476a85e9094e3f1c37c4745816e035a393c46708c211ac71842499aba09246b447058456379232ac4051c4518de6998e7e8ba700f469e45c7846a09942c9c0211a2116262f78ef28b03079463d455f843a2fa22acd1250abd0bae17585c689ff0d4c76f44f786a644aa279c59b062e0a42063c0c719a111a61f788ea87030ca47d243319e76138c780851108d64332195c3fd24390afe25591e0853b08ac809429b8fae1d143e241c38b82102c0f288c0810f1704066874680d33aec4c94045808a08643d5808700d2011410c82c1056a070c50f822b053628220e1c08700d2011410c82c1056a089410e829b1429021e034804504320b0415a80870386267c14dc16f09e6361410041c3808a01a410c82c1056a420c10084f313b5021e02282190f5627a40348045043e2772034c0450432164c2c78581057e0ad414d82c305320a5c2b5856f0ae2162430e85c706560cc40d084e7070226d44db89bb0386021c107821513360a141438265077a0efc497833307d61814034829c870301142b783310b02164c0d084e7056a15c42e382bf0b1e15ac30e858904320a6c14c822b147a083c1428287125e0fac8c8927b0fb213ec3ea43318ade011410c829b05320cc42e98a14866315c42b7858f0b020e043028045043215bc2b883810e0a021c15a85810b8e0afc2c7856b0c3a0a6c1618299052e09541078285050e09942798331138a057450c89f913ea11a409c91910ecd0e06022821905360a642e9838089e70a6c14b803903790e06195804504320a6c14c829703860ccc143820e8657011410c8d5c8387070c115822d1419070e4cf82291351021e1b58636808b0e040e18589008a1e6432a4045808a) (q (ReplayFast.packedGroup 6 0xe5a4f2c437086a316a0f6c9e503da2ff276bcff704fa003476b86a09e0300cc1d68ee11a36138474c84069dff423c277857d07192c460168b10832304dc0c84ef38e221b6c3f34ea78e0e152a656d04d0cd632b252fca5f0276297249fc3c5230d0b0616182c1127d318e753859a8be30f3401485f083a7088c0e945798af2318a753c1f709023e62102c4db14c1052e02883dd006e433c6ae8fef0e1208240a582051d4e0f02775c1e309b6491a76fc21f1d9b136c7a541ad9ef606b274cc04b07e60fbc18c802485f7045417d4d43806643ac2be817085f7350c3f341478afe492207dc14705f603ea72dc0cd0cd938be7ed8f369c2b142c8f64e118bb61b0479b41759aae05d49374d77886a3b2a376c6ed21c5344e766874a87ef012c6bb83f7037201c2647c22503c6344a623c4031c49272606e89188a97142c12e83cf0e96272427d854a983337c47c1845a962b182c6b78e988bbf2c5458345dd8bba0b742ef83c0921f17b448741a99dfe19740d449b58dda402a0dfc9b5037d2f9e77186f281f7046407d4b159862042c5f24a3ba1963c02488c911184528be0838c18931710ec51748f7878e23da496c10320890c0e2c683029257385464743f985320fe20ddcd4d037523661df88d8923316f451d4917877e311a134c2c104d1244e1288eea8157110c05549018a7a47ba34ec0390d39166e03c89008523166c14845f58442262a181c583060509a6165826889433844936440fa3fa2c521dec3bd0941062e82885f482cf062c03940c38186059a055c0ab081d24469168afe921f045477942bd857a0b3410048f182122f72470cb3f1c5e334a1fcc5e507f2165a43ec1e7167d1ea63dd87a91232244a3eec87d0f711ea6496892b0c4e24a20dfc8f1101906ee6c78d5b037d06ce15281b303763b7a31cc7a92322480c31c87dc908321045f348d98bca43e2442c3f70049216e72d92631191215e1ab861e8c534994314885b10ad1ece93087b290fb1edc31387ba8fbf21f448c89590c56245a189d1910fbd0c3e46c889306222212185c30b11c20c4c487830f12210c2e1ac830b11c11a363468e65209519de01e83cd1e0619dc04a4fa59132232c31588cc9f2300347604f098bda3c227c5c66f1b5a3c0a7b6c21d1e9b078c11f87689deb42847e547a38d9e1e8a342c10b086e1a123d1c409090917c601e85f08d1f1e8c04f43738ce21b74349866b0d9e044409e83cd06e63bd22a6c6910d1e1a1c68e854c9a3f002c68f487b880a21ea7a4c13d1c3d3cfe1ad910e9303078c4c04f3b9ee2438a1b9cf7106e536be113821d181115de08a810b171510066d7819487ff10041ff857683f748145bc41cd839a07ea60cc3c9008630623afc3770ebd365e09e8d969e23010c7884f39818e105a788d1731e213cae0168f4c983304e460c4f098962443276dc4b121f93b2e08892548fc739fc0f18a488fb31f8c20341ed8066138c3ec823b033641bc18081ec996b079465a4ec59eda3022759c40b11753a9e01283f9015d39e673c8a609d2f170474ac5bf0f6d39fe0f3884c9cfb0ad41608201234139e610d8a6484e344e4138907a9cdb29ec08a8a7e9cc308b41128c089c8f042c5394e4394f2088453d4e3f83e637124f3c43b13ce385a71ed18d181138be08a8c089c47043c60f4e1d822230c270ac111021e33aa705c0c1105107b60f681c48177146c05d4e0788461eda05dc3e3017537c621b914c9b53100c78045138a2636a21fac3f5082137be28a823f20e137a63818afa952b307454a8ad9088e35126e8d015026e126a186d17b18110bde18682f6872f010c68e86bf012a0e5c7ce4a2783ce289a6dfc43b07be37847104a2d83ce28b26dbc2b7055136c608b8de89b5311141e04da786ee0d7c3d24d9f87c247921c8c51b07210cae19591d49b23111c69d4d85822639e26c0cf9b1605057616782c902ba378a6bec3e31bf135ee7cd8b369aa310ec6fc435f997230541af8c089a8f10ec1f083c09a8b08c417e90809a83030407f4d3387be37e47c28d409a1b17bc01b90eb07160ff426c8d9123a9334624e90ed092d32e61ad8e6c993f01ec7d94c7da31a2f5263dc3df1f090cee19d8524872f04dc12c839698e7028c026835702c11a6e26d879a876b10e49134015802a0ed434d81aa988f451c10a4c199db61c725efc0371f4d074e26d81e303a523ae74d83e307160e2426f87270caa23aa5a6c23d01e928fe3348f48947b10f420190548fcf045473e41d38a5a001c18b828082eb074c6ab41719d9636da0b6c13f079a042c68f416b82d605d40b8816d0fcd28ee2d78e42929343546e681ef12f6342c6bb8070845317bc114462f928e18bc4a44a3980860f247ad80051e99187e730925b0c3d28de1f086e6946b0df421a8e94945b078c53b4a2783c62aca509ca13144e08c453c4a27846208f457d90d503be08fc11b8231043238ec5138a2d146a08640f7897b1d922ddc60581ef09b20ec40218a3717b22fac0858c0d1c361e6c1ea8c12946f07bc266859112f616bc1d88beb1b6601cc85f87d2946b302c51a8b7693af10ec4eb4a35946a311c514c103145128d60168f4d17b128b60ef823f046e28b4518c1ef136225ea516ca2d1ff128be1e984b90782389c6f085e0945b0ec45a74a299e12482a513c231047e3042512c2fd0232) (ReplayFast.packedGroup 6 0xe474d822f0336263c3738a170156239c7b4861704c609840f580571c1e00941728f471c15185e1e98f8524d20ca42b88e80875f130c858439f95ca00c429e839f075e2b9c30b856d1b9a2cfc5aa8b5b0ea212b41b085c10c2219fc371863c8c2f2bcc1d7cae70a7a0ebc573861715fe1c0c7cd8b428c2f011429e857309860f4c21d8de1076239ac4bd84031d5e185c6fa849695cf07cc0188169136f0ec403992230e8a27141ff49b58a0240dc4db8d7b136a29040668ae715d207840fe90890ee22bac87383eb15de12b43bb49b5936e35ec4da80cd15f200ac754875b1a153aa60fe84b90ada21a44268c15096e1dda4daca4b04ba1c0c52783d121ce34ec2b68a53088226d452c4d7b82d226dc6bd8a41019a2ba45738a4103c207f483c4d7b948614f46bd83d1075641126bdcaf110d22d141508b3e95e32ccc3818b2e936f15bc4db8ae715e229040668ea902d235ea754ca4105422baa4dbc9b702d2290c0668d7b87563d3a4dbcea9205635ec82080cd005601743ad865f0d7e26da820d02b149e28562b88a149af735ec5994ea99d520eac82d4ea98ae23aa457c4d4186a23502754d02b1d52293c5ab8b5b019a350e0158d429d53285401586490cbe3d1250aca5514b23aa426d85c120811e7e50a897a84fb078c10f827d00021e7a1d7c3d1075e41161f684c30ae509f60f1825d043e09f26e6cf9b0e062bcc5a149a38972268a1cfc3d121aa37341d7909520b60e7a820c6c70cb63a2a81bc501206e05a429e804b15fd40de1c7853d09d61c62816d22b16c940a679a8b36868f066c11783469ecf3ae4066923c9d233a2c74890989dc3010c3cd48638972399c43189a29beb368406290a69a3732047888c8488cf43ac2338d68941b283424c49b5936a2912685cb4310d22cda280c501160214f47d88ebb1846264e606870316f91c660f783b1211e1ed2280c5011a163d9c57b45f987a2274c01b8a1f075641742d785bd212a100c063841309720f642979213099e01142b980351d5e178430b85f9023e429c38c89930b96195a685caf716e63aec3d9cbef0e062faa3b6ce870d4325ec038c4670d41012e6e68ee11a36342c266804b00e114066b585010f661db457249b5895626d23b6c7170a7a287c1d585bd008a290c57d81e710d21db457c80271d3639ac26f905d1c2e100c712904290b315cc0228df50dce19047b447178e2e2b923d9c50115ca437438bcde915fd1a864bd921507623a943d887af0842107c39e90bf0f6d1406350923b0a01080e847820324121eca280c04515fe15bc280857110b11a8686e853d03de00cc1d8908f0ae21ed448484eb0f6e17045ad427d8f3e09f400687170d41408e2ee895a87b30f6421d83c09f6301147d44fada43225227d4c9d3143e00dc82e89c98afa27227b3c3d1006e41046b44efda1d23bb2506ca0d092d350e2e0894299df09749158b0495e710ec1e98d3a91fb25ec1d881ef1d4a23f24a5c3b11a85250e0f284db00c2495c2834501960a142c2808a4115de23dc308857115e5140628584eb098a0f1c29e922b2132096436387070cb615242b88cef0072066c11785011e7247a458486110b8226cc4aa894b081e1064201894299df33bc3088b0299df29641508b3c90b314f40a6c43b09720f4c6f08f85142e1b9c1e084c7024e3da428c8415058e05344cb90a6817b02f4605471b98123eb460a47178d2a3baa359c03103e6424c117885887ff07cc0189093045e16c470743ad87fe1c6a1d3c6b31ecd0c6609c916881c304e467740bd981e03845ec404b875a00cc18c83a70e2e02f415c84f100950e9e77e83a6910b136c65743dd87ba22148904319a12a3ea418c4efd9dfa0ae43a24f919f622462631cd1d18c5367e26d8aa8910b47ec442861b1b3d06ae7c881aaa03f496404a50158a364212753cea71bb9404e01d9076a0173114804c12d0e6940060668bf69ffb040c539454f89d2153a7dec12706d645e2125c1270496180c8848ddb055e47ca133d02904cd0d1e8af9269068e0a3a1acc6811f7906361ac818c9fe709ac7f9468b9a3a1a2a75ace9b07b6146c0cd8df9087e10f470b8eaf1d693fc61168aa89eab04e47aa8f809fd301ec7dd442da0c2102c2164fe3828a3ada6e8c0cd15ed32ee6f086e68e0308ac1168cba817f375c7fc8263017e0592345cd970125157e0668bea838300e46bf84e30476066c2af81c087730df421b80770a160ee434585db0e021b042758fbb0726152400584090c1e3742343ce730d0e419c7e54e51889e466a52fcd9714bd178e2f18e509d9f162c7674fd387de131a7e3c03909c635fc1428c429f6f01ec8b84d738bae26a46b9904a8037006c1c542fb845a0bea769c1e51da539462f283c08d4f397c12e86fd0d4e39427d9c1e309b6407a2a5c54b177511a6074802480970eb402583a708d23b827d8c3d91f093ebe6e183b705f53eb62f585ed19b90ac6110822518390aae1f7846c85530ac415582a905be15ec4ae454b99da415c33987070a9633b27c1c2251d4e0202797c3690cad26d64da8f2e9d4f3a9c3394d8f8962115a035cd4f1b1e356c6a6806a9b47136c76a4d1f88861052677c10b1b46001468f454b8a9633ba442c3a3212a221276cced9071930662f7837d086e327c32c86c10dae3062781c149023304640c943978792))) (q (q (ReplayFast.packedGroup 6 0x1a6c55880270756344a13ed21903fa12fc13e833b063621a490c81fd04fa12fc19d831b109a34c459f872f875615b445484b118290c6e1e99219097e292c12e81e30ada296425885c1119221d42d08d630a260c6c7d2433b83fa2cbc52481e715e20eac2b688a909622cf213ecaf904fa21a490c8af904fa00f40fe84bf079e01e44268b450542142c26d8b3f075622a43978d3d0cc236ac19d427da432292c13e8a54980702641928c03188221a46064c41a4822ae2601ccb1155a2b4e01489f88ddf44b4377802d15a6300c10e90a498071dec66e4ad395723e0c56946ef998a32c47538aac84071bbc04c8202903f17042df47cb886a3b72277c4eb1e6624cc211881e8407300c575856f0a7a080c1d5857116160ba490484ef0ef616463db85c1187913be8458c06840715c42c884ef17fa14f427582030f6913be1f584ee8b2316443bd8c268b23426427586c10d8e1b246d5865b0cd2174c54381a31b6a2a0a277c53d09de13ac5fe44ef980e170425881d124121f2a0e8c95509de13d42c8857d05963b8c0e8882898072bac2b7853d058a0eac50f857116161854174920918061edc3bd85c119fd300e661909719910b165ff82c50ef634c467642c5958e0b145694aef958e48ac5694aeb8ade28c2574c3cf2132102c8ef4a1594a62d541508b648ddf15bc3774a0196b63cd45b446ef81321bba480d17116051db68018d4109391bbe1928af9146214f43b683ab143e15c4585861505d213a490489010dde2d948468b6c8ddf136c76986ef1b563f64584490194b24234529476d95fe40ac50a82a1160915061be83cf00f210dc08591ff1dce19ac68e86590a823102366c3cf00f20df43669098834717040d147618e062b2a34dcaa70e062aaa1cfd0570ce619ac3838d1d079e07dc6318f990c1e0e7c540458b815a17ea07dc22b0cd9026604c80fb089e14041e782ed0b1600a44fc8bf91a62079460588e50a2a2bcc8218c0f088204fc5ec458b94ee490453c42ed85da00a44fc8bf90ef63042176ca77150629e426d874a82c72a9c7c18ab0813315bc07d8099089e14040b1824b8ef62fd20b1c1631a621dec91d8c2682c72a0c91d822b09b63b8453e4099889e14045f4923b17fa42643608e73230642643648681043202642b7816281331314093836b1bb6064c8bb80d9026e0bb48be809882c72fec1168c0282373fc455840fb889e140407d81630236113c280802d079e14f40f7804b09b2423c125825d03c6015476b424b92f60ec44ee89fd0f3e3a946408f351909046e29e84c5076225e408d81270495046e6d7897b21ba485475281ef098a00cc08d85370ada24243c4411b898a0ec4022853d03de343c4bc803304ae05c46b8858509a23bc410a82111e82046c0a1830100e62d3c06981d4849723048c44163940243745f440fb81f6113c28081630ade0114776824b17de2fd4162c04304561a6a125c12706d600cc26283b103de1db40c9817124220d4c26891b882c701140b1853d076207bc4bd804b242a423c7528bef1e6a2fca0b1d0dd098a14f41d881ef12f648540b1857121763a94235891f0ade06243b68d71058a0b743d48c39120230aa07dc04517d2162c220876101f61314125876d80660ec40b8858500d9162e2c5836b024e13146ed819321ba0ec490a9033058a2ff44808c008ec3046c0b1458b8ec2058e26283b103de25e42b8918902c6162c9184761a1ba131429e8033076207bc4bd92150ae242ec201846b082215bc48f81711ae206242c282dd00da1ea41628ccd12023302369c22d01091a8e280820506491a7e06384128583033453b425382721d82102cd650409025e92181690a7a0b0413c85f904ba0f3c01a87031ece25f4129911d15962a3c56082230272025a160c1690a7a09142fc8245223a302c84c86c917b21a0490542059d760b041024359819a296a102c53d02d20d642fc80370eda2ba40f18205019a34c403186671f4e1a948358bb6840b00dc53384eb1f4e299473c835b05021a7c35186bf0da63cdc2818a6b040a10ec1e98d3b14d92ba653191dd17611db61ac81690a7a29845d185f9019a079c5d280631dca43da1acc53d06b205a43b681e3009648540f784d916f638bc5bf476d82d23a1c83e804b242a04045c48bb11a722ed21acc1691d0e41f4025921502022e1c5d28d3917510b0675d81690a7a00dc3b685f9058228041ac870310d229f21acca012042302c1ac811f1a623e6c4bb8a1715750d661e78d3121322a341ac86c894032fe43818bfc936b280484c476da1a63bb43b64325864a2c02174c3d1074a0ba400c905c864b14044da832515d22bcc29e89410e2d2ba62b78325864a2b92218c4b708610e7e09b90a6864b0e7c192853d12830f441d58e6b0072287c82e84df07de104c16584f112810e7e192853d075639ac01c8a1f20ba011426f8f90864b0c9413c8716864b0c941cf816901aa35e45214ae7a05a2d5230bc2e51aea383a192c045064a37a459f4325873e05a430b832481b702dc06d43258072066c79c83eb00720c942b88909050a066c11780391886383c1bf8829016e3d1a192c19b045e3a6c9348e9d22be0efc2b88ae7064a0dfc236846f0652181a192c03911ce07147838325226d2b9e11780391886383c1bf832508d9185e1cf816903d712e41e9843b1bc2) (ReplayFast.packedGroup 6 0x142c76e85490902024a152c0390a7a25040cd8f39076207bc26c908f054a15763a5854b8e06309a152c53d054a0c362648572854b302c7998e9109d6249a055c53d097e4864055844f049607041528029079e27e46088c0b077241a41868bd8854b29f43818a788157486429e80ab038214f42b940aba43214f40e0804507a63e1425f80390a7a0a940558e6b0712137c48c8337143e152a055c2a50052066c90c83d3097e00e41e783ab0a963a6c21d83371bc211bc23683c1131e054c7e78101070202ac4fc80290be604dc2ad80c1004a015c0ec8219010a19ac3248c0a8a9700a429e83651326152a1b2c99319a50cde21d8cba854b0f4c7c29219007214f41528e6b0712136426f8919143e0cda152d21907a60eac15288e709b20cde19b874b0ec10cde8108abd15722adc1988e610f350a96152825d0e062bbc4be86e6854b25dc3738ab8816f01a40378045016d06ee2eb860481b313ac4aa40c3a196353447340b7833608bc06c80390a7a06ec4a08f39054a030c47383890c2e16c405b91b2818700e40cd853d128208bc8f48fc7089e03742bc857d0d3a15fc061861706fe15c416e86050fba432461540c38072066c1178e6b0186310a152c03906c906ee0cd822f1f8e03642278039079e14f425f83d324322c2c1258f850ae20cdc2f681bb06d6436c30e855d11ce1ab435788410b0e169c0ef8e0f0d3637144f982a50182031c0ea46af89621f7a2c3cae1159e0ee454b455d9616066c117837f1886161c0e240b783e206bc05b428f808600f453e40d98aba00e429e8fc7045e066c35989411e7247a406c8e6b0712185c14781f1016e247c26284ef18450a3e0cd822f1c1e0a3c6e282a504b202dc48f84c50d990a3e3578d95123e0a3c26282590d9b30bc9158c2281b314f411780391282066c79c86cd0c2e0dfc2d881f101b116c634d85b08d9b066c11780391886239c061c1c51e0e0a1406146b3833608bc7e380390a7a12fc1e98b0b1f0a15c41d58337037605342f68c2f184630cc53f836b0a16464447b469b833608bc70782a501b30fac41480b7816e03622d8c22f1c1e16c48d945ed9de204cc26380c1018e00940c78057060a0762061c19b21b60dac93491170646030c1f581928b0f3c1c17f85b3097e3ef42b88285080e3f4c74e455d807248641b2c3b103de25ec27281f300e62d3c1ff836b06ca01b42c385791b6613147fc9033032501a6034806e83a3481c0e0406980d20c94227853d03a215744a08afe8abb14f457f824b80720eac50f905d1cd61034272840683a30e3c38b40699f8e0c9429e8069049607444a08b0515fe142c03c9171205a46342ae41d184960dac121806900b2113c29e84bf16163c0c2b883ab037617b45ab81d116d917b657f855d9dba10dc57a424b80d214f41258941160a2bfc28580791201092e034844f007214f425f83d3161615c41d586091dfe092c60e8b5716da13ac2f684b112ad0d360a484470ed9092e285803d079e01e429e822f03363e1419b8afd04962bfa19bc149088e33a48fc424b8bde113c5ed81331832267c4294069889e14f412582430d36250435980390a7a250477f836b048601a41d881ef12f607cc69289c51c7e15c42728d4d0af203747528e8d0aba0d345008605066e059c3d4469b889e14f425f9219161615c41d58a590376293c0e8c4b10b8213ac0e8424b807214f412589410d361ace5298a550f96293a34dc3b10d65092e227853d097e48645858a55149a15c41d585ef14b218245278eff096213ac4ab406f80de19ec1258be90ade49045f5424b84962fa233dc06f15ed197664e874b190507b650f81ed07d909f61d582039fd60fb20f6c48d1a7507362758ffa8133426466a406f8132080c13e806f039a07b49208ad314ed0bb6569869a83db14f47d68a3124821c0c0f641cd8132080c13e806f181a07340fe82ed07562fe453c854f83ca1dc2176c3cf20420bb42a78435094a1974016867b156e07940b688e50b4e312c09b81011276238233dc4a5079e102c84c84350d8a1ba424286110ada305232ec3cf154e32bc3668ae92132150c4ff454f957633546988cb286371dec66b41cd981a14f47d683b103de25ec0198a3102ea16bc2b685c5182a12c40e68611181610d457441cda47e3352037c31b064a01bc0fe81cd10d207f40e6853d109a2d0c21a84a50a9e132460a82bf0c222cfc1d58a1f0c2a22ca2a7c8a9075634c459f41cd8a7a294c5258435094a09740f181cd14aa19742648a590c222ba452783ab143e0ba4204854e8cbb294c29e88750ada197452c85378c2223320e6c1e3079e01e410f84db1f3e0056004801480df0c9429e8fad076207bc4bd80330b5e423c75285f704ba28c4037851507d21f62037c5af1a1e01142b68d4d0a6e247c0698579080e0fcc0e6922300de3a343ed920d0f2d17de59f88e31e650c6e5978b370636292475c867b0d86418459983ab067707f40f38770863714f47d683b103de25ec7528b330a7a423c814427da432080c0fe8c0304fa0c6c19d8af110d212fc1e78d31005a07942fb88e502020454085813718121cbc49d8c4a95e3490401683d3243201144bb8d3b0866111c7d08a8d1c8e47fc33586710d7e1b7484c8ab70e1615b41fe8d8f18290cee90c8a77005227e45fc431ba4320bb20b1caa702c6)) (q (ReplayFast.packedGroup 6 0x29f453d918d0a8109861d5840d0ec107ae023819b090203340a1802903e201a41e7853d0122011401c8fc704c2212c0f58f391e8a27ec3ad8fc90cbe096409c86bf21ee316c5158a3d081d098624080cd028600a402383cf0a7a09848178f4513f61d6c7e4865f04b204e435f89f718c243dc20787df18b109860238fc70072011424080cd028600a41e7853d018e40bc7a289fb0cc2197c12c8e730d7e445c87b82b719ce043c369422f819a12cc3a940478902011c0668143079e011411782610c2e0c042b7823123860b1421d84b907a637843738f69142e389c1948f77071a00748fa89fa860301a4023822f04c212040a1833d087615bc180461784c20114034809108820cf405fc1211ff202fc056898a867b01a4023822f04c2011424081430ade00a418083d3097237843738f691c4e3ddc3858c2724a63d1205fc0bf210d0c068da82c59efe30d2130c04704c20c042b782c4860301a40a1807d025a360c0f880d506021202130c33d046201142408047019a050c1e7853d05fa076c16282611bdd0b1602381f10902050c81782c483b70f441d59095018e076c7f0433d828601a48858481008e03340f880d500fa04d439a4301819a0eac3f242b7a1ee33b2063c3d10756287c82e85bb212a0e2c06383ef0b5e1f2a156c6610cbe39cc68e87051ea23002130c25913f508be0a180450902011c06680290ef640bc7a2875b0cc239cc6008bff00fe10ec25c83d302020cdc23741f180b20cf402340db808e011419e853d01b6250442583ab143e1cac206897f0ec1036e1308047067a29fc034804703360cf401c81f101b608bc29e91e90a4201140488e9b03d620ac79c82b684c3011c01c8c4309ca08bc707819b067a01a404883010182031c7b2805701f20ae4130911705590c0606a822f0072310c30b853d23d20ada160c90501050ade14d84eb14f907d60f9922300e600c411781f50e890a0e2f58dbc82370eac1e885bb070e144422f904281f329f424089b514e5011e2b7804680e317044304047808a050c24080690a7a011c77683d10756287c06a80f900e20a2400c811b0749076e10a81db041d046e29e8571023617041414289875641744e4838a80e314f41e883ab212a287c77680450ae201c408d80190b820e94141d2090e8d046e570877b156903e6160877b0b1d01c61d583d10b76417406386e71e49011e0a184810506011c1838071056e26d484c8f9b0d921a046908f9d04b204dc54a877b14ed01c60a1806903de25ec1d88a311d924844268821505fa0ec429e87190d4213ac8dd874e808f0a0c0a1848100d2011c8cf82b721320a24360811b1ce6089c8d34047812200cc0f7897b076228c490a8d711d92484426882151de20c04220804702ca36e400f807101f10a0e0a18481043208c4141919f05120ade565877b15550a260a190990d8239cc042802d23050a0e03481ef12f628c4764828903de13441d88033242a25ec1188091169e01cc3a282b710de0a0c76780710c19150678f90988903050c03e809100de3f1c0a1807d012201bc42080690a7a120433d8bf1005201f4048806f00d22fd45f790692456150463e8bec8903050c03e809100de21040148059008a01a429e884b03d6120465191ad139e3252425c03907a20eac4a0905d0b761b9a240c1430a1601f4048806f108201640228069079e01e40f58bef17e6476c87b88f70d9212043408dde908301a453a814300fa024419e806e8fbf103450f41439d76050a3b0ceaf1cd5050e0a187610fbb024419287db8966033402c80690fb303543cb47cb9c4a27423e2c1071ea91e5e39e83eb0e851db609a85750e691d860348af68e5f4934610472b87a63e1238bc3d305f23d7a357c1070272472488d424589d6212a0a1c143048a0cf4521467b8496250219ec06903e600c44db414382860cf475d8a42867b113c575414381223aec192406982d2024419e81690122050c33d8d6700d119ee0a18169012219ec120c2411ab913f627e8770867b01f403442d98e0633ca0a1c1430d5e0cf438b8d5d04322a0c3e28c108293048c80341438d5e357410c80371c1a0234048816900fa1404227833d028614f47d8871705b21f140a48c0885b32a4c16c8edd156d1c5e75d86ae8d9b170431d87210e561b2a35cc4ab1d2d1ace30884ab0b82408a19ec6af1d12063e6b28a3082874864357818f07a6050c289906d0a2a09045078ef0831f1abc90c818f067a357410c87c515050cf604881690d5e01f42808b0b2432050c0468d5d075608643e282d984ba0b649158ac085b301e472f86f50d7e0b6421b9099151d0b668a28a7c83ef097428581f70a520b6413f8fe70d720cf20c7c6af011a02440b4807d0a023aec604844f0a7a3ec46ae82191822052628585ef0a521bd435f90991815050e25f8149088e045c0a1818e8d5f05a404880688d3b0f4c431469b8056250a2f6c21f1f6516c601c8b148b370df449f458fa35a2a0a035c03100d50c0e1e28f7c85d30eac17442978b1e0c0a0cec19d1e6109a615c826883670a5c0d94587878a28d2152c03911d502de1e7859a812733bc5ab406980de01a405b809283a339846f240ab98a247fc66e40938a7a02ac0e8853d12820a9404985498a7a25043818ad314f9024e53c8c0b079e426427586c70d92303c60887070d02) (ReplayFast.packedGroup 6 0xec404c803103ea304a04cc09901ff00c4618804b242a02fe6148f9b186d02662278a308127024c04c80bf0e2a29e205fd02f0e2a303405bc44113c102660188097150a00c403280c1045a27ec8c68c1e8127024c04c80b7017e0334014875a817f0f5453f8a7708820f042849058816f026405b89e11e86110456840b780523d147a182ac8133035405b8099017e03e62af8a78817f07f439c8f43140e29e204cc099016f04441e680f91efe3f7453b4099852a12cc4f08f4308660bec60d4093808a00c46098031012e02440498099017e02da060c0311cb62a1205bc031186102660188e230e0202dc256813d013102de01887011c46020c3378dad016e19ac06083ab0cda2b343248ada818300c482d8c36816f00c466385d315a902666c98082812700c404b80d5089e12cc08880930ce20dcc3498179026e026407d80b707a607ac22382fd1f0a351407f80c1077903ee0188c36816f0bf411881da8133113c03e876c812f400454240939fba2acc7e68cc680df0e5436286d5085d01a609c86870d220c62024c7051cea174a023c0cd01f500c60238093012200c4280807d00de481c05b404780d2025c04980910062140453a853d03de136402580470e960dea023c069008e025c04980910062140403e8a7512f607bc26c865d080614f4037804b09be13944ee89fd190e32042cb804301321e6a018c031016e434c01880b7248600c405b844f129500c6049809100de011c034853d0336012428a823b1afe48347a0816f065209dc16682b9016e00c475e40b780d2025c0498a74809301a42278049188a04b40498bd5012e07c453a809100de14f40f783b10cf602dc847824516450126049809100de01a404b81f114ea00c40cd844f0a7a07bc4bd867b09b2139426f8579080e16541f98025007601240fb81ed05fa271488b84ff22e907b60f68b2083ef024c034830708a207b4594879b164507c6034804701262faa05bc43704ba14f402a810b01061af43358d1d016e1c3c5018a05194632543958261143d07b622783cf00f2015469b86790cfe39cc6d586a50e0e020c0408115191a00240fb850b1d55058e0818bd8823712f41bb40938126058c869809302360cf20ecc03713a63ea482e84e103d9058e049809102c607620f6c595080d076604981d90237025c02380690a7a02444b58703023629f20ecc09301220cf40b1c205031d046e2fc8fa88127024c08d83d303b207b40b1809704f907b6049811b07a60cf40ecc3b113ae34ea0b1c093023614f41d583d303d9046e04980690a7a058c08d81d90e062bfa0ecc04715f5058e29e809302c6481c4a481d90e0609741e78bfd184a08744c041d98a7a058c4a4804706c9058e29e8069008e024c08d8163058a0c6c256813d0ea2080c33c867d060239cc3498f3f09ae0bb427182471d3636a44af8f9b182d058e04b804715763e6c55b411b87a20eac50f85bb07da428c2b684cb0236138426e852f1c2e410a049c0910496058c0f7897b006616bc1fe81f105b20c94227857d0af2101c2ca83ef07e643541cf809301220c9425983cf0a161a9c357870316962c4c17e9117033608dc4e2917503b213fa1cfc3b113ae0f4c0198e2702e10b66125816303e20b640f784d90e9627a44f5879f185d0b660f784d90e9625ec2d7844f080e0fbc86a854a83e3058c0f784d9049614f4048894903e2157419241f182c614f44a481ef09b2092c12e84b305b22b9c0f8840b15fd0b66101874b05b109f63818a7c82c7058c12583d3012e011c29e870304fa29f20b1c0470122092c04b840f064a15240b186ef005a0e7a207c097081e290a1cfc39f1505103e04b82031501092e023824b081e0cf44ee8c0d13be1e7a207c0470a7a0cf44a48365981e3e6c605424b808e14f4227836507a60cf40f783b1146213644eb824b0782142457d84b30222492c0238c1118162f647c78e3d0a810d9604b80470a7a29e40f7897b0762252484783fd1d4a17dc7c38c0e867b025c0238a78865346c413b82c722650c0604b83008637025c381897c86031c0c56342c5812e1c0c5644203822212cc09e87511f0e07c433e86931ee107c61e7813d0dda1d420f5c3d31a6903e633886930cd61b3c08884b3027a3cec7c3409985fe398204bc0910132025c280844f008e01a429e80f910d22fa433d87b281f301a404b804717d5031e1e98d90812f07ac0638f670122025c023853d0fb619ec1b240c783d6026407c8f67006e033402c804700d2031c25987d8818f277402c83cf0a7a32c48968d31005623946698139018e31320f5c0990fb9050e00c828881f3024422786a2813303e404c807d012201bc014804700d214f44fc89dd10961eca04cc0f9005203347a2875b0cbe00a41e78fc9026e27ec12e8047028602641d58f2103d5026635f804715e602620f5c05903fa416c50387708287011c35f853d028607ac21d84b907a6378c42c41eb808e14f44a080988287011c35f814307560264324831b195d050e023853d20b602641e8904481f303e4014804700d227e45f540f9808e0f3c066902f13f6097460640db87a6080a023c143008e113c0f580da808f011c0f581f11f8e03e45414143808e3f1c0f581f1150503e602381eb03e214f40a1867b01f1050e0a181eb01b6142c6e18047007201140f8853d018e))))) (q (q (q (ReplayFast.packedGroup 6 0x37844f6879e82f300d40188129003600d4023803102ca0ac471180830ce2307c61b86931e91059601a8092825312b461b40e184f21d942618cb90ebd008e0188b6115aa04a472d401b803600d40188023018230c40328be5096604e421b81070a9a05e480b8096818300d402380311862019461d8b0717ca089407040239c0a008c00d8035008e00c46188c3b160e089485a8673093e07ac06085090ded04a667e822516c1008e70280350036008c023409d895a12cc67d4023806230c461d8b07186e0894174401b803604a401a804704f2024404e83d3087612e44d18e670bfe28341f785f90045027604e801b02523a1c06a8031006a025c07ec09102be02a439b409d9c0a006a011c43b09720f4c50680f91e4e368200dc035008e00c400d89ed13de01940b28c3a8037008c01a804704f20ebc4ed809d075e0484220825507a612e40f589a31cce3784506860106420fbc6d088df01fa0eac267801a813b276c048809d1bad008e01a8031187600d40238031004627b44f7806502cb2f9458381390206403c2f9866b150a1c343cf8c36815304e409e8c6a804700d401881210882095404889ef1bae0bf47fc8023015202b44c5816506a631543e48e4b0bf646a42d98334853b095c0df4277896e12cc56b425382621aec3a641f784f239841118a4c83eb422c5b1414387aa07d204ccdff0bde0cac29540718f061e2c3278790806b011c04c8071006a0b3406a82d90286163c5418c2f184e12cc1e487c51e862f8a0a1c2d9028603343cb84b7096615a46194143851e29f41e48a7f0a363d0c5398a2f1eb6482c17a8011000a19e4724869501ff3bac53b403587aa10ec25c8de1006901c60388099017a035407f8143019a076c61684b30f2d076e2568796828707dc53f40ff80e2080c04c4071813202f406a8091016e057c0388569233203341628c391f3630aa038c03707aa0eac4e985bb20ba15a46a680ff096e35e44b58a810caa04f403840ff987227c454384ad027a195406687ea817b0f5491b80fe8133011c04c80bd160a076c61782ad150615a41178361187902f604c804704f2076c15680d50ad202f44cd84b3028645bc8178a86828709dc3cb40bd855a0f541d5814307da3b44622812d017a04e41e0848f0e91076e6c5809983b62c1461a8253013230bc928897a84a7076c61a82531f36309a129c3ab05da03542c7873c83b7011c13c81db048a09f44cd82531b0215848178a8084a70a3c57f8c2514fa04440668f5683b7011c048830101aa076c05b815f017a04e414e919883b702441d581db0eae057c12980bd95ea02f45394301808e00cc4bd83b1080615a41768411016e278422f8909123e03241808d81044a28a47cd8be086032bfc6128bdd095a24b2176c91b13c10ba61b990b485b300dc1ef83ab13a616ec82e85af0afa101c2ca8d32859b09e41d885691462093c6d34143875601142a983a102860e92162c4b70f2d0ab61d889d713c1026613e80991609080e01b89d30406417213ec3d5075607d2122c1ef12f6080e2d78202806b01147108e31209616a47ef851718f610ec01a85690c0d076e2a982e881f312e421d8e2b214d02f61128e5a808f00c40ed8c13055a076c02380bd048a09f45ef809102be035407c8c0f027a0b14261835f06ee1fa2162c4ad027a1faa05ec24507aa35440ed8245008e3a1c0948c0920be41f405e4035825200d47bb8472857300c4542406f8816170403742ad9b16091214ec0cd0e6d0a56205806e84fb02dc1224277819a290a130c909096e170441a4245848a076c606424583b6011c122803104c2304c07fc3d501fe48e2130c97b03de16bc203857d01ba0ff426c83b121060864743810107a60be491c8509097a40d46a68c1504c23394273824f0b821c6c49b42618a4e09766e08f94848b076c122424b8bae16c2123c03713a626c482e424581aa12cc07c8796808f076c0238afa8407101c1f889e083b7011c2b581da83ef29f42b08a8083e300ac57c41db9d76024e0188b06808f024c0238c108127011c04981db1dfa15ac0188cf5242a3e6c68041db8126011c0ed856b00622b7c67a80cd00521d6c7a287591a01076e0498047075603542c785710ad600c456f8d05005212dc3ad881d09723402049c047012615ac0188cfd12f60ec425983fd1f0e34043d884bd217a3412049c0470ad6024a04cc0991f3633e48178ad8813333b456585f119e5024e0188adf205e33f2023c09907aa024c0228047006607bc4bd83b10ad616bc0ed81f109be07dc4ef887a83ef101c6068e991472302a0f8c0930132011c0ed8139020615ac1d8897b07aa02440f88569182a12dc9088fdf0782057c22f8461107d07c64bd83fd0ad63bb40fb84b303e107de6588f2b19a507c60818a39086e0a7465741db8ad62f62023c0990126011c0ed81f114f1076e2b58098808f011c0b181db1519011e5398715008e2f5a0fac3ed01ff15a42654099812607dc1d8809903ea113c07f41f580fa00c40488e1d025a07d409c8c1303e61d243588072813302640fbc03103ea040c09c80650be62a120fac03117c901a66188031096601a45f241f18206076e0148f5d00fd05be0188adb19f631ac06684b300d1024e049816f016e076c0f6c56b1819076e0f7897b0b5e011422785790afa3c5c4f0416f8126) (q (ReplayFast.packedGroup 6 0x3ee1ea83b112f615a485d8e1b16c626bc2e080e716a63a9479640e780660a2486a40e1886a0f3481d813f0cf219f44728dff0dd200146f884890732039a063caff076a2bd2060cfcf017b011c28b887a80e312ac741406983ce3762032c7cf0b421f3201aca1304ad008e26d8ec11a4e454a00dc03100362fdc2b2801b17ea024403480710046278431b8057017a00f400d851b006a01941e480c1018e079c07084db043e3b047fb8d290cc209640cc8dab04223b548a985691215038605e80c703ce006c01a80690046146c31b80710122278402b8065018207f42b48c7f0bd235746b485390efd031e00d80230c6e2faa060c3c9007a44b463b8c830056136c10f8e011a523fdc3308667033209646d586950d4a08440e9823d1915019601e8c91190231d426d8ec1043e19846d5856900c9015e28d80370472384c0cd8e491c0609bc07788d9064637dc0e286a9057a137c272805707f2009205ec01b00d229d204bc5bf126d008e03880690036008c5948aa3192a025c2b58c86812f01547894023803601c404b8023009202a405e856b18e102f600d809701521c545f540a9805237740f38f8a813b320c8638c90812f006c0348035153e291c04b8a990456136c7ee8673093e15a429685e91549026629586c0812f01a400d897112de291c01a8a9f13c210cc28d80390e2a066c54d8055012e1cac7a182f90ad22a244748edb1549025e54e8a9f02862a8479c84a50816023e1f587c280e30eac1ea803513c2023c1c5801900e20e8a047c08f13c20eac1ea827d07da12341d183a100321334764905c811f0eac1ea85bb007239ac26f905d09ca09f40228d3280e3414c13e4069806a0912032cc951daa3262025c5e9165900d600d803117ee362c034805901aa012c05b803507aa0eac2dd804500c901a6025801b017a25bc4b88aa101aa02dc5ea80651e222a72032c3d5006e0eac4e9905d0ad23534201887b0caa247c268869e8097012c018801b17ed012e6c585650046012c2b58069007a006c05b8bd500ca346c0f38dd90cc2197c7398d1d1bba40ec651406580360eac06a873d00ca01542af4069803629d201ac01b006a2f52032c01b1bca19ac3458bf2809702dc1ea8d510aca02440af83b112f6006c0258ea517de2fcc6cb885e809725ec0f78eed07ee4352023c441078100d600d8bf31e222fba011caf7003700d40188023008e04040258097003630c45f28065150a12cc7aa401b80362bcc01a802300d2012e025802f1a5e006a025c047006a006c048812d0256180c02583d308763da40ae83c1008a1442025c0350046012c034c031012e035407e404b803600d4023812d004602440f7897b0096100c230809907a605740228f5e808f006c79e8023006a00c46cd804700e2025c034809280e300d401180311b36011c00d8f01012630c45f28a391851011e0188023008e025c06a801b006a2bcc048815f01521f82023c01b004600d401881ef076201c40498d99008d01c629a89a2808f008c01a80310122057c054883c806b006c0238037011e008c01a8071049a076406380310182027461b8561185102760188ceb06b60272060c03119be338c2b08cd8808f006c0638046817f28fc3644047804601c405f80930062025c06080311c3a011c0218f5701f5030601180bf0036287c85183ab07a216ec50f828900320e9406083bf08923e344e8870b059615f427840c187a20eac50f828900320e9482191eb0596104c1f7852f0e1502fe0118071012600c400d80d5012e02fc0238043018203848de83e50e7903860188e231eae30da060c4411a7502fe7b9801a80e3006c0638070813300c405f4071804600c44a480be808f00c46144035804600d401883d107a602fa01ac4411a76006a011c565003701c4060801b004600d40238031186230ec54284b30226088c6c280990d2102760188ad502fa33ea038c01b031e008a00dc035003603840388031020a011c01a809d01c2006c038835b0062025c15c8be500ca04e40bb8f8081c30274011801b006a011c018811f01c212e44d1869d012e0354326816b150a019491e8dde81c3027401a8047006203041ad8c3702fa2a12060c031006a006c60f409da42a011c01a801b004641f4018809102be02a409480e080e300c460f4023803600d40238279018201c40b282b102f21aec0988023055a12cc174835b0eaa05bc08d825280e3011c060801b006a00c40bc8071055a0d6c04e8cfd045e2b7a04ec047006a006c060817900e20ab41ad803112560ac404186710d26027409e84b31cb62b5209ec92b010619c434986730d6a05fc88780cd026e0b1456a409d806202740bf910f019a04f456d42ad806233ac8178ac480e3011c13c80c1003600d40188b6b16c2295c5a884b30bde03346c2835b0446044c03886d90d22095c1fe852b09b2239a0bcc0470182006c01a816505620ab4087817920b600c40418e5b0cd619241d58acc855b0ac40188e5b158905f606684ad027a3d447a9817c81830ab40608035006230ec023803500360ab40bc8093056200c4711812b1346179c0418673093e07bc26c852c855b006c01a8047006205e41568b07056230ec2ba80830ce619c435a8693183e0b342598c30859b0d6c2ba8e1f186204dc162c5ef063a486a156c03502f200c41e984470972) (ReplayFast.packedGroup 6 0x3d0c2b58cd718a2337405583c90ad2042c21b866b0cde19c460a86bf1b5a1b742588e8508ad03060038b04817f005c00d83ab161501e667f91ff18dd019600b801b24322a0c003c0170036010c00380bf00f215a42b584bf243202a460a85c100ca266a03cc0170086006c90c8007097e15ac7a180bf0ad201e4060899b018f089472385e90962020c3398671093e1b747588ec28183006c90c8569150d01e61ef8079182a2a3455b8ab90b8238cc21b837d079217a425886df0dae19643718d1d0d7e142431d903d2022183c20484e90936462c2b140bf817e005c00d84bf008615a42e08b0100cb17a42588064817f15a458440958eee1df4212841f08561dcc3ba8d8d0e71001e021801b002e15ac25f83ab0ad2047c04a8007007a02fc0608ddd00d319bc6d680688183170449484b1181902fe04a80070ad215ac0548c14800f025400b801b097e0f7c1d580450ad2047c2dd80431e8615ac90c816914f2001c28d872b05f21d840fe8a79044a170405f912d115d02fe2f484b11c8e2564428853911f1001e112856915ae2a5c72380830ce619ac24f86a50d32346428d872b05f21d8455a84db03c6323c003852d0502004416a82f701c9025600b801b097e0eac2b4811f008602fc00b801b243212fc0218a4307be15ac1d58569012a16ec022851b05f21cac3b081e703fa047c59e84db115222bc4558425249e229205fc5c1125212c4580409582522d02047c5ef045a1b4c6de8671076e1b743f340439b16005e0478043012a2d9401483d5007a006c03c80bf19e60df41e4856b19c2079c73488e50cc2197c09b8e731a3a1afc690901104b213a428d85630ad2362410b8dd51c8a06645128219002e31a406f8084817f01641d5856b0ad23384681811f03ce17046ec88af0cce07f432d8e411cd5025604780430036025405f856b018e030400d80e120c21b243348e691821038601483cd19ae33b40f3851b0cee23942d38259026e04545128c1c81830f5426280c0818f00a41e680c719ae31740f390ae818f418478886c918a219a473440c193d6046a05fc0431609025602183ab0ad2047c2c8408f8086023c56c83b10ad242f4681408f8086023c6138a8308160ec44bd8ea50f5d023e00d80c7150501ae74d8a3d0b2d010e05f856b0086303c054804301ce2a02021c0bf018202a405f80e101820f541e68225003601e407e8435094a3ebc035813d011e010c20585871dde0e547888509026e1b043648e730d02135c04a8a8b15520964512408f95562b0426b8c8f1a9619ac0cc825922fe37ac17e8a8e80d708940358a7d0816010c01c84a5086a0f541e680790e26161c36086c50d92142473986e90d02020c24280951c8e183c12c8fff0ac62cc41e081d70892112c79c808f0ec101ae112856900d604e207ec0bf01c203041ea801b020a04f407e8aad158e464c26b40fd803602dc26283d5027a27842b4843d082203f45558acf09ae136c0f185c11e5219ca09ec8471461041606080bf01c208942b480c3020a04e45638ad70816170409e8f11152104f60cd803907aa0e4479c8ac3049617ac4a64139807207bc1d881750f0a1edc3da81b509f9041601c83d50036131442380b703363ce453e80fd88163c4485c8a968183038405f856b018203f4252843505f63024014803d02da113c1ea8049027230542f48bf90b82030c0824139894a10d400d84c917b20e4465789cf203a03240c840fd8036012460684c50ad2305407e80c317f103f62e084ab0f99030600d8045079a15a460a84ab01ce408455b89770816170481e8295076a1b0436386c501922a346ff86e30dd2030455c85e91c120c0c31f8101026e0632060c3d5098a0302073c01b07aa211c12240e18ad602fc073801b01c202a40638a8081c3006c0638abb00920eac659856901860382073c01b018e02fc2b480e701fa02a41128a87027229dc26b8d1501f504e61d580391cd6417426c83fd0ecd03f62b4811f075615ac07040e78ad215ac05f80e70152039c08f801b018e2a1c255801b018e170402280fd03fa04e4896877c8273131451688c881fb0f6c1d585bb007239ac82e84df09ca03f44f083f11e2e1d8454882ff195a2b0a073c11f075603868458c14818f437407340bf960615ac06380e1027215a457d902b027a04fc05f8af901f6349c76040bf96b62cf405f8712827f293c52c8a490e26369407d413d818e15a4252844f07aa030c58485e90b8204162df81048273031c227824481c3031c22783d50ad60eac2dd856901ce290c01e812901c20cec2f48435079a0eac25280391cd6417426c83fd0ece115410c86d71a3a407a070c569094a00c44dd81e713c2038458d844908961d847914129889e30545a485c1020a07f473f88b10b4222ba082c0c31cd624dc27281ba81f7087c6d140e7808a039a063cb030ad603ec58083d5003613142b4801b132a046c08284ab018d046e87f80c0820b2d6c7888b1a81f7006c07d81050756046c2b481f5023f432c6a6870a8237006c26283d5075616ec02280c10ad2046c0fe81f11cfe0f3447288a9027e12ac58d411b808a03f61d583d50b7603f2082c3d5003629444b28963098a030452281051e22293a082c4c51496258c4b2856914b212ac2e08eb5149207f426d81e31192353446240fd807239ac26f887b20b9))) (q (q (ReplayFast.packedGroup 6 0x353c85f8f0a8183184406042cd859a1c445fe81e514f90b361668a8088bb26f44d989ad01ce259222cc27b228a092a1d6c3ad1d9a092a0d5c3c5035511461aa861e86f70f8428943239fae188c175c35501450b360f28c008493216c1758fa4821b10dc8ed402f821a05a40bb802f08a1043608680371c1a0f22086c177059a0f342278249021a023475d8c0884930924191410d82ee17bc2858d5d043214a40bb810d0bde00dc21b807b0dea1be48a286dd08b60ff482e8ebb054d0b360bb844f005e14f4166839517aa0dec046839f1cbe1bd435f90f71f520e42166c177086e01ec227802f0a7a09f48ed8fb106bd0ab625684b70559081625b87d882ef05f403e8176805f490c10290170762357c26c90eb07fa3a1c0809083043201f47a586f90dba00bc16682ec88ab01f42278176840b0164102844f0a42252a166c5010bde117476384a3207e0b32017c02f0a42379c4a54205840a05e2228c0d50966001c3cb444b8d9e1c7a224c8e71cd60fac4ac85ab0375111e2d090cb1ed1097612e8db484cf0f8c13282691d4234ac051802104cd10f62198d7c885f179c09c435980a23a7a003c00706b110ae003857683f7001c0fd425f800e097a059c007016510a60038ae4881f001c5ca43f9800e29b21fbc00714dd0fd60038bc48283001c0a043e5800e2efa1efc00717650f6e0038a6287b3001c5c243cf800e2dfa1e6c00716e10f260038b728787001c5bc43bd800e26fa1dac00713810eb60038bc08753001c5dc439f800e2e2a1ccc00717250e5e0038b88872b001c52e4391800e2e321bdc00713850dce0038b8686cb001c5c7435f800e2dea1a9c00714cd0d160038bba867b001c5d1433b800e29a2195c00714c90ca60038968864f001c5304325800e2dd2191c00717310c860038a40863b001c5c8431b800e2f1a18cc00717050c060038bca85f7001c5e942f9800e2eda176c00717350ba60038b9e85b3001c5de42d5800e2ed2166c00717410b160038a6a8573001c5e442ad800e2f32153c00717610a5e0038b9c852b001c5e1428f800e2f3a13ec00714b509ee0038bac84df001c5d54263800e2e5a126c007175d092e0038ba4848f001c5e84239800e29c211ac007175108be003896683eb001c4e641ed83c60a020f0c1e1101623d421488ee83c30784404842311e5078620e841b101d06762ff80d122760582082c231033a041416840899f9a19c4349808883b301dc04283c50816129421a866b0ce21b3c86286dd06061214286850f1d8e382422c8345075a3fb209cc2250271075e0038b8083a7001c5bb41c1804208d20d5c40b23be1c420ccc3eb124906461c78477095a102c7bd8998831f001c5d3905915d906360f185f482ff359489640e39a32038a0bec00716f905e60038a7f1c762df20b5c16b078105de102850082eb13ac5644173892a0d4470c416f8a1623da0b5c4c702d6125a021c52104f205a4227860906ee0d7c737804282db1634222816b0ba2125a0b5c44524b5015e2bc80dd06fe0ea402b41678c221e020b2c4350d05057636b86f51fb21eac436414d886e3e2472b41438e2e07ba09fca4721ee2c8a09ec117200a36c209cc0831a2a4062094c43521c1046e1e883ab0b761b9c1ec884b0e1648cc7b4410584c6436207ec57b052d039e285889e81c33f5c32b40c190aa212205fc02d012502a608a8588812708ac26d89050109024621c859a811312cc71a407989d6231a032c3271cc604b2015c1e1005636b434b81aa80af066c11b857d054d01264f083d50e2a00e428d81731c92015c2f283ab0b7641741f8876080873964610403d844a08ac65740318fc62132011c35b0bde17b200dce070f5d001e0118043012600f402c801b000e00c404881c100c9010e00d82410085008e2b7801b800e00c461d8049006e001c00d8031011235ac049803d1862307c6968d651826008c60240498062001c0248c3a80cb304c78c8c048093012403c804300ca00c400380a918250126021801b008a02fc58585710126001c00d83ab006230fc02485c1180a030c2df84b1029a30c205fc043012600c40038c37009215c46028c3f01861ae2049c06500f3006c0038fad243225ec75283b1006230dc00380311e1a30a2032c0070571010e04980078aca001a00bc82907ea37e2003c01b000e005c1ea85691ad6080c0328079008612fc2b58d6503fa304454180ab83ce025203ccd6b146235746b481ef076248e40da816680cb432c6a6904a802f001c00d83d50ad2005c6b58d5d1ad202345188d73048e08640808065008612fc2b581fd13c210cc05585ef00f215f48658ec90ec501e605585ef2096136403c80bf22a61be436e845908b612c42138425150e0a3c34d40ab98423b142f480aa817f2fec6038a2d0bde02ae25888ca80f31c6c60a852d096237ea032c0070036005c6b58247146215a4032827903fa44b402184bf00f2432c04a4079a096353404a40438036001c4f080371c1a35ac021868c80cb001c00d8d6b03d9010e003801b1ad6005c01b8e0d028e35c44ba40179aca001e055804300ca0304014803d002e006c25f8007017e3d0c1ef81e71bb21984333865f1ce61b8c68e80df0ad20f0c6908079077e17041cb860f185e12c4789827b0c79037e62e91ff19d902ae0218065018200a400b8007017e) (ReplayFast.packedGroup 6 0x3764006803b1dd60e9427485030a0a13642e08e6b049902ce064803d063204cc02f803d0a1602cc6e1917b0785036603381408167019c01e81d301b20eac01e82251bba19cc24f8f4b09b239ac05984db06e502ce06c805f044a3774339849f1e96136438583ab008a113c1c580dd07a616ec00c83a3081a15f42cb85b30b4a0e943358d190d4a142c0148dc70bd2486401e816908ee0a4c085843703ce13c483f828103923b8c12d82db05ee0ef405940d9807a03640c3835e81b3017c03b8067007a0e5c08682a680cf12fc1e9805f007a15bc03385710ad60fb490c83ab07f20fdc1568353069a10a41e383b90729023e1e383b880cf15bc01e8067085215ac045c319005e075a033c0670ade12fc1e9805f007a00a42b8856b07da0eac1a6842b0116036414783a905f612c404740d9886e11cc12383e5183a3c2436d90f681170c741cc9069073d019e01e8149085200a402f84bf06d63c0c2b783d30ae215ac1f683ab00ce091c18e828f07ca170487b84eb086e042c25886c10d8e39cc6ff865b010a115c74581a307fa1364473826e80cf0f4c25f83ed075615ac2b8803d029210a402f807706d63c0c04582430072030c8f480d9086e019c18c835f086e01dc8a286d71c6503662078399072212c42e080d88117022c1cc839105420dca045c02900ee10dc08580671c6601dc36b86e108b219d486b406785f6476c14a405f81161304033803d00be10a421d812508e20f4c1e080450c8214740918496828300f40e9405f80be022c01e857103a5017e02f8133807a486413e405f805204cc0f380c91bba431c339866f093e36b402f800d191e04cc033808b06620ac401e835f064a0eac735856909b23d2c18c41338ada022a058c0b10281048e21d83d31bc2399c1f785e08117019c022808a819300f40eb408b897e0f4c21d8df902d61cac6f08af3142e049c08d8061082a03e4163861c80cf00f40be40618a320aaa01ec18b008a054426083e120a20564878803d0c320d5468f849a807b13040a8815922aa0e6c1b4819307c2419406490f104b23f1401d80210032007c37f856d20a204cc312914f1bda075403382d305e20b8c0a990030932126c2b88433088a25e43078991007a0dfc03082371aa5018603082991aa501866a98061156e2a347f48abe80c3289c0f1850b14122aaa01ecd87020205a41c683fd0116048c01e803100c2295c5228fe9149d01860f880610cc236ac583816f167e3b7c599403d84b20c2418780bf02de32bc01e8d48861f0c3c65b90c7197d0c3e0f284db0d36231420f88bc86130c2455f8ab3144e087c26d91af040e09c2184c077017e3eec5554123846e49ea045c10102d2048c0458e5504320c2460e8237061e085413884f9113a0c5c4414309861205e422d82711b3e17bc10a445b9d8a17bc22d86df093e14a42858a27157d0c2693d829983ce0794609816f195d09c644d88cf05ee223a11bd025037a2af210ac895110e0c2445041bd83ce32d20a9cfc5003205642b690510266363420a8147071904ce0a884c122aa0f8410a90510736056490f906506d2064c68f81531f8a008400c801f21e2056437f81d500ce359417181bd040e08dc7318132842b3f14260815107c2126424d848b088611142ad8fd12006455402680210032124410a8ef105323abc1384491846e191409981928917006481c430b85ce0b84185432787ae0f62156c50f005e0fda0bdc5210ada3c840fe817b201a0fb41ed832707a6078c156877682f7138479081fd0ada05ec1ed8327047217040f183610efa358c3b7417b89c215941f48a7304823c840b4849103ba1444245856d02f60d84543451183fa295c5278031105d05ee1f484a31e4205ec53b44e194e605a41fc83d7201a12445658511098612f40bc84e115b1144655e8ae106c217043d28d630f6d05ee081802d043a05ec042448b82d20f6c55e83d70aca0fb455f849109162ada287c24107f112460288709208e480406284908a1b34341db89ca89ff3ff452144fd94fa34e453944e7881629f2270c1071a71137606e8e6487770eec13e856d03162a0226bc4ab09750eee1dd84dd09ae15bc1ed44d788ee0f5c2b68559035a138429e817909ae1774262856f2356305226ec3bb09ba13862b78565157d137613e83bb07ae15b426b856f182a1294242c6110909135e2ac856f156d0eee1dd827d07ae34ea1ddc27d0aca0eec23b856d0bba15640d685650ab207742b684d709562a1a26bc27909ae2b8c56685c10816137479081fd144e229a26ec3eb128e194c6ad8a3b0b42289c7d244d789ae13ac205894507d63cca26bc4bb159d13461eb8e1a898f184445144bb8c2209fa24ac22500ee12a485a87291c290d4673183510695122e0ee90c882b7056c883432184820c82242c3cb081613ac79b86c70d8a1c1c374848509160edc09b8fc10aa110be51b8a171ed20404217448d87ae055c73181eb041a028a175c61d02b60baa13fc7d107d61eea0bdc6730ce21a94349827f1b9e05ea244ca9f1c722b5a1aecdf3198903ee1128ddd218e352472e8673052a09641ae849f05f203ec476824a890301dc8ed447380ee00a48ed906905f110fe152828887bb0eac028803907ba39aa130c2611829038609384c50ae6230425d8fab06da10fc23980e1032511ce0938653032e)) (q (ReplayFast.packedGroup 6 0x1340718acd15c62b6c257841708161704484894707d6248a071c27d00ea29d42b58fef03ba344400c857101b224240718add02ea12dc2e0811392660fac4aa40e384fa01d453a8fef1a22013406c85710ad60f5c0ee84170146038c56784eb0816064449040e38c22036413e85711fde15ac1eb85dd1a22013400c85c1082e2424273894e80eb15c413e80d900f201d47f783d71a22028c00c803b009a044c28580e314a629644448a4e81c7044c2b5857101b209f41eb85dd04d213140ee80451212038c4c18add02ea1bec2e0836f21222582071c0e30c2212ac2e0895a81c7038c21c8a96822713142b5857101b22b345718adb1212105c3ce410f847217041ca82c500f210a453a815f14be3ff469c8353023e035400387ec81b3036413e40e380ee2b8c7dd8ace81b3036401e8a7507a6099405181571ffa29cc09b8d2b003215c42b5802d00f23e1417580fb02f210dc08784a307d6123c1c4838b1c4e0ff4764911b24d21b5c17a80e2821f15ac03c803d14ea0f4c2b88f8505d603ec0bc80d904ca028c0ab8ffd14e634ac00c8ea1005a043c08985e9096a214c30286ad1dd1044e571808f159d043e13280a302ae00f409640fb87a6099405181571a560064750804502b600f425c833701f2399c7b4838d025615fc1c08231094103661e9815b0ad601e44b180d90ae212e421d8d4720b60d440b582651a56389c00c839d02463da41c0926924620e3206cc07901b203962b88a5881b315ac0bc807914ae142c01e8a7507a6099475080a3149e055c1be83c714e6033e03d814c816324cc2d08934805b244c53b856d018e043c1eb802d01ca29e2016c0d9007a044c0168a7f1ca20dec1eb853d04f22c44067866b1a3214541e081eb14e603ec91280b081f7044c0168a7f01b200f47288b110cd609e406781a103fa10dc10e807703c6352c39688710a86151c32c40cf94ea033c53c40d98b8e29e40d081fd01f6087406c8f4d183503ee2e38a7901f63fbc12c8d4a81f7044c0168a7f0b8e29e40928b110cd608741eb853d0bba01dc0ee83bb14ea04f4067c0fb019d04f63c687930e4a14fc6fe402d805a29e409e856707ed04f601685c714f100b60168113034208742b2817915c6289c09280850ce61a941dd911114e9049608883bb14e9044e2b6811314f2043c1eb83bb14ea031c0928515043a00b402383c11ffa29cc04286730cd61a9468c81e31df602c2092ca7514f214c407d80cf008e3ff2089c5c7021f15bc06c832b0642068453c81fd1ed9042e6db82a881b309f41eb80d901cb070469540d981b200b41dd8a75044e043c53c80850ce61a941ad81ec81b301e421485650ade01e41dd8a75060e068453c81fd0062086c1ad80d914a615b41bb886501ca033a06cc07914ae00c40fe83bb07ae11dc2b68a590bba0ddc26340cf94f2159429880d9019e29d408983f715b60f5c25783c102160fac0bd84410995044e53c856501b2033c03c811314a6184421483d70bba1eb485b875c8227036453c8565019e29d40898219027a05e425a90b50ce61a9488881e3024a18442ee827e827b036453c8531019e29d40898219010619cc33886a50d2644440f1804714e64464092c23b155d044e53a83d707d20b14257810a819f0eec03c8a5914ea08fc610818d019d03662988079007a29d40f581130472351c06c823f04a5044e1e98f75007a29d429881eb02f60fac0bc84b5007a042e3d390b70ea903ee11f8cb881cb00f453a810101ca05e408880c681cb351c29989a281b305a411f8376819f08ec55a40cb8bae34fa064c3d70781031e521807980f229e4119807907b618dc15640799aca29dc03c80c701920ab41ea846707d90326063807908ce4032063c27d04f206840fe80791ad600dc6ae80f1169a0eac27a8a7d150a078c922407980f205e2059c2731b76146c5a68fa280f301e41208a8280f307e4063827d043e02cc53a81a104f200dc6b4810101ea03c456280c9201a0eac0fe8ec509ea2b04259807881932b141f590eb1abe0ff426c825d1e963e4c39740c784fa090413c81a11ad217bc1eb821f016629d425980c703fa35cc0f188ca818f12cc1f585ef02261432059c0b3011a29ea059c17904822a0c01e827d219e2a4c10d83070bde2a0453980f500f62a141e58fd506fa052c53e40b188660efc108821300420bd48a080a480cf07940f38c7080bf07940f38cae807f00fc02c835f0faa15bc19e81e500bd00fe02c8241007a09e40f3842900be00fc14b405f8faa0eac791403fa1423f32005c02923fe19bc6d6866b1a32042c0f38e771bb21a1406780cb001600fc072833f056602c201ec03d00ce10a4046813d0482017c0eb8d65079a00bc19283190786136c2b4822909620f62033d219007a02cc1dd80c701b2019c0c38f13044208741d4825104f5019e01e835f07a612fc05983ab008a019c01e856d023e031c50f840d0b7648643ea81fd077603640f3805f089e22a44578f5f070e3c3c458863307b1031e2b280b3819202cc90c806700be00f47a180c70216391c1cb802901f63772063c067007a074c90c803d018e00a413e40c78192017c0598f43243200f409280c7026715a411c41258192089404180fb8cde36b4339865b0d320324059805f007a04942b480fa824b02cc06483d3007a00362b483ab03ce) (ReplayFast.packedGroup 6 0x3d2c37a86fd0cea0004042404380462aac557837d078a13ac0b2402d800a0192008c0430e15000e0048003071a00646884003800a009c0bc80d900ee0f5c004802309b2000c0648e270a12147c2ac8d1101460c8c00f80190076013c02683891ef60fec0168011008a0fac02b82250a4e1bd403a806115b501d603b83d7218a25f456680cb1e5e125453a4057804601d455d8abf14322ada016c5b70b46172c15a8e24800700140018023005a0efc83d81471ae2113417e8593042d009e1eb8009004609cc4138dbb04ea00640108569071a355c80a4003800a00b401380c7150629ec02b8a7f017a17bc28590690a52000c37a40018002000c030c79b1591009e0168a83000a0024011807901ea05e456d8ac514ae10d40308389004e02a4251900c80c301e452b811500ea2afc111802315b610d44c4898d07562b340ec84a500023bca02bc0751c85004603a802d0ae500160168a83000a031c03b801100462a04539843900ae29d491d80f514fa3844542405794e629ec0118a8100ea29e426a900e800b031c0088009004601d403c8a79150229cc02b8a7509fe403c339866b0ce21a6468c86932202446417a8a87098617fc002884f08d9015e0118a8100ea29e41eb8009005a1314785812722c248ec0d680e1150e172489385b50956170451681fd1ac100461eb80790882389c06c801100c2015c5214061801209540688ff912da162a02bd0fb14ea0f5c02385090012015c37e8675233e020a02bc5270a5213642f3838707d6120a008c00900ea011402b82251cc225dc0084057801201d403c8965149607dc008c0d10b163fe2004c02d1506002402b913c8013015c5428011017a0f140048403080a0df40638077005a024c1fc8985130e0f5c79b86c11c4a0184365409384fa0f5c06380bd0012100c202801100ee25ac4b68f370d8238942ed806188660f02008ca7d002229d41d5800909a209f2008c02d150600241e883ab0b76100c202808f018e015c011822504fa411c851884b1c4a011c008400980f201845214003800600248a4406180c201960bc811114ea391c080827d1cda28440a2801f21550186030805702f2023c1fe8023005a019456c8ec70dae1b8435f867516222ac44a08f3715950196047822500c205e41fe8065010a19c436e8ec7044a021433987070cd641a403b8023058a306c2ac8ac9012648a48a28aaf04b2445c549406580c205e403b802300122a0428583fd07963f0a030ca8500af01d453c80d900ca3ab406380e300c229d40328057004603e405b8ffd14e6020c33586cf01fe0a941d584fd150103fe011910512fa219c4c140b7816e038a07cc0e300c229d40638057016e00460118ffd14e6020c339866b0d32346454080059ec2004400280fe81c70ff4063805700c229d405e8d7714fd02f60118a8080cb018453a83d507fa031c02b8023058a35dc19d8569045e0ca405e810e80c315a45438061004612ac54040618b82008c13e85591d4a432c1f180c700ae0ff403080651502170401680f901c63cb456540f99e5a2b1a071c76709b604a453b40658b8200b41f5837f128e2544032840b15962b1c26d85e908922aaa032c023005a2b6456884db0bd211245574061804609f42ac8ea5219613144a384e71501015e03a802d0432015c1fc8abd1be608745584057843201d4112822b22c60f6a021c61b0f31008e06380d900460894047402380ae008c01e8a7500ea15a413b804315722b5c1b085c1218212246b18e94808700f453a8057004615a413b806101b201e4088808f0086038c92f80f900ca1e2a07cc3eb01c7036401e8a750222023c02b80230ad2018402180790f0a01943a7408f80ea29e2030c0570046036401e8a7500ea0f6c19d916f0265015e011803d14ea15a4223805720b6038c11c40578046351c4d58023007a351c28b8569088e10ec25c83d3005a01142aa8125092e03e40918da100c2035425c8f69065e06fa011c07514f22a1401e8a7501b2008c7fe82c109b229cc02b817908760f4c25c8de101b209f44b5842e80af00f453a80d90ef610dc7658a7707fa239a011c0d90ef6142c011808f0ce6127c29485e702720364285852709b201d453b896b0256015c4734139897245b2047c03d14ea42d40418179020212e41d7827d1f7205cc1a54023811e008a095c0d90a4e04a626c8e6a811f00f453a80d9097212f40218178804700f453a80d9025205e485a86730cd6127c35f80231e96397c26c832b1b3e39ac1d58ac1011e0e4c53984091f71008e01e8a7502f242d433986b5093e467406c8ac5004617d41ad85ef063e454c55981df053e1364716412981b204a47b48e670bce040409c808307ee19cc6a3849f225d04a61e9843b1bc20f4c02286e6824b0aec16382cb132e3342071c4b7103d01d603a80d9805a2a0a058c3d71a56008413280a3019246e488f407584fa3a848cb827d00ea0f5c13480d90a7a05e427a80e302ea15c456e85e9024a2b742e080b0824b2b742f484b10b820fac072c9570b422552071c27d00ea0f5c0bc807901c6293c252848501c9038e13e83d71d6e01d40bc84a501c60f2c09b8571159e17a430885c10252112c31d40e380ee01d40bc84350a1609f41eb85db0dca129418186630b0d01d613e82650ae209f406c807514ea15ac6888fef0032)))) (q (q (ReplayFast.packedGroup 6 0x276423b800a806738ec003402f80fa005a011c07d002e001c01e8e3b01aa008c000402d8aca30c2011c0cd00fa360c8044017800e00f473191d70d6d00560ac841480232d6c59e908916dd0036003815707c23ada004c225120d001e0068009007a001c00080110ad215ac2b283c903ae0f640e985e906c217b419280c301aa021a003c007008a00241da85150285001e004803d000e15c42b483c903ae074c18c8015005e10a411283b30581005608081110029001e00383b112f607bc0eb83d90bd2037486585c10d5a24da006c00702f90026003817d0012159400b8001079e00341af804120c21b2433480230852012431b83251d82074a011c1d7079e00341af8017000241843608e731bba010a006c1d7002e00040118429008600a41ea8ddd0ce619bc34c865b1b5a0032011c0070405005e003824480130f3c004894912f63a9401983b1000e0c641af840b1dfe3cca00ace870851001e011835f002a005c0f784c3098a128c02b800100820f3c1e483d9078a001c0374015802e07bc00080530046015c00a802d08520f3c1af8ebf079100b60f78001002a015c8258ea500ae03541e7835f0792102c25680071059005600a8d6b0851005600a856b06be075c86381d2802f005400b84c500c201944bd800100da008c1c1835f005a0f22036c01700ca01a61f5838880cb00541ea8045076a1952030c4c507aa03544bd91a30caa0b0c15a80d6802f008c02b801507aa15ac2b48d4d07da0ec41bf8001002e121c5f38d5303ce0b54153879d1829005e00a83d507da0dfc02b85691a9a008c00b40538aca0052011c0150aca008c1d58e6b09be00e482e801507aa16ec022887a80470eac02b801507aa014c875802280a7018400c805307163bdc76484ed074101862dd83a3074a428c276887a804700547768057075615a408f83d5070e0e240a3801907460e9468384ed1eee008c1e48d790001008e21484c50ad64584309829c802b015c0118949002a03540308001019a0eac39e4061802a0f22011c0150792008c0008319002a015c06680d508aa10a4014800f03b60b62016c0cd00ae0f3c2058ebf0852206c75290ea80470d7c02b897b1d4a0ec40f78319211e3cd41e74015a4760d7c18c84eb071e00540b48057089e14041e781d30816061c47e8000802b131402b8015076200cc2b8890900460c0403882fa8047008c91d801503de423c02b897b1d4a0ec42b7802d1e6a0ae2016c0570ade0054011802d00660ec42b88909247607bc847884712f61314030846b00ca0624146807280cb15c4032901b05ba06541ff8d7080cb15c43d4832680c300cc1d885711212211c0f78d6b085201142628e930b0635c403681f321be07ec3e9402d8a160ec426289791a1e07bc26c8033008a049c1b58ddb22ee462406985e70a4a1bd4368922904b238fc0b885850209005691d801506bd008e91d835e802b131402b8571002a432c7f28d4f1ac63f3c200401580ae15c41ec84c5002a1ec43db862d0c661eec2ea87b8802b015c2b7857107b213141f385dd0c720dac1b382870516005401683bf1e36084a00ac16900020c646b584290052179c011850b01ce371c1168014805b48ec02b84c5231211b40c18ea508fa00b202bc3d3087637e41e984b90876378400880450f3d010e2b581d2805b00441e7402380220ae418c8001005a23dc1db82bf004500b615c8611004715c4123401180120c6400881770851004601e800906320004014802305d20044007834480230044004802300fa0c6401683f50a16063c1d585711cd60c6c6a6908a805b15bc008c009007a008c174800100220fd42b6831b019a0812008c00900460c6400083df030e0d140fa807d0a1600440c740278052003a011c319000200a401e802306be003c1e44023808a046a007d0f71dca071a004c00f004600040048429063200b40138235005241a460d850b00ee250416c80411f7613ac21b89c7231a0d92013c02d001e00f40218027000200242148023001e0c640149069002a142c03b844f0cf60a5c0208fbb09d610dc63e89c6808700f400084b3007f03343ec402d801210a4011877b0631009e11a803d04c5005660d803d05d9003e0118319002a0024214850b0002377403b866b1bfa003c03440158632008c00484290002074c03b850b086a166c2528027079600b430880150756287c3d1815c805b15c41ec401580ee092c11584db03ca0eb400a91490de9009e21a84770a1601dc4a0859b004e15c414a40278c4a030c30884a70bd20f2c21a850b00ee1b32011c03f00020c64004842903ae008c016843508ee15b4021823f035209440fe8057004e0afc1534057852a061c60a404383ae15b401f80010632008c23b83ab143e1f5430a81fd0086153c12640438c22009c19e81e5116500fe2b781d6805b00b42b681d6805b0f6400080090852008c18c802d086a184423b82bf0b820be41e883ab023e177449c402d894e10d4014890e804f079c0b3402383ae000418c80090852008c01383cf007a43dc3608e731f9a0f22013c03f05b1008e1c783cf007e0002008c0390512287a004c24101150006000827c800b034409085fb147a02b47bd860c8007051408c400180f2290c06c8005004e05e4001808f005a2a14285822504b201dc0048023002202fc02188e709b2) (q (ReplayFast.packedGroup 6 0x3de400080730ae2033c03a40d1800e3de40008ca721ee3252032c00707ae09a4049800d1ef2000436386c90cb619a40688045194e32546518a0502b2056c1688571195213ac2e08e8b0a0a13640ef858121de0192068c00707ae024c7bc8001002600a403e800d038e037c6798571019f10ec0ad899701f5024e0568c3b184e001c7bc8001011610e415f85711879022e0038013001a3de40008c5d07ae022c0d68c691d7e2f5406380ad0ae21884636808f18dd022e003800d18ba3de40008013005200f42b58bd5001e31b2041c007001a2f5400980771ef200046518c9b021a324a039c2b719f9004e0038233002601cc5824013800e004c7bc803d015a0f5c134855909ea3aec2b880c70c42034402280cf1df20dbc04584c5001a00040418b1716aa2d9c92e8b5c8107001c009857101a217040418f79007a02b41eb82690ab213d475d80c70c4201140678ef906de022c262800d0002024c5ac8b191f6e2d82041c083000d024e00380130ae203447bc803d015a0f5c134855909ea3aec0638621008a033c77c836f0116131425180010a160f2c30880e701262d4c2f4863b0e42327c39985a10e61022e00383d70ab2148400085c101a62d545b38047011613ac0b78b370c62030c48e40d3800e06b425587d10c222d6420589150c5e18ac2d087ce81a3001c0098ebb015a0f5c134855909ea00f40d68b6f16b647345b440cf88ba26e2063c00707ae3fca056c0ad000d02f600383d7001a31cc6884093800e00347bc8001162605bc58c4013800e031c2b580bf017a15c41eb80130bba3aec0068f790002024c58c8b2b121a2d62049c0010c22039c59184ab0b8203348e583eb0125031e05f80bd0ad615c475d800d16362dbc59691c716b502fe2ac8006817b001c0098571008a3aec1eb8269001a3de400089b3164e30e405e80510e123fbc90080a909ee3f942e090ed019a12dc9399046817b001c75d80130ad62d9c285857118722c9c29083d7001a3de400081dd008e2d5459b84eb1d46096406180a301721704066883a8027001c1eb815b002610ec2b8899700f73aec07d40139d76008c003856b0ae23aec0068f79000202fc89f80c7017a004c0678b1b16de01ec21c91da819f001c1e2837d1d7600347bc800101ce2c6459580cf16c102f6003856b008a0f5c134800d00a21c247f792010d1e02a487680bd102d031e003856b001a3de40008b1716ce2d7403d843723b615645aa40bf800e3aec2b585211ef202fc0638ea1008d031e003856b0ae20f5c75d80bf01a217741f58f790002079406380d3164a2cb459584a70a6d034e003856b0ae20f5c0068ebb017e03442ee83eb1ef200040f284db018e14840698b6f05423a8400940d3895e23146b886ad1a9a216a05fc0070ad615c475d83d7001a3de40008b3716762c3458e8b3d166a02fc2858611087212a41ac40d18ae2001c1eb84cb07d9031e00383d704d200347bc828503fe02a4051401396262c8c5a98b590276041c28583cb00261b5c7048b5a817f2cdc59d8b3d01ce2cca05ec0070bb2134c05bd1d1019102b6006826681530aec7b14087880a311a041c509016101d668090f719e5011e50a8b66807f000406690010b1e2fcc47d8bee801b15c42b5800707ae01d40068047007e1884039823304ca34ac0518019004205148f184cb0c1224242ba81350c5101c62e084eb01c9011e0038ea1000e003461c803f00e60f5c13484f5035a30fc023807102d208cc0544071800e06b40388b5b219e3262038c007187201c4867814516da028c12c88fa80e330e420584cb194212944814047800e00fc0068c39187e0f5c0d680750c4201cc7bc800100ee011c61580711942286c6544047987205a475f84cb19e211f40888137011100fe003800d07ae09a47bc800121f63a3c02391eb007e30e4041808716de32ac75f8cf6810f001c0068c391d1e43ec1eb81ad010e02a65ad8b2d081613ac79983eb239d021e003800d07ae06b461c80470a1243ec7bc800100ee021c64c840b09d623dc2cd8f3308f22662043c007001a30e487d8f790002033425687d8807f001c1eb8269008e47ac74790fb00ea003431080731ef2156401f8086811f18442058199235500fe00390fb011e00fa049c0d51049022e5aa8a1509d6022c59b408f895612dc5f9403f800e000487d803f20021f6201fc0070b8200042ac90fb097600fc64982a109d631e4045c0c3022500fe003800121f600fa043c00707ae3de40009049011600a4043408b800e2d945b5848516ad021e00385c120920f5c13491eb1ef200040438d01194e033475f8797011633d2043c0070b8241241eb826923d63de4000808719460334007879719e6022e6a785bf23f5021e82484ba81073a84003407989d6324203ac00707ae09ac0aa80a280e7171c0034071800e0f5c7f1406f89c607f2036cbe517ae2f8c1508bdc80cb001c1328346802f001c01e8017091a093c0974017807a005c096406187d601842df84190f81018620d841f0f7d015e0118d69007a008c01781f9025d014e20c87fa8093079c39c4023807a002c02980491ba2008a029c03301a9012601e802f2015010e0f38b1e805f1234003400b805e002c011c0330001002e003803d00462f5403b8bf1086e002c5f585590ad62fbc5fb91db0ade2fd2005c03d13aa) (ReplayFast.packedGroup 6 0x412c8068035075607740cf81ef002e07f42b98625008a000417286530c86191c045806b01220c1c8a5833302020bd4106805301d6178c06482d30b86165c2498e17088604b40b48095015201b438e86890d8602dc05c805b059902e644088cd116e22642cf8314816f002c0fe809b015f109c21088b48153002c5af8cd319b6337c47d8cdc812b002c0fe809501361fe43f887ff1006069c22985230521026e0058001140e12948964095902a20c43fe8819106e20e40d285230b9e13ca029c00b000e07f40008ef921da3dbc0418053106220cc27d87fc80a7025402987f8812b002c00784ad140d0246005878e81170bc427b406b801615cc32386530002022c0358007028a065c48b85ac8117002c00385730c8e0b943298333041a0324249808b01c202443c384270f15024600581fd0fde2034408880908a644b2045c0010106202c4068419101101ae041873a804b001c1a4806a802f00e400b8dc9004901ae891865706ae028a012c00b000e005c4738039006a40341eb8573075607740228e29033e0b942d98f0505be007c1e0851f010e182c32b80570645007e1f88e17080d005e005800707ae007c0518025004207bc01a900d075600e44738071040244e417386f30d5236846b6885d0ae607740228d65033e005c0cb808b015203f403586231ade195a00bc00b000e0f5c02288e7003e00d405181ef007201c4100913905ce35b442e85730122374c28f80871352005c4ae40918bc624c200fc00b000e07bc354885d00e20b840128ff5003e00e447382012272026c10382091aca35640649165000e0fc4806803507ae0eac0ee819f008a03dc04584dd080a237a045ca1700450096005800703de01c4354885d05c2239c01c83d7013e34440cd81c5004a08241f980c901e602ba038c007009e073c688406980162d1c59f816f1689019606e895c806b001c00581ef00ca01c404882750ab2011401a81fd057a1bcc10088e71ab20b9c0a281970e4e01a46ce80ba806b001c07a8dcb000e4574003806507ae01c42ac8569011207bc00381ad0aca000401a808b000d00d600580950f12079c01a40b3801621f2058c7f900a61ff2056c00710ae11440514093800e002c189824906920de2048c0070ad20244045d0cb0115024600381ef000201c404485650ab2020c06a806507ae06b404840838016157c8d68dd11bba19bc6d680831cf603345f740918e8e1d0c20f8740811745441c640898166001a041c00b03ce157a038c569000e01941f5838b070e006468885570192117c06e84cb14223992034c0070a2e02da032c0070166019425c802280cb019482580679b16008a032c057008a36fa009c1e71425003e0058066801b2bec005c0070b8e001c00783d700e2002c2bc8d2b003201a2005c00700e2003c00580ad007a0f5c2b885dd017e004c0328077001a3de400080830a16022461c8c2b22e20242044c007008a0f5c13480c71df20aec05f803d00263de4000802900ee00342858089011641a460d8c2523b60a84751843704b246dc6244089800e142c25183d7017e06b4009807d001a18440478911184627947048e9f0dbe006424f8fd909b225ca038c00f001602fc05680650106001c28583d704d213d42b8803d011230e404584b10bd201c4612408b807a30b2044c00707ae17740d6801300ee00347bc80010112022c8d580918122319a045c00707ae177426b8cf08113001c2ee801300ee3de400084a522e247146154083801e002c05f80ad007a30a400380b10a1230dc003801300ee00347bc800122e20244632400f800e022400580ad00ca003c1df80b0801f001c2b880bf007a004c7bc8001005201dc06485091852020c007822d0116024408482831871022e0068be4801f001c0098077001a3de4000800f18ad020e262836b024e45dc0414089800e002c26280ad007a0f5c2b880bf04d213d40228065001a099469580b10a3e028c00c8021009a242404186eb060a083c10c808918421acc60d4089800e02c41df850b07ae02fc0d68f790002004c014800d011223c46de85e70bd611b451980868113001c00980771ef2000415091db02de13ac03a8c008107001c7bc836b11ae376a03ac40b08f2251201dc3eb1271003e0488c1a8017001c01d800f017e01141eb800d1ef2099469580b101460064010804d001606b405480b902c202f493582c921b615c47f28075010e01ee8d9838880eb0194009807d001a132c03d808302621aec060400b800e02c428f83d7015a004c2b882eb00ea002a03dc007001a2f5400980771ef20004650810d193101d603d80068077001c006800f17aa02b405f83d7002601f403b8f790002325c05885090a3e0244652857105d603ec005400f801e001c05f83d7001a099c695803b00ea2f940038f790002004c01481031ed501d60038f790002004c014800d1c9e317a007c00707ae34ac01d8f790002004c05f80291c9a1984739800f000e004c7bc8001005201fc00691ba80cb001c75080ad000e0f5c13480931ef20004032803d19e634042b884f500ea30e436384eb0b82196c28281e51996030c3eb4065800e024c0458f790002004c01480650cd619bc35f8dad01a2040c0e38cf3019e0224726813720250196003808b1ef20004009802900ca42b406840cf800e0f5c049801300fa))) (q (q (ReplayFast.packedGroup 6 0x138c03785590ada32dc66c81ad1a9a070c60a40038006016e0058c128007001c0058521005201dc00984d90a16156400184d1098a038487d837f1812398429386fd0cea0214080810908de312c21991da8007001c005803d07ae15640d6801700ee016c264800319a6336c8ab816f00ea3842001c0070016142c01e802900ee41a4604836d000601948b88c0a80cb002c66a810d189d016e00585210ae5014e01e8569015a010a023cd5700874274003403f800e0eac82380290026136404086731a92127c12c85270e46142424980c8806b002c021402f883a22ea011d06121ee2d9a009c0231cd60fac0094023800e002c0f781fd006a156400b801307d60e1c01190cb125d008e00583eb03fa005c328892e802f07740034013800e002c01a81ef000240341d580130b6e0af401780170156002c50e8a2314160a845104017800e002c017900d03de004c15e85b9006a0eac0ee8001004628745119031002d00be00581ef00260af401a8039005e189478e8572805f002c003900d03de004c15e85b7059e16f401a83ab03ba00040178c15143a288c2b684eb1442142c75182591a223d64839829a805f002c003900d03de004c15e85b7006a0eac0ee800103ce49ea00bc5bd003e13ac2314013800e403401a83d7075607bc009856d005e005c4898023800e002c2b681dd000207f40f387770f0249ec1728d630b9a17142d0876b0ede0b4c2cc877f05460c5c1b140178046005a017c0070bba05b417540239226004a00bc007002615b4120900d075600d40f7801d002e14c40178d47004500be003800b03de00d41eb900d075609042b6801d03fa305400085dd035a002c0178cd919aa12ac29b402f8016170400f8ce309563aca00fc1cd21ed0076003800b182a00041eb803103ca017c65b8027001e00f42ee81ad011e281a00bc007001640340f781fd002615b401a83ab03ba145429d85a124f5004e003800b201a00d41eb83ab03ba07bc00b81fd003a01b40098d5d003e00fc017804719ae33940328ce0808f002c0fe800100a6016c0238b5716d6019620584eb117d016e10e876880a732f459c8187199d00be005800707ae07bc01a900d0756077400b801d00da004c6ae801f03fa00bc0298769044a2cec9228b3280a7136c10f886a805f00bc01fc00707ae07bc01a900d0756077400b801d00da004c6ae801f007a016a017c00700160f5c0f78035201a0eac02281dd002e007403680131aba007c0fe8001005e0324219803f09b622f4435822b11c500fe0058b2f195e120465b402f800e002c28f808706460094017888509b62cbc65b8cb100ee286a017c8bd11a211ec46240258016303a00fc00b0002079c0188077003e079402f8299196e183c27591db086601d424b8a06803f002c0de4013800e002c00e83fd201a0f5c1d58017008a07bc000801304ae35a40808025003e3b1401f8d73005e06f201fc007010e1184064402f801600040f38a07225a026c2f789530f2a221200fc00b000e40341d583d7008a00d400e8013002e095c6b4802500da07bc0fe85730c4a007c0b481171ad613746b980dd02160f04191820b04120284051804f029e06040c18ef9005e0b4c138806b00a6108410a887f062e225a00fc007201a0eac022803503ba067c00e803f0af6147c00f80c8807f002c003900d07560f5c022803503ba067c00e8013002e095c6b4802500da07bc0fe85730c4a0c8c4d480d502163efc0978065019203b407780a3005e096401f4065801603540fe80010416082401791ad2002020c03280cd17d901960058001200207f42f78065019a01e4448408391ba23542a2887880cb002c000900103fa17bc18880cd00f2220a017c06510061fcc18887f0804b001c01e8a37005e04ba009c007201a0eac00e806d03de0004009802480db001c6d081591d49009611e802500b5019640287fd0ff61fcc23d83a70681016e0058007201a0eac0f7801703fa00040419078804b002c003801d006a0f5c2b9803d01c20db400180250416178c73280c8804b001c005803507ae15cc1b680e1007a05a4183801d03de005c0fe8625004a065c196832f01ba0c8c32b902705a609c4035805b00a7014c210887f112e167418a405b8fe61fd417b880280a7230c2108804804b002c0038035201a0f5c2b9836d0006038401e801d03de005c0fe83ab03ba42fc1578053065e00940324053800e08f41838625006a0f5c19a85d70c8239941e0820900da014c4218875118e016c466405380a6107c46188bf244221ca036c84511a6236c43b805b8a8a177a029c88b083e224a00ec00b000e40340f7801703fa00d41eb8573008a0eac000904b071a0064900809f1a2209b400e825704120324249801300a63be4070805b05e2354a02dc00b06e200f40b4830703fa18940cb832d05e6190c02d406b911a232c17b889880b7002c0fe80b1016e02e2029c00b03fa000404180d501610076005800707ae0e3400c809f2402412c0f78017006a15cc00e8053007a056406a81bf00ae067404840538016001c00e83d7071a006404f904b201a00d41d581dd033e07bc00b8573008a06b4003800b03fa00044148d5301aa06040f3814500b644b404d805280b711d42fe846e80a7002c355847e803b002c003838d00323444136825907ae027c09b9201003a) (ReplayFast.packedGroup 6 0x27a051c0331c6e0002037c033000237743378dad1c6e000a005c00b00dd017e005805e8143002c13040079a8e001a04fc35d000d02761ee8006813706b400340998016036a04bc00b03a1025600581628127002c2af409180160af2047c00b1cf902360058e6081170d2c003408780163022041c00b182901f68fd800680f3411c0034077801639c203acdf3000d01c6052800680db002c4d2406b80162682032c00b168901860058ce080b3002c4d3405580163032029c00b19c5014600589de809f002c629404d80162c3a023c273000d010e0058cd2807b002c66c403580163352018c00b181500ae00581fc8047002c597401f80162fe200ec00b168d006e0058b3e80230f5c003400f80a2001a004c00b1fba2fe2001c0090006357410c8033003a001c005800f001215640018d690202357410c8d6b011a00f40198001002613640088c0902fe002c2f78c0f181641842528098802300cc0f38000801f002c0038013001e0dfc004803d07ae15640d680330006357473882410002004401081e70033002c608401187d6003e00580070012000c6b590cf1ad2090401e900d21d613240c284dd0de215ca001c007001200f400983d7001e403426480ad000609d468480468007002c00380030012003c186900c8007002c00383d7001200f4007900d099202b40098d4d00660004001852109c601bc2ac85650a6a00640d68001115e22cc45888a70c4e108c00840198016000401884e303ce2d12007c3eb000e003c00480131a9a0eac01e83d7035a0dfc015400f800e002c1d58013001215a484784c900660004001800f016600f41eb81ad06fe136400c88e3168e007c0114019806600040f3800e802b3f6c87b400f801200cc00d400980660004001801309b200241d58015006a2c8c0078b2b1fb604fa007c0070086003c00983d7003201140198001000600544ce8009075605b4757844309c600d427285691b1615540618b2d03762c9425880928087001c00483ab006600040018015164600d41eb80190026003c1bf84d9035a2c9c0108e2f036a06bc7298b2a80330fac00440159aca003e00580070012004c1bf80330002003c0fe83d7075600641208147002a00be1f580219aa6168c6aa80b1015e00bc45b4015800e00540d64019801600cc0fe8001001e004c004837f0756000c58e8b2300320fac2b68565165a353459585c1117227d4844401980160024019800100062c740fe800f165200cc000800307562c8c1508b2b0082004c1bf83eb0ad22cb46a685c11a8627d445c40098016001c01980010006004c0048019006e00e4688803503fa48d48fd8b23115a13ac6dd8b2a8013002c00380330002000c009838900120084028804f009a355c6d0804303fa06d437982ef1aba2c8c72984ef1655010e003800900a2004c0278d57071216bc80683d70096138c0298d6500660004001804280970e24003900d002616bc90980c908be001c00985af24261de40644009800e004c1c485af201a0f5c688809f246a04dc0049213019210cc247845f009609046b48ec901da4742025c007006600048fd900d0946000c591901d164d002600383d7071200240098d11246a027c2d7900d0066000400184e30096014c021c99d0085014e32584650375012e6ae8d69036211a2021c0070026138c8fd8045006600040018b23006a2ca445888ad09d62cac152856900962c92004c00700160f5c04f9201002616bc02280330002000c15e807103fa06d40db86a9040206e426f8d5d05ce0fcc074859701960ce42f1830b1641000e001800900b2079c00d402b80c21f0c3de84250f8d006e003800b007a0f5c2ac81ad002600ac3b880711aea1bcc00d873c8057001c005803d07ae15640d6801306fe010c0388d750de646ca00ec007007a0f5c2ac81ad002600741bf802b00871dd43b98419083a106c3bb87390efa13246a7402b801601c47388d750de6078200ec00b0ee239c43c240098006004c02a8009003a0eac01581e7007f002c02c80d5235a201c73887f68057002c001801303ce0164037801d00aa004c1d58374803b000c00984d90056138c02a8de51e260074337402b97ea002600480031bba19bc6d68055002613640f38e7b007e00760158c7480130024001801d0077001c01c91050756411c854843e803b3774339865b093e015400984d91e2639740f3852d0a0e18d42b48c988013004c26c800300120154789803f192d000e001801d000e0f5c2ac801304ea355c029401d8016000c00e8565190d0076003800b00061564640801304ea355c1eb8569182a00ec64284ab003900ee003800b0b82004c2b48d4d0ab2278c6c5809d0962002c04e86ad0bd2025a00ec007008210f40d5860f0085000e003800b002613641eb80031912156464084eb21ee1b1c32d85030016001c87b86c70e0e1b046d589fd09b2077c007803909ca138c6438f4b2452086473082590942383c07880a3069e06ca00bc5c11d15000e03e8003000e002c032803d002613641eb8559002e06b400e84c90ada403466b8ce106fe4184205801f89d61b1c4a2893d0cb61094745401d800e002c01e855900ca01640098d4d182a00ec66a8ce10b82138c00e801e8077001c00583d7007a02b460a86110956170401d902280cb001c005803d00b2004c1eb8ce519c6)) (q (ReplayFast.packedGroup 5 0x17c1bf802e800700cc0008041000a357410c8241000e002400984d90006003c0304003800600cc00080cd002602fc84780051ad2040400484ad081610b469c83fd009e43ac2758998801b001c00280bf0022026c6b481011aba086401b82410012000c0b480330002004c26c8f97023a03540498087003200340218035007a12a421a85ef0a164762006c0330002010400980051aba086412080070012000c26c8019001e12b4205800d1035003e3cd8052801b102c1f5882c800b0014004800c800f00cc0008005001202fc003801b001e007487b86c70cb61b24020806d00b201ac02280030026136400880cd002e42240418023097a138c0b6806500d23abc2858ea30c1e0d0c221801503961274045849703d204dc026840904be029c05a400780ae004c007824101320dfc0038f69099e35947bb400f8112019a005c03700950026001803302d2035401980010006033400980091aea1cf43a3837f0e7e10943cb40098066000400180cd0091001600280030066000401481690026004400584e509be138c0f3804500a2006400480310082024c02e8d23004e3afc330805500b6279c0128dab10f6003a004c0090015003e00883c10a12000c0b4803301aa000400281e7001600e425c8f6901423b642ff808c80170014019800103ce079400f4005800600cc00090a10016003c01080050031002601d809c800b003c02280030066000401480130012025c040807f09be08640288101012a01d417f8fbf1cce02740024021801e000c0198001005200847e580548017000c0198001001e004c005816901aa024c39c40218cde000c6d680a2801f00b4227800302d200cc000801301aa01bc00783fd06fe0e142018021235a38dc33287f7007e1b54048802b036e01dc6ba821d0562088421884df1026023c41085fb05ae0a44411402182d20354000800b1f69003e0018169006603540008013001e002c3d0400f80c6000c019802d0026011c261800f00e235d4010407182d2413a023c06300de000c0b4803301aa004c6a6800f008e00e403d404782d200048d680d500561fec40087f8801f004c0088073028e1044209800f075601f416580c500e2133402384f080e7004401c905d0135018e037800302d200cc00091ad005a00a473381011e2a018a016c02d075601e40078003006600040668084805b01cc0018033000200a40168ef5184500b60148e0122ce19847398fcb005901ce0378003006600040b491ad00e6003c1d58079010b000c0b4803301aa004c02b8d170fee06e40154073805205a471b86610cbe39cc35f8fcb19da01cc75f8cf91e8623fc58880850432) (ReplayFast.packedGroup 1 0xa02240028d650066000405f8007001a0014008809b0006004c6ae80770016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26676 : (runProg 6 (evenMask 217) (s26676,get4 s26676 0) p26676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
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
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h72 h74 h85 h98 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u98 Z1932 98) 101) 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4949,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u116 116),Z6314,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u44 Z2129 44),(R (R Z7210 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3203⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5345,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6759 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2398,Z7425,Z2398,Z2398⟩,Z3390⟩,⟨⟨Z671,Z5500,Z671,Z671⟩,⟨(R u85 Z1487 85),(R (R Z6911 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z7846,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3820⟩,⟨⟨Z804,Z6010,Z804,Z804⟩,⟨(R u98 Z1753 98),(R (R Z7050 u10 10) u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u121 Z2934 121),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5018 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,Z6484,Z1109,Z1109⟩,⟨(R u44 Z2230 44),(R (R Z7247 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3262⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5371,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1329,Z6788,Z1329,Z1329⟩,⟨Z2434,Z7478,Z2434,Z2434⟩,Z3546⟩,⟨⟨Z707,(R Z5763 u36 36),Z707,Z707⟩,⟨Z1530,Z6935,Z1530,Z1530⟩,Z2753,Z3888⟩,⟨⟨Z883,Z6053,Z883,Z883⟩,⟨(R Z1812 u97 97),Z7077,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u121 Z2973 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5078 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),Z6713,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2311 101),Z7296,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u91 Z554 91),Z5394,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z6830,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2471,Z7538,Z2471,Z2471⟩,Z3644⟩,⟨⟨Z749,Z5799,Z749,Z749⟩,⟨(R u27 Z1566 27),Z6976,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2819,(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z932,(R (R Z6104 u10 10) u74 74),Z932,Z932⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7143,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5295,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1175 85),Z6734,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2362,Z7383,Z2362,Z2362⟩,Z3352⟩,⟨⟨Z640,Z5431,Z640,Z640⟩,⟨(R u91 Z1422 91),Z6882,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u98 Z2584 98),Z7679,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3749⟩,⟨⟨Z773,Z5867,Z773,Z773⟩,⟨Z1626,Z7025,Z1626,Z1626⟩,Z2847,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨Z1001,(R (R Z6190 u10 10) u74 74),Z1001,Z1001⟩,⟨(R u101 Z1999 101),(R (R Z7183 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3144 121),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4957,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1072 85),Z6354,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2170,(R (R Z7227 u10 10) u74 74),Z2170,Z2170⟩,Z3208⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5352,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u120 Z1240 120),Z6764,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2406,Z7432,Z2406,Z2406⟩,Z3445⟩,⟨⟨Z679,(R Z5548 u36 36),Z679,Z679⟩,⟨Z1501,(R (R Z6916 u10 10) u74 74),Z1501,Z1501⟩,Z2700,Z3837⟩,⟨⟨Z815,Z6021,Z815,Z815⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7056,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 Z2938 121),(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z6578,Z1113,Z1113⟩,⟨(R u44 Z2239 44),(R (R Z7263 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3267⟩,⟨⟨(R u65 Z443 65),(R Z5375 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),Z6795,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2439,Z7487,Z2439,Z2439⟩,Z3563⟩,⟨⟨Z717,(R Z5771 u36 36),Z717,Z717⟩,⟨Z1536,Z6943,Z1536,Z1536⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z905,Z6058,Z905,Z905⟩,⟨(R Z1817 u97 97),Z7090,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2977 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5147,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z6717,Z1135,Z1135⟩,⟨(R u101 Z2320 101),Z7315,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3303⟩,⟨⟨Z565,Z5400,Z565,Z565⟩,⟨(R u91 Z1389 91),Z6851,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u104 Z2481 104),Z7556,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3651⟩,⟨⟨Z754,Z5822,Z754,Z754⟩,⟨(R u91 Z1584 91),Z6981,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2827 u56 56),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z936,Z6126,Z936,Z936⟩,⟨(R u37 Z1971 37),Z7164,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3101 u108 108),(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5320,Z181,Z181⟩,⟨Z1180,Z6742,Z1180,Z1180⟩,⟨Z2371,Z7389,Z2371,Z2371⟩,Z3359⟩,⟨⟨Z645,Z5452,Z645,Z645⟩,⟨(R u91 Z1426 91),Z6889,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2594,Z7720,Z2594,Z2594⟩,Z3754⟩,⟨⟨Z777,Z5960,Z777,Z777⟩,⟨Z1642,Z7030,Z1642,Z1642⟩,(R u120 (R u104 Z2893 104) 120),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u52 Z1009 52),(R (R Z6222 u10 10) u74 74),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z7188 u10 10) u74 74),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,Z3172,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4964,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6378,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2217 u108 108),(R (R Z7235 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3219⟩,⟨⟨Z300,Z5358,Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6773,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2415,Z7455,Z2415,Z2415⟩,Z3470⟩,⟨⟨Z686,Z5661,Z686,Z686⟩,⟨Z1507,Z6921,Z1507,Z1507⟩,(R u101 Z2732 101),Z3868⟩,⟨⟨Z826,Z6030,Z826,Z826⟩,⟨Z1782,Z7065,Z1782,Z1782⟩,(R u121 Z2942 121),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5036,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1123 85),Z6598,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7281 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3274⟩,⟨⟨(R u27 Z518 27),(R Z5380 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1358 u74 74),Z6803,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2447 44),Z7506,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3591⟩,⟨⟨Z721,(R Z5776 u36 36),Z721,Z721⟩,⟨Z1547,Z6948,Z1547,Z1547⟩,(R u120 Z2783 120),Z4727⟩,⟨⟨Z916,Z6082,Z916,Z916⟩,⟨(R u104 (R u98 Z1857 98) 104),Z7109,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,(R u121 Z2981 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5175,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z6725,Z1139,Z1139⟩,⟨Z2332,Z7340,Z2332,Z2332⟩,(R u120 Z3307 120)⟩,⟨⟨Z596,Z5407,Z596,Z596⟩,⟨(R u91 Z1393 91),Z6869,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2523 121),Z7640,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3666⟩,⟨⟨Z759,Z5840,Z759,Z759⟩,⟨(R u91 Z1592 91),Z6990,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2832,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z6162,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7171,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z3112 57),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5326,Z191,Z191⟩,⟨(R u85 Z1188 85),Z6747,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2379 u102 102),Z7399,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3376⟩,⟨⟨Z656,Z5474,Z656,Z656⟩,⟨(R u91 Z1430 91),Z6898,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2642 u116 116),Z7786,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3795⟩,⟨⟨Z783,Z5972,Z783,Z783⟩,⟨Z1651,(R (R Z7037 u10 10) u74 74),Z1651,Z1651⟩,(R u120 (R u104 Z2905 104) 120),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1026,(R (R Z6230 u10 10) u74 74),Z1026,Z1026⟩,⟨(R u121 Z2096 121),(R (R Z7196 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3180,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5005,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z6398,Z1095,Z1095⟩,⟨(R u44 Z2224 44),(R (R Z7242 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3247⟩,⟨⟨Z326,Z5366,Z326,Z326⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6779,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2430,Z7460,Z2430,Z2430⟩,Z3495⟩,⟨⟨Z700,Z5736,Z700,Z700⟩,⟨Z1515,Z6930,Z1515,Z1515⟩,(R u101 Z2740 101),Z3881⟩,⟨⟨Z830,Z6040,Z830,Z830⟩,⟨Z1791,Z7070,Z1791,Z1791⟩,Z2946,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5041,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1127 85),Z6702,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z2291 37),(R (R Z7286 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3283⟩,⟨⟨(R u91 Z544 91),Z5387,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z6823,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u104 Z2463 104),Z7519,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3614⟩,⟨⟨Z726,(R Z5787 u36 36),Z726,Z726⟩,⟨Z1552,Z6956,Z1552,Z1552⟩,(R u120 Z2794 120),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z925,Z6096,Z925,Z925⟩,⟨(R (R u37 Z1888 37) u38 38),Z7126,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,Z5191,Z141,Z141⟩,⟨Z1148,Z6730,Z1148,Z1148⟩,⟨(R Z2353 u38 38),Z7364,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3317⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5415,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),Z6875,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,Z7658,Z2541,Z2541⟩,Z3743⟩,⟨⟨Z768,Z5850,Z768,Z768⟩,⟨Z1606,Z7007,Z1606,Z1606⟩,(R u120 Z2839 120),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z6175 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R (R Z7176 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3137 121),(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5338,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1201,(R (R Z6752 u10 10) u74 74),Z1201,Z1201⟩,⟨Z2385,Z7406,Z2385,Z2385⟩,Z3384⟩,⟨⟨(R Z666 u69 69),Z5491,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),(R (R Z6903 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u52 Z2649 52),Z7834,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3814⟩,⟨⟨(R Z799 u8 8),Z5986,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1657,(R (R Z7042 u10 10) u74 74),Z1657,Z1657⟩,(R u121 Z2930 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1036,Z6294,Z1036,Z1036⟩,⟨(R u121 Z2109 121),(R (R Z7203 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3187,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4950,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1041 u116 116),Z6338,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z2148 98),(R (R Z7212 u10 10) u74 74),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3204⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5347,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u120 Z1231 120),(R (R Z6761 u10 10) u74 74),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2401,Z7428,Z2401,Z2401⟩,Z3430⟩,⟨⟨Z673,Z5502,Z673,Z673⟩,⟨(R u85 Z1493 85),(R (R Z6912 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z7847,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3822⟩,⟨⟨Z806,Z6012,Z806,Z806⟩,⟨(R u98 Z1754 98),(R (R Z7051 u10 10) u74 74),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u121 Z2935 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5019 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z6488,Z1110,Z1110⟩,⟨(R u44 Z2233 44),(R (R Z7259 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3263⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5372,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1330 u10 10),Z6790,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2435,Z7480,Z2435,Z2435⟩,Z3547⟩,⟨⟨Z711,(R Z5765 u36 36),Z711,Z711⟩,⟨Z1532,Z6937,Z1532,Z1532⟩,Z2771,Z3891⟩,⟨⟨Z896,Z6054,Z896,Z896⟩,⟨(R Z1813 u97 97),Z7083,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u121 Z2974 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5081,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R (R Z6714 u10 10) u74 74),Z1132,Z1132⟩,⟨(R u101 Z2313 101),Z7301,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u91 Z555 91),Z5396,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z6833,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u104 Z2475 104),Z7552,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3645⟩,⟨⟨Z751,Z5808,Z751,Z751⟩,⟨(R u27 Z1571 27),Z6977,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2821,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z933,Z6106,Z933,Z933⟩,⟨Z1958,Z7144,Z1958,Z1958⟩,Z3091,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5297,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1176 85),Z6736,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2365,Z7385,Z2365,Z2365⟩,Z3353⟩,⟨⟨Z642,Z5432,Z642,Z642⟩,⟨(R u91 Z1423 91),Z6883,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2586 98),Z7680,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3750⟩,⟨⟨Z774,Z5954,Z774,Z774⟩,⟨Z1629,Z7026,Z1629,Z1629⟩,Z2858,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u52 Z1002 52),(R (R Z6198 u10 10) u74 74),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z2000 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3149 121),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4958,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1077 85),Z6356,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2175 44),(R (R Z7229 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3209⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5355,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u120 Z1242 120),Z6765,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2407,Z7438,Z2407,Z2407⟩,Z3446⟩,⟨⟨Z680,Z5587,Z680,Z680⟩,⟨Z1502,Z6917,Z1502,Z1502⟩,(R u37 Z2703 37),Z3854⟩,⟨⟨Z816,Z6022,Z816,Z816⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7057,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 Z2939 121),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6584,Z1114,Z1114⟩,⟨(R u44 Z2242 44),(R (R Z7264 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3268⟩,⟨⟨(R u65 Z447 65),(R Z5376 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z6797,Z1355,Z1355⟩,⟨(R u44 Z2441 44),Z7488,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3564⟩,⟨⟨(R Z718 u74 74),(R Z5772 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1540,Z6944,Z1540,Z1540⟩,(R Z2778 u38 38),(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z906,Z6066,Z906,Z906⟩,⟨(R u104 (R u98 Z1845 98) 104),Z7092,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R u121 Z2978 121),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5152 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z6719,Z1136,Z1136⟩,⟨(R u101 Z2322 101),Z7334,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u44 Z574 44),Z5401,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1390 91),Z6853,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2484 u108 108),Z7558,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3661⟩,⟨⟨Z755,Z5829,Z755,Z755⟩,⟨(R u91 Z1585 91),Z6983,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2829 u56 56),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6134,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1972 37),Z7165,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5321,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,Z6743,Z1182,Z1182⟩,⟨Z2374,Z7390,Z2374,Z2374⟩,Z3372⟩,⟨⟨Z647,Z5462,Z647,Z647⟩,⟨(R u91 Z1427 91),Z6892,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2600 52),Z7721,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3756⟩,⟨⟨Z778,(R (R Z5962 u10 10) u74 74),Z778,Z778⟩,⟨Z1646,Z7034,Z1646,Z1646⟩,(R u120 (R u104 Z2895 104) 120),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z6224 u10 10) u74 74),Z1016,Z1016⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z7190 u10 10) u74 74),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3173,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4981 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6382,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2219 u108 108),(R (R Z7236 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3233⟩,⟨⟨(R Z322 u8 8),Z5360,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6774,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2421,Z7456,Z2421,Z2421⟩,Z3472⟩,⟨⟨Z687,(R Z5714 u36 36),Z687,Z687⟩,⟨Z1509,Z6923,Z1509,Z1509⟩,(R u101 Z2734 101),Z3875⟩,⟨⟨(R Z827 u72 72),(R (R Z6034 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1786 u36 36),Z7066,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2943 121),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5037,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1124 85),Z6600,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2276,(R (R Z7282 u10 10) u74 74),Z2276,Z2276⟩,Z3276⟩,⟨⟨(R u27 Z524 27),(R Z5381 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1377 27),Z6804,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2448 44),Z7507,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3596⟩,⟨⟨(R Z722 u74 74),(R Z5780 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1548,Z6950,Z1548,Z1548⟩,Z2788,Z4731⟩,⟨⟨Z918,Z6084,Z918,Z918⟩,⟨(R u37 Z1880 37),Z7112,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2982 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z6726,Z1140,Z1140⟩,⟨Z2341,Z7341,Z2341,Z2341⟩,(R u120 Z3308 120)⟩,⟨⟨Z608,Z5409,Z608,Z608⟩,⟨Z1394,Z6871,Z1394,Z1394⟩,⟨(R u121 Z2525 121),Z7654,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3668⟩,⟨⟨Z760,Z5841,Z760,Z760⟩,⟨(R u91 Z1596 91),Z7003,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 Z2833 120),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6166,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7172,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z3118 57),(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5332,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1190 85),(R (R Z6748 u10 10) u74 74),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2380 u102 102),Z7400,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3378⟩,⟨⟨Z657,Z5478,Z657,Z657⟩,⟨Z1446,Z6900,Z1446,Z1446⟩,⟨(R Z2644 u116 116),Z7788,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3799⟩,⟨⟨Z784,Z5974,Z784,Z784⟩,⟨Z1653,(R (R Z7038 u10 10) u74 74),Z1653,Z1653⟩,(R u120 (R Z2907 u116 116) 120),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z6232 u10 10) u74 74),Z1027,Z1027⟩,⟨(R u121 Z2100 121),(R (R Z7197 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3181,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5013 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z6450,Z1106,Z1106⟩,⟨(R u44 Z2226 44),(R (R Z7243 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3258⟩,⟨⟨Z343,Z5367,Z343,Z343⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6781,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2431,Z7474,Z2431,Z2431⟩,Z3496⟩,⟨⟨Z701,Z5737,Z701,Z701⟩,⟨Z1518,Z6931,Z1518,Z1518⟩,(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6042,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1799,Z7071,Z1799,Z1799⟩,(R u57 Z2953 57),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5048,Z88,Z88⟩,⟨(R u85 Z1128 85),Z6704,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2304 101),(R (R Z7290 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z546 91),Z5390,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z6824,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2464,Z7520,Z2464,Z2464⟩,Z3615⟩,⟨⟨Z728,Z5789,Z728,Z728⟩,⟨(R u27 Z1554 27),Z6957,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2804 u102 102),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z929,Z6098,Z929,Z929⟩,⟨(R u101 Z1895 101),Z7139,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z149,Z5192,Z149,Z149⟩,⟨Z1157,(R (R Z6731 u10 10) u74 74),Z1157,Z1157⟩,⟨(R Z2354 u38 38),Z7365,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3326⟩,⟨⟨(R Z616 u108 108),Z5416,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1400 27),Z6876,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2554 52),Z7673,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3745⟩,⟨⟨Z770,Z5851,Z770,Z770⟩,⟨Z1620,Z7008,Z1620,Z1620⟩,(R u120 Z2840 120),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z6178 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),(R (R Z7177 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3138 121),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5340,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,(R (R Z6753 u10 10) u74 74),Z1203,Z1203⟩,⟨Z2388,Z7408,Z2388,Z2388⟩,Z3385⟩,⟨⟨(R Z668 u69 69),Z5494,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1476,(R (R Z6905 u10 10) u74 74),Z1476,Z1476⟩,⟨(R u52 Z2651 52),Z7835,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3816⟩,⟨⟨(R Z801 u8 8),Z5994,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1658,(R (R Z7044 u10 10) u74 74),Z1658,Z1658⟩,(R u121 Z2931 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z6296,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2112 u97 97),(R (R Z7204 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3194,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4951,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1069 85),Z6340,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u98 Z2160 98),(R (R Z7213 u10 10) u74 74),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3205⟩,⟨⟨(R Z272 u38 38),Z5349,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u120 Z1234 120),(R (R Z6762 u10 10) u74 74),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2403,Z7429,Z2403,Z2403⟩,Z3441⟩,⟨⟨Z674,(R Z5545 u36 36),Z674,Z674⟩,⟨Z1496,(R (R Z6914 u10 10) u74 74),Z1496,Z1496⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z7852,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3823⟩,⟨⟨Z807,Z6018,Z807,Z807⟩,⟨(R u98 Z1758 98),(R (R Z7052 u10 10) u74 74),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u121 Z2936 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5020 u36 36),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1111,Z6498,Z1111,Z1111⟩,⟨(R u44 Z2235 44),(R (R Z7260 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3264⟩,⟨⟨(R Z352 u69 69),(R Z5373 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1344,Z6792,Z1344,Z1344⟩,⟨(R u44 Z2436 44),Z7481,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3550⟩,⟨⟨Z712,(R Z5767 u36 36),Z712,Z712⟩,⟨Z1533,Z6940,Z1533,Z1533⟩,(R (R Z2774 u38 38) u56 56),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z898,Z6055,Z898,Z898⟩,⟨(R Z1814 u97 97),Z7086,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u121 Z2975 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5085,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z6715,Z1133,Z1133⟩,⟨(R u101 Z2316 101),Z7304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u91 Z557 91),Z5397,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z6837,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u104 Z2476 104),Z7554,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3647⟩,⟨⟨Z752,Z5818,Z752,Z752⟩,⟨(R u27 Z1572 27),Z6979,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2824,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z934,Z6114,Z934,Z934⟩,⟨(R u37 Z1969 37),Z7160,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4878 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5316,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1177 85),Z6737,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2367,Z7386,Z2367,Z2367⟩,Z3355⟩,⟨⟨Z643,Z5441,Z643,Z643⟩,⟨(R u91 Z1424 91),(R (R Z6884 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u98 Z2587 98),Z7685,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3752⟩,⟨⟨Z775,Z5956,Z775,Z775⟩,⟨Z1634,Z7028,Z1634,Z1634⟩,(R u120 (R u104 Z2888 104) 120),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u52 Z1005 52),(R (R Z6200 u10 10) u74 74),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 Z2042 104),(R (R Z7186 u10 10) u74 74),(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R u121 Z3150 121),(R Z4911 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4959,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1083 85),Z6358,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2207,(R (R Z7232 u10 10) u74 74),Z2207,Z2207⟩,Z3210⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5356,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u120 Z1245 120),Z6767,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2409,Z7441,Z2409,Z2409⟩,Z3463⟩,⟨⟨Z681,Z5596,Z681,Z681⟩,⟨Z1504,Z6918,Z1504,Z1504⟩,(R u37 Z2706 37),Z3861⟩,⟨⟨(R Z824 u72 72),Z6023,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7059,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2940 121),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5029,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z6590,Z1115,Z1115⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7278 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3270⟩,⟨⟨(R u65 Z450 65),(R Z5377 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),Z6800,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2442 44),Z7501,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3570⟩,⟨⟨(R Z719 u74 74),(R Z5773 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1543,Z6945,Z1543,Z1543⟩,(R (R Z2779 u38 38) u56 56),Z4255⟩,⟨⟨Z909,Z6068,Z909,Z909⟩,⟨(R u98 Z1848 98),Z7093,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2979 121),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5154 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z6720,Z1137,Z1137⟩,⟨Z2325,Z7337,Z2325,Z2325⟩,(R u120 Z3305 120)⟩,⟨⟨(R u44 Z583 44),Z5402,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),Z6854,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2516 121),Z7560,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3663⟩,⟨⟨Z757,Z5835,Z757,Z757⟩,⟨(R u91 Z1590 91),Z6986,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2830 u56 56),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z6146,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),Z7166,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5322,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1186 85),Z6745,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2376 u102 102),Z7395,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3373⟩,⟨⟨Z648,(R Z5468 u36 36),Z648,Z648⟩,⟨(R u91 Z1428 91),Z6895,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2632,Z7784,Z2632,Z2632⟩,Z3757⟩,⟨⟨Z780,(R (R Z5964 u10 10) u74 74),Z780,Z780⟩,⟨Z1648,Z7035,Z1648,Z1648⟩,(R u120 (R u104 Z2899 104) 120),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z6226 u10 10) u74 74),Z1018,Z1018⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R (R Z7191 u10 10) u74 74),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,Z3174,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4984,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6390,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2220 u108 108),(R (R Z7237 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3234⟩,⟨⟨(R Z323 u8 8),Z5361,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6776,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2427,Z7458,Z2427,Z2427⟩,Z3489⟩,⟨⟨Z691,Z5725,Z691,Z691⟩,⟨Z1511,Z6926,Z1511,Z1511⟩,(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨⟨(R Z828 u72 72),(R (R Z6036 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1787 u36 36),Z7067,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2944 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5039,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1125 85),Z6654,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z2278 37),(R (R Z7284 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3277⟩,⟨⟨Z534,Z5382,Z534,Z534⟩,⟨(R u91 Z1378 91),Z6805,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2451,Z7509,Z2451,Z2451⟩,Z3603⟩,⟨⟨(R Z723 u74 74),(R Z5781 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1549,Z6953,Z1549,Z1549⟩,(R u120 Z2790 120),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z922,Z6090,Z922,Z922⟩,⟨(R u37 Z1883 37),Z7113,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5177,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z6728,Z1141,Z1141⟩,⟨(R Z2350 u38 38),Z7347,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5410,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z6872,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),Z7655,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3729⟩,⟨⟨Z764,Z5844,Z764,Z764⟩,⟨(R u91 Z1597 91),Z7004,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2834 120),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z6173 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7173 u10 10) u74 74),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z3132 121),(R (R Z4893 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5333,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,(R (R Z6749 u10 10) u74 74),Z1193,Z1193⟩,⟨(R Z2381 u102 102),Z7402,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3380⟩,⟨⟨Z660,Z5485,Z660,Z660⟩,⟨Z1447,(R (R Z6901 u10 10) u74 74),Z1447,Z1447⟩,⟨(R Z2645 u116 116),Z7794,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3810⟩,⟨⟨Z787,Z5982,Z787,Z787⟩,⟨Z1654,(R (R Z7039 u10 10) u74 74),Z1654,Z1654⟩,(R u57 Z2915 57),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨Z1029,Z6238,Z1029,Z1029⟩,⟨(R u121 Z2102 121),(R (R Z7199 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3182,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5014 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z6460,Z1107,Z1107⟩,⟨(R u44 Z2227 44),(R (R Z7245 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3259⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5368,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6784,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2432,Z7476,Z2432,Z2432⟩,Z3539⟩,⟨⟨Z705,Z5744,Z705,Z705⟩,⟨Z1524,Z6932,Z1524,Z1524⟩,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6044,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1800,Z7073,Z1800,Z1800⟩,(R u57 Z2955 57),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5063 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1129 85),Z6706,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2307 101),(R (R Z7291 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z548 91),Z5391,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z6826,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2469 104),Z7536,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3620⟩,⟨⟨Z733,Z5791,Z733,Z733⟩,⟨(R u27 Z1560 27),Z6958,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2806,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z930,Z6100,Z930,Z930⟩,⟨(R u101 Z1896 101),Z7140,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4868 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5230,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,Z6732,Z1158,Z1158⟩,⟨(R Z2355 u38 38),Z7367,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3339⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5417,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z6877,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2573 98),Z7675,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3746⟩,⟨⟨Z771,Z5852,Z771,Z771⟩,⟨Z1621,Z7022,Z1621,Z1621⟩,(R u120 Z2841 120),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z6186 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),(R (R Z7179 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3142 121),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5341,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6755 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2389,Z7409,Z2389,Z2389⟩,Z3386⟩,⟨⟨(R Z669 u69 69),Z5496,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z6906 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u52 Z2656 52),Z7840,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3817⟩,⟨⟨(R Z802 u8 8),Z5996,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7047 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2932 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),Z6304,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2117,(R (R Z7206 u10 10) u74 74),Z2117,Z2117⟩,Z3196,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4956 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1070 85),Z6346,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7214 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3206⟩,⟨⟨Z290,Z5350,Z290,Z290⟩,⟨(R u120 Z1236 120),(R (R Z6763 u10 10) u74 74),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2404,Z7431,Z2404,Z2404⟩,Z3443⟩,⟨⟨Z675,(R Z5546 u36 36),Z675,Z675⟩,⟨Z1500,(R (R Z6915 u10 10) u74 74),Z1500,Z1500⟩,(R (R u52 (R Z2673 u36 36) 52) u56 56),Z3824⟩,⟨⟨Z810,Z6020,Z810,Z810⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7054,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u121 Z2937 121),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5021,Z35,Z35⟩,⟨Z1112,Z6526,Z1112,Z1112⟩,⟨(R u44 Z2236 44),(R (R Z7262 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3265⟩,⟨⟨(R u1 Z417 1),(R Z5374 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1351,Z6794,Z1351,Z1351⟩,⟨Z2438,Z7486,Z2438,Z2438⟩,Z3551⟩,⟨⟨Z713,(R Z5769 u36 36),Z713,Z713⟩,⟨Z1534,Z6941,Z1534,Z1534⟩,(R (R Z2776 u38 38) u56 56),(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z901,Z6056,Z901,Z901⟩,⟨(R Z1815 u97 97),Z7089,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2976 121),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5141,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,Z6716,Z1134,Z1134⟩,⟨(R u101 Z2317 101),Z7308,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u91 Z558 91),Z5398,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z6850,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2477,Z7555,Z2477,Z2477⟩,Z3649⟩,⟨⟨Z753,Z5820,Z753,Z753⟩,⟨(R u91 Z1580 91),Z6980,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2826,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z935,Z6122,Z935,Z935⟩,⟨(R u37 Z1970 37),Z7162,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3100 u116 116),(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R Z5317 u36 36),Z175,Z175⟩,⟨(R u85 Z1178 85),Z6739,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2368,Z7387,Z2368,Z2368⟩,Z3357⟩,⟨⟨Z644,Z5443,Z644,Z644⟩,⟨(R u91 Z1425 91),Z6887,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2589 u116 116),Z7699,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3753⟩,⟨⟨Z776,Z5958,Z776,Z776⟩,⟨Z1640,Z7029,Z1640,Z1640⟩,(R u120 Z2889 120),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R (R Z6216 u10 10) u74 74),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z7187 u10 10) u74 74),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,Z3158,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4963,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6366,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2209,(R (R Z7233 u10 10) u74 74),Z2209,Z2209⟩,Z3211⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5357,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1248 u72 72),Z6770,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2412,Z7442,Z2412,Z2412⟩,Z3469⟩,⟨⟨Z685,Z5606,Z685,Z685⟩,⟨Z1505,Z6920,Z1505,Z1505⟩,(R u37 Z2708 37),Z3866⟩,⟨⟨(R Z825 u72 72),Z6026,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,Z7063,Z1765,Z1765⟩,(R u121 Z2941 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5033,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z6594,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7280 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3271⟩,⟨⟨(R Z455 u74 74),(R Z5379 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),Z6801,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2445,Z7503,Z2445,Z2445⟩,Z3575⟩,⟨⟨(R Z720 u74 74),(R Z5774 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1546,Z6947,Z1546,Z1546⟩,(R u120 Z2780 120),(R Z4275 u36 36)⟩,⟨⟨Z913,Z6078,Z913,Z913⟩,⟨(R u104 Z1851 104),Z7094,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2980 121),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z6722,Z1138,Z1138⟩,⟨Z2329,Z7338,Z2329,Z2329⟩,Z3306⟩,⟨⟨(R u44 Z585 44),Z5406,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1392 91),Z6855,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2519 121),Z7564,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3665⟩,⟨⟨Z758,Z5836,Z758,Z758⟩,⟨(R u91 Z1591 91),Z6989,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2831 u56 56),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6158,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),Z7170,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5324,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1187 85),Z6746,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2377 u102 102),Z7396,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3375⟩,⟨⟨Z654,Z5473,Z654,Z654⟩,⟨(R u91 Z1429 91),Z6896,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2641 u116 116),Z7785,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3794⟩,⟨⟨Z781,Z5970,Z781,Z781⟩,⟨Z1649,Z7036,Z1649,Z1649⟩,(R u120 (R u104 Z2901 104) 120),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6228 u10 10) u74 74),Z1021,Z1021⟩,⟨(R u121 Z2093 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3178,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4988,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6394,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2221 u108 108),(R (R Z7239 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3240⟩,⟨⟨(R Z324 u8 8),Z5365,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6778,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2429,Z7459,Z2429,Z2429⟩,Z3491⟩,⟨⟨Z699,Z5735,Z699,Z699⟩,⟨Z1513,Z6927,Z1513,Z1513⟩,(R u101 Z2738 101),Z3880⟩,⟨⟨(R Z829 u72 72),Z6038,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1788 u36 36),Z7068,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2945 121),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5040,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1126 85),Z6666,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z2285 37),(R (R Z7285 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3280⟩,⟨⟨(R u91 Z541 91),Z5383,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z6820,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2454 44),Z7510,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3613⟩,⟨⟨Z724,(R Z5786 u36 36),Z724,Z724⟩,⟨Z1550,Z6954,Z1550,Z1550⟩,(R u120 Z2792 120),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z924,Z6094,Z924,Z924⟩,⟨(R u37 Z1885 37),Z7119,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z139,Z5190,Z139,Z139⟩,⟨Z1147,Z6729,Z1147,Z1147⟩,⟨(R Z2351 u38 38),Z7351,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3313⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5411,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6873,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2537 u97 97),Z7657,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3742⟩,⟨⟨Z765,Z5845,Z765,Z765⟩,⟨(R u91 Z1598 91),Z7006,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2836 120),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z6174 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7174 u10 10) u74 74),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3136 121),(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5337,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1199,(R (R Z6750 u10 10) u74 74),Z1199,Z1199⟩,⟨Z2382,Z7405,Z2382,Z2382⟩,Z3382⟩,⟨⟨(R Z665 u69 69),Z5489,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u21 21),(R (R Z6902 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2646,Z7796,Z2646,Z2646⟩,Z3811⟩,⟨⟨(R Z798 u8 8),Z5984,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1656,(R (R Z7041 u10 10) u74 74),Z1656,Z1656⟩,(R u57 Z2929 57),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z1032,Z6272,Z1032,Z1032⟩,⟨(R u121 Z2106 121),(R (R Z7200 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3184,(R Z4942 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5016 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z6482,Z1108,Z1108⟩,⟨(R u44 Z2229 44),(R (R Z7246 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3260⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5370,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1307,Z6787,Z1307,Z1307⟩,⟨Z2433,Z7477,Z2433,Z2433⟩,Z3545⟩,⟨⟨Z706,(R Z5761 u36 36),Z706,Z706⟩,⟨Z1526,Z6934,Z1526,Z1526⟩,(R u101 (R u85 Z2746 85) 101),Z3887⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6046,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1811,Z7076,Z1811,Z1811⟩,(R u57 Z2956 57),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5066,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1130 85),Z6710,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2310 101),(R (R Z7292 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z550 91),Z5392,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z6827,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2470 104),Z7537,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3642⟩,⟨⟨Z739,Z5793,Z739,Z739⟩,⟨(R u27 Z1565 27),Z6973,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2817,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z6103 u10 10) u74 74),Z931,Z931⟩,⟨(R u101 Z1901 101),Z7142,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3052,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5269 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),Z6733,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2356,Z7368,Z2356,Z2356⟩,Z3351⟩,⟨⟨Z619,(R Z5421 u36 36),Z619,Z619⟩,⟨(R u91 Z1421 91),Z6881,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z2577 98),Z7676,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3747⟩,⟨⟨Z772,Z5854,Z772,Z772⟩,⟨Z1622,Z7024,Z1622,Z1622⟩,Z2845,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z6188 u10 10) u74 74),Z989,Z989⟩,⟨(R u101 Z1998 101),(R (R Z7182 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3143 121),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5344,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6758 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2392,Z7410,Z2392,Z2392⟩,Z3388⟩,⟨⟨(R Z670 u69 69),Z5498,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1482 85),(R (R Z6908 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u52 Z2662 52),Z7841,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3818⟩,⟨⟨(R Z803 u8 8),Z6008,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 Z1752 98),(R (R Z7048 u10 10) u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2933 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),Z6306,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2118 44),(R (R Z7209 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3200,Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26676 ok26676)
