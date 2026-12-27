import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8560136011600552755226) (lf 57349)) (node (lf 11208532131) (lf 13423050780) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 1117002670294368300) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 1071964475467087940) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 110512261111943) (lf 3342687) (lf 8191147092427720228900) (lf 110512261111943)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (node (lf 127556839309448) (lf 1035951073020133472) (lf 127556839309448) (lf 127556839309448)) (node (lf 110621361574202983892762670) (lf 9445453616455050592264) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087519273092) (lf 16913031292) (lf 8560289157077627813956) (lf 954862087519273092)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 11879702697) (lf 11879702697)) (node (lf 778327) (lf 806234502648332300) (lf 778327) (lf 778327)) (node (lf 1040503) (lf 9445453618654073847820) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 963877535526600768) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 7895981169550786134046) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 1112479278651703328) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 6493992582353198022670) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597575) (lf 3408183) (lf 9445804907121590779930) (lf 1597575)) (node (lf 95119098552453) (lf 117658348077086) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567473) (lf 9150611975841031946284) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835915977) (lf 1112519965414375528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3211631) (lf 9445777891021384646692) (lf 1155085)) (node (lf 33538124849165) (lf 123159530176596) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 9371954913417183887446) (lf 1925339) (lf 1925339)) (node (lf 17248919785) (lf 140746616209416) (lf 17248919785) (lf 17248919785))) (node (node (lf 2214797321) (lf 1116999920173121560) (lf 9445795942803289505896) (lf 2214797321)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 1549304248956272724) (lf 1112518859728715788) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615675) (lf 130851279847436) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326799) (lf 136352864755832) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 900825489865179176) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490593) (lf 1112485875990003748) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249067201) (lf 8191147080333092323342) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122437) (lf 3260741) (lf 7231916398394055458848) (lf 1122437)) (node (lf 11745435815) (lf 138549740404776) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1135017068938100782) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 8559919828922833928200) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 122058944790596) (lf 81605370723245044522893318)) (node (lf 1062946280693858444) (lf 136354743648356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 9372081023002843512934) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 8707863076682223829000) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 1134992877333479452) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515687) (lf 8412553052910864777244) (lf 1515687) (lf 1515687)) (node (lf 8389353557) (lf 9530433550) (lf 8389353557) (lf 8389353557)) (node (lf 70926889492541) (lf 9445615748240659480588) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022470681) (lf 1144031962425442390) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 8265105207707556298792) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930430971973) (lf 13154803780) (lf 59930430971973) (lf 59930430971973)) (node (lf 3416479) (lf 8707908115977032499214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3178841) (lf 8781650066171335786528) (lf 319495)) (node (lf 57727112224777) (lf 116559910174766) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 9298185936127558189114) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726061) (lf 84671522357256) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147990675) (lf 12483387450) (lf 8707709976285125509168) (lf 12147990675)) (node (lf 1071961176731410598) (lf 9297933715856727310360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 1112511162878771208) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 6936669403027247153164) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 878307491996762156) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 806234503587856410) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 8191048001141289992206) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954585) (lf 1144052856904466556) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 6862999537914772619308) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 882803945067020336) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 8707601877799440515098) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3457321) (lf 8560172040397571784730) (lf 155655)) (node (lf 55528088969251) (lf 125354795368476) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 8412670155297269645356) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 1044957171353976926) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 756688309476966532) (lf 3408231) (lf 8560136017098110894116) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246157188972554) (lf 1117018065336205412) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16040911023) (lf 7231862342004387381256) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 8707908145663846449220) (lf 10671562903)) (node (lf 12953460909) (lf 7822176177757792567324) (lf 12953460909) (lf 12953460909)) (node (lf 135254360342678) (lf 9396215820) (lf 135254360342678) (lf 135254360342678)) (node (lf 2089207) (lf 7231862344203410636812) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 8264916056523206393896) (lf 105016045559963) (lf 105016045559963)) (node (lf 794719) (lf 1112485875721568288) (lf 794719) (lf 794719)) (node (lf 70926889590849) (lf 8707601871202370748430) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3391803) (lf 7231862355198526914592) (lf 1335443)) (node (lf 99517413499013) (lf 139648580960286) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 9298276000423524368428) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835899593) (lf 1112519965682810988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206988891270258698) (lf 3391859) (lf 107763951239216) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 139652204838996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1941709) (lf 9298185957018279116896) (lf 1941709) (lf 1941709)) (node (lf 17248919729) (lf 8707655911099364409352) (lf 17248919729) (lf 17248919729))) (node (node (lf 88520954929289) (lf 837755301926486044) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 9297933718055750565916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 1153057303689166860) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8560081960708442816524) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 9371810772940340330536) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181492323) (lf 1112496871106445348) (lf 7181492323) (lf 7181492323)) (node (lf 17249050849) (lf 7231970431693979353102) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 8781442900588476366880) (lf 11074117765)) (node (lf 15503515811) (lf 102266124582956) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9150611976940543574062) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846282987) (lf 5682236760618164142088) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 3211649) (lf 140750642741316) (lf 927837190347636870)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1112466082901360648) (lf 16040714383) (lf 16040714383)) (node (lf 2023603) (lf 8781695088973470040072) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 1116979578335592478) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466535) (lf 9298023790048298139676) (lf 1466535) (lf 1466535)) (node (lf 6510256157) (lf 882783600276701198) (lf 6510256157) (lf 6510256157)) (node (lf 139105067180221) (lf 9445732841830971326476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53330676293663) (lf 1117015865977405536) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 8486511172588747358248) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 15570108467) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211529) (lf 9445795893325266255886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3178845) (lf 8781713116566119088160) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 136351119769646) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676909) (lf 8191047997842755108872) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147990681) (lf 1638595) (lf 8781532981377116962864) (lf 12147990681)) (node (lf 1450033) (lf 1035937875659374616) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1112518859460280328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 8707556834106585333772) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813403) (lf 1035923581135798318) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 8486511165991677591580) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 846761396367941658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 9445426598155821203470) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454621) (lf 13423018008) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697964) (lf 9297969755648862617644) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074085041039229092) (lf 1062947930162167856) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326223) (lf 103364428267546) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 8560289133987883630618) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 139648446742556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9150548925446248644652) (lf 12819325087) (lf 12819325087)) (node (lf 1621361843598311464) (lf 1112519964743286878) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 900812294652502150) (lf 3342697) (lf 8707745998485074772004) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 14362935382) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925325) (lf 8265105231896812109908) (lf 1925325) (lf 1925325)) (node (lf 9372022478413690945710) (lf 9445471630853560107016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 9445795923012080205892) (lf 14429642899)) (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 1112492471449255948) (lf 5839167513) (lf 5839167513)) (node (lf 8658034793) (lf 8781388846397831544844) (lf 8658034793) (lf 8658034793))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 9297933724652820332584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 1112516662047604768) (lf 6510338081) (lf 6510338081)) (node (lf 14167680482238421270592) (lf 103363622961166) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1089541) (lf 3375425) (lf 96767761055776) (lf 1089541)) (node (lf 8412526040113757855906) (lf 105564391079976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 900825490267832366) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638012073) (lf 5682227753418909384712) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828891447050372) (lf 3252619) (lf 130853695766576) (lf 918828891447050372)) (node (lf 130304812916909) (lf 138552827412566) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 9372063005305799114848) (lf 15906480269) (lf 15906480269)) (node (lf 1908913) (lf 8707709954294892953608) (lf 1908913) (lf 1908913))) (node (node (lf 101715631349897) (lf 954870333855924252) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443220149) (lf 8264925057125391384604) (lf 16443220149) (lf 16443220149)) (node (lf 745499) (lf 806232303759261710) (lf 745499) (lf 745499)) (node (lf 17114816731) (lf 7231970430594467725324) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592719) (lf 1117009265149542484) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 1026930677478359080) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1071955128611618852) (lf 15369789603) (lf 15369789603)) (node (lf 17249018049) (lf 8560172033800502018062) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 8781496943784004911136) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 68726792429613) (lf 6936615357632695353352) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237139) (lf 13087473688) (lf 140752387571806) (lf 1237139)) (node (lf 61026184060943) (lf 900812294651707416) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679561) (lf 1112479277041090568) (lf 1679561) (lf 1679561)) (node (lf 1859795) (lf 9445804897225986129928) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 954855489308098600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 1026930676673052700) (lf 2023615) (lf 2023615)) (node (lf 1567305452923551772) (lf 1044913186862333966) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 9445872513900345131196) (lf 8781713105571002810380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 9371972902526925963304) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307497681093) (lf 15839158380) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326217) (lf 8560009910810986151962) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 103365099356196) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 13423247412) (lf 97318121824393) (lf 97318121824393)) (node (lf 179227241136206) (lf 9298185939426093072448) (lf 179227241136206) (lf 179227241136206)) (node (lf 1957999) (lf 9445426594857286320136) (lf 1957999) (lf 1957999))) (node (node (lf 14295670937) (lf 14362894422) (lf 8707908134668730171440) (lf 14295670937)) (node (lf 35737416605737) (lf 8265096191712208519192) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933445) (lf 1112519958971924488) (lf 5704933445) (lf 5704933445)) (node (lf 16980549861) (lf 87970325725196) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861595) (lf 109964250480692) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 8486529180390187106332) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 1112511164086730778) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 6936696425724523053070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671624773784) (lf 126454038577176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808193998979228) (lf 9297996777246626889772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041038983332) (lf 1112496872717058108) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440927) (lf 130852219371546) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 8781695098869074690074) (lf 1597573)) (node (lf 125905424130211) (lf 102265185058846) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 9150593961442522431532) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659625) (lf 1062977063395098728) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 221195) (lf 3260781) (lf 8707863092075386617892) (lf 221195)) (node (lf 59926672416805) (lf 16644636792) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925327) (lf 9150593983432754987092) (lf 1925327) (lf 1925327)) (node (lf 1958121) (lf 122054918258696) (lf 1958121) (lf 1958121))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 9445777922907221852254) (lf 7895918115861830975622)) (node (lf 1482931) (lf 6862963500321660567580) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 1112516660705427468) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 107761535320076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 123158725681248) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 8412499016312405999656) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 1153057305031344160) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002305) (lf 129751902421006) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 127554087092256) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 123156577386536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 1008916279371497518) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742819) (lf 6493884492663606050824) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 127555966140476) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 136354475212896) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 9298276031209849946212) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8707745983091911983112) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1008913529384468508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516135) (lf 7084387479601361141788) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 806234502782550030) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 8191237151226128269324) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104910) (lf 1026938375871692886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 1144024267790204968) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 11812134960) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560289127390813863950) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 8781532972581023940640) (lf 2617319431)) (node (lf 57727112241161) (lf 138550008840236) (lf 57727112241161) (lf 57727112241161)) (node (lf 178127595274309) (lf 1035937877941076026) (lf 178127595274309) (lf 178127595274309)) (node (lf 13429788191944845590572) (lf 8707502788712033533960) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 13087637548) (lf 130857722298476) (lf 14161240211)) (node (lf 131403519221903) (lf 900814493674995736) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 1112485874110955528) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 5903651734897633214476) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 1008913530189774888) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 8412670146501176623132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 1071955127135223822) (lf 1826911) (lf 1826911)) (node (lf 1153060609204256956) (lf 84671925010446) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 88521357631641) (lf 1135033563021803622) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9372062974519473537064) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132901) (lf 16577839214) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 6936714446720102334490) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188972293469052934) (lf 3244383) (lf 129753378816036) (lf 1188972293469052934)) (node (lf 128104984289445) (lf 13423296570) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012101) (lf 1035945575461994582) (lf 15638012101) (lf 15638012101)) (node (lf 13503584176538450182222) (lf 6936696422425988169736) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 954848893111255172) (lf 15436636262) (lf 8707746011679214305340) (lf 954848893111255172)) (node (lf 97318524526761) (lf 8486511163792654336024) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 1112473779751305228) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 8191075021639542636556) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638221) (lf 1135014320561684532) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 1071941381091909658) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 8707583856803861233678) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 92369446043676) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9371810775139363586092) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365787996386) (lf 1071960077420576828) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293473) (lf 8560081968405024210970) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 8707709964190497603610) (lf 90117)) (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 1135017068803883052) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 1112519962998456388) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 3375461) (lf 8707655926492527198244) (lf 92919001325701)) (node (lf 128104984289417) (lf 13423345728) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 1117015866312949856) (lf 745551) (lf 745551)) (node (lf 17114718443) (lf 90169080578056) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 17046790270) (lf 8707863109667572662340) (lf 2080579607)) (node (lf 12953460911) (lf 6346436651858344083484) (lf 12953460911) (lf 12953460911)) (node (lf 712727) (lf 1112479277309526028) (lf 712727) (lf 712727)) (node (lf 974951) (lf 90169349013516) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 1008911878976176192) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 10737836064) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 6936714440123032567822) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204363) (lf 3424567) (lf 90170691190816) (lf 1204363)) (node (lf 125905692598437) (lf 123155906297886) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 9298185928430976794668) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712016101) (lf 1153049059969204328) (lf 16712016101) (lf 16712016101))) (node (node (lf 24740957888517) (lf 3285391) (lf 9445795905419894161444) (lf 24740957888517)) (node (lf 59927477723173) (lf 126458065109076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794187) (lf 9150621006130030886998) (lf 1794187) (lf 1794187)) (node (lf 1941737) (lf 7231916385199915925512) (lf 1941737) (lf 1941737))) (node (node (lf 3825410057) (lf 1134990678310223896) (lf 9445804950002544263272) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 8412490002516081475612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054145634328) (lf 1071955127001006092) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8523833435) (lf 140746884644876) (lf 8523833435) (lf 8523833435))) (node (node (lf 122608365609119) (lf 136352865214584) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 8265006128515753967656) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821409) (lf 846775147242684452) (lf 17248821409) (lf 17248821409)) (node (lf 17249050873) (lf 8560081961807954444302) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 8191147090228696973344) (lf 11074084997)) (node (lf 11342766215) (lf 139649252048936) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1144024268192858158) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 8707493781512778776584) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938911367) (lf 3408255) (lf 127556503011396) (lf 96217938911367)) (node (lf 1062952877965025420) (lf 138553766936676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695887) (lf 135800021213210) (lf 1695887) (lf 1695887)) (node (lf 2056439) (lf 8781650052977196253192) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 864777999202385950) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 9150422815860589019164) (lf 1515671) (lf 1515671)) (node (lf 6107602973) (lf 846775145766289422) (lf 6107602973) (lf 6107602973)) (node (lf 8658067517) (lf 8560289126291302236172) (lf 8658067517) (lf 8658067517))) (node (node (lf 35736342749213) (lf 1026943873429831776) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187765) (lf 8486466136592473571368) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930430971941) (lf 16577495108) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 8781695092272004923406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 8707908125872637149216) (lf 9597689991)) (node (lf 31339370061833) (lf 123156980039726) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 9298194943326812946490) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639781) (lf 6493947543058389352456) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295474323) (lf 12886040640) (lf 8191237171017337569328) (lf 14295474323)) (node (lf 1071953480082833550) (lf 8265006119719660945432) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 1044933528968298504) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 7231817308207136849932) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830093) (lf 1135001673426501676) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 9150548916650155622428) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 10335182874) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 8559982882616152113166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454623) (lf 92369177608216) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 7084360466799689891884) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497435301) (lf 1112511165563125808) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244303) (lf 8781388854094412939290) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286727) (lf 3178801) (lf 8707745992987516633114) (lf 286727)) (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 8486457131592242069548) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 1112516666208354398) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900803497552822404) (lf 3539303) (lf 8707709969688055742500) (lf 900803497552822404)) (node (lf 8560081976655523119240) (lf 136352327729216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695949) (lf 1117019164847833190) (lf 1695949) (lf 1695949)) (node (lf 17114718415) (lf 8191093033839028895752) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 8781695121958818873412) (lf 10268893319)) (node (lf 12953460905) (lf 8264898035527627112476) (lf 12953460905) (lf 12953460905)) (node (lf 135254830145686) (lf 16577036300) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023655) (lf 8191093036038052151308) (lf 2023655) (lf 2023655))) (node (node (lf 52231030431759) (lf 1135012668542779456) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 8412490009113151242280) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 1112492472791433248) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 8781388847497343172622) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3522875) (lf 8191093047033168429088) (lf 1597587)) (node (lf 125906229502117) (lf 94569274638376) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 9372062976718496792620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899561) (lf 1153051258992459884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652997285959254020) (lf 3424627) (lf 122057602613296) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 123159664394326) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679501) (lf 9150621011627589025888) (lf 1679501) (lf 1679501)) (node (lf 1941681) (lf 8781442887394336833544) (lf 1941681) (lf 1941681))) (node (node (lf 10805780617) (lf 109961632899100) (lf 10805780617) (lf 10805780617)) (node (lf 12685090997) (lf 9371720694350722990108) (lf 12685090997) (lf 12685090997)) (node (lf 778331) (lf 693632411363393550) (lf 778331) (lf 778331)) (node (lf 16980599003) (lf 8707655913298387664908) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218076303) (lf 1008922877850550356) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 954873083440300072) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913024035) (lf 999897534573559844) (lf 6913024035) (lf 6913024035)) (node (lf 17249050817) (lf 8560136005003482988558) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7231970441589584003104) (lf 13221601413)) (node (lf 11745419399) (lf 105564659515436) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 9371972905825460846638) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126030764565946594) (lf 6051171642093026263048) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 927837191354310794) (lf 3277185) (lf 127558247841886) (lf 927837191354310794)) (node (lf 61026184060967) (lf 138555109113976) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695945) (lf 806222407751811080) (lf 1695945) (lf 1695945)) (node (lf 2056419) (lf 9445777875628221857800) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 1134993976845107230) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466519) (lf 9371810766343270563868) (lf 1466519) (lf 1466519)) (node (lf 8389402653) (lf 1112496869630050318) (lf 8389402653) (lf 8389402653)) (node (lf 141304224719037) (lf 8707908114877520871436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293661) (lf 1135030260728823904) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021045) (lf 9150593959243499175976) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 15570722920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 9445804900524521013262) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3195229) (lf 9445795903220870905888) (lf 11208351879)) (node (lf 97318121824421) (lf 138550143057966) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484269) (lf 8559982879317617229832) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295474329) (lf 14228217940) (lf 8560289146082511536176) (lf 14295474329)) (node (lf 26941189365801) (lf 1117002668952191000) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1071931485487259656) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8781343810401557757964) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223397517) (lf 1035935128356700206) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 9150593952646429409308) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424395685918) (lf 1112492472388780058) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358756543) (lf 6051252710184853962766) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454617) (lf 116558433779736) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 9371756731943835041836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8707908163813707907236) (lf 1112518862144634928) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 107762474844186) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8707863086577828479002) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 94568603549726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9298122878036193493036) (lf 17114325179) (lf 17114325179)) (node (lf 1621361843598295080) (lf 1153057309192093790) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 900812294652502148) (lf 3178861) (lf 8781532974780047196196) (lf 900812294652502148)) (node (lf 1417261) (lf 15034024032) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 8486466160781729382484) (lf 1679499) (lf 1679499)) (node (lf 17248936173) (lf 96766150443016) (lf 17248936173) (lf 17248936173))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 9445804930211334963268) (lf 10671546503)) (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 1112496869495832588) (lf 8120967255) (lf 8120967255)) (node (lf 113643749955258445950943288) (lf 9445471633052583362572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615255) (lf 116561655914580) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 9371720700947792756776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329633) (lf 1112518861070893088) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238152835136) (lf 107761669537806) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 872488965) (lf 3408193) (lf 103364830920736) (lf 872488965)) (node (lf 8412490009117514285188) (lf 13423149096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 8265006131814288850990) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835670185) (lf 5903588682303826657288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828892453707914) (lf 3375481) (lf 140749300564016) (lf 918828892453707914)) (node (lf 130304007577741) (lf 139652339056726) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 9150621013826612281444) (lf 778319) (lf 778319)) (node (lf 2105521) (lf 8781496930589865377800) (lf 2105521) (lf 2105521))) (node (node (lf 828750302635278472) (lf 963856091493089308) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16443154597) (lf 9150368772665060474908) (lf 16443154597) (lf 16443154597)) (node (lf 6376087579) (lf 720654013691068430) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8560136003903971360780) (lf 17114816699) (lf 17114816699))) (node (node (lf 7010483411371519295630) (lf 1117009268907638868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221912093) (lf 1035937876733116456) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 1153019921904435236) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 8707745986390446866446) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3162443) (lf 8191237162221244547104) (lf 1105927)) (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9298185932829023305780) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 7231763262812585050120) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1269907) (lf 10470121500) (lf 129757942218856) (lf 1269907)) (node (lf 61026049777679) (lf 7822176175558769311768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843405) (lf 12013600776) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 78074720927756) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 1035937875927810076) (lf 1368215) (lf 1368215)) (node (lf 1567320846489042972) (lf 1112516660839645198) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1153060609606975676) (lf 9445795892225754628108) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10625756967207516225564) (lf 1117018065000661092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 9298194933431208296488) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681061) (lf 16577822828) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 8707583863400931000346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 107763145932836) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 123157382692916) (lf 128104447402121) (lf 128104447402121)) (node (lf 179226167328774) (lf 9150620994035402981440) (lf 179226167328774) (lf 179226167328774)) (node (lf 61030076833839) (lf 6051252706886319079432) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147990661) (lf 15033524320) (lf 8781695110963702595632) (lf 12147990661)) (node (lf 1369121227842879528) (lf 9150539907251877609496) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 696389) (lf 1153019920025387016) (lf 696389) (lf 696389)) (node (lf 16980549845) (lf 6493974566855176880140) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 954870335466537012) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 9150611967044938924060) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1112516661644951578) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 7231844330904412749838) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079196) (lf 136349643374616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1564735) (lf 8412580083304722071596) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 999902477677985843) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 140747824168986) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 9445777885523826507802) (lf 1138823)) (node (lf 99517413499043) (lf 105563719991326) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 1112518865902731368) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155211) (lf 3309933) (lf 8781650068370359042084) (lf 1155211)) (node (lf 33538393350157) (lf 16913072252) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695883) (lf 9298194957620464107604) (lf 1695883) (lf 1695883)) (node (lf 2105583) (lf 127552476479496) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 8781713150650979549278) (lf 1253401)) (node (lf 1532083) (lf 7084324429206577840156) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 1062926485121556492) (lf 6510256153) (lf 6510256153)) (node (lf 1121531563521933496) (lf 122055186694156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357582479) (lf 125357748936804) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 9297969753449839362088) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838113) (lf 12013830180) (lf 8657838113) (lf 8657838113)) (node (lf 17249067257) (lf 130851414065166) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 129753110380576) (lf 4630618117)) (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 1026930677881012270) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255283307) (lf 6936606350433440595976) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 129754989428796) (lf 9961593097067773902854)) (node (lf 130304812884109) (lf 138553498501216) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 9372063007504822370404) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 8781532959386884407304) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 1035913685531148316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 900822190524940316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 738668412200583182) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 8560172032700990390284) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 1117010364661170262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 7896161319033439420456) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430972003) (lf 16577331248) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227907) (lf 8707863079980758712334) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3293515) (lf 9445615759235775758368) (lf 73735)) (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 178126521409540) (lf 1135017069743407162) (lf 178126521409540) (lf 178126521409540)) (node (lf 1639378441399468076) (lf 8781289765007005958152) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10537345171) (lf 11678081070) (lf 140753327095916) (lf 10537345171)) (node (lf 131403384938639) (lf 7822194189957278826520) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470404365078758055954) (lf 846775145363636232) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8389599349) (lf 6051225687487578062860) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 1116985075893731368) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 8486457122796149047324) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1152999578522771470) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 6493947546356924235790) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910173) (lf 1135043454868357240) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 9372080988917983051816) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644037) (lf 17181335680) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 7231862351899992031258) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 130852890460196) (lf 1188972293469052932)) (node (lf 101716168319113) (lf 123157785346106) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 1117010368754810966) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 8191075019440519381000) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954862087519273106) (lf 16644137080) (lf 8781532987974186729532) (lf 954862087519273106)) (node (lf 106114751783085) (lf 9150593950447406153752) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 720652909616037900) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 8560009903114404757516) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861581) (lf 1135009370007896122) (lf 12684861581) (lf 12684861581)) (node (lf 12416524441) (lf 9372062967922403770396) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 1153006175592538138) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 8781370833098833657870) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 954873083708735532) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394278) (lf 1112511166905303108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 8707655920994969059354) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8781496940485470027802) (lf 155653)) (node (lf 1017911383462019235) (lf 117658213859356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 1144024268058640428) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 1153029268759904324) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 110511187370117) (lf 3391845) (lf 8781442902787499622436) (lf 110511187370117)) (node (lf 128105521160329) (lf 117660629778496) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 1135030264822464608) (lf 876623) (lf 876623)) (node (lf 16040943791) (lf 6493992579054663139336) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563219) (lf 17047249022) (lf 8781650085962545086532) (lf 2080563219)) (node (lf 106114751766697) (lf 6862945485923151052828) (lf 106114751766697) (lf 106114751766697)) (node (lf 135254830145746) (lf 9395658764) (lf 135254830145746) (lf 135254830145746)) (node (lf 974935) (lf 6493992581253686394892) (lf 974935) (lf 974935))) (node (node (lf 52229017165839) (lf 1008913531800387648) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 9371720695450234617886) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371950412022486253726) (lf 12013797408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 7231862345302922264590) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335435) (lf 3522871) (lf 6493992592248802672672) (lf 1335435)) (node (lf 125906229469349) (lf 136350046027806) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 9371972904725949218860) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638241481) (lf 1153057309863182440) (lf 15638241481) (lf 15638241481))) (node (node (lf 1206980094170578948) (lf 3309935) (lf 9445804912619148918820) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 136353669906516) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226382986) (lf 9298194958719975735382) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906709681) (lf 8191147077034557440008) (lf 15906709681) (lf 15906709681))) (node (node (lf 10805780631) (lf 756690508633669660) (lf 9445804952201567518828) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 8486276978811053899804) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272664) (lf 1112519959240359948) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523833403) (lf 7231916387398939181068) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 138551888011388) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 9150449844055423057960) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 1112492473059868708) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224751841) (lf 8707655914397899292686) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8560081971703559094304) (lf 13221568645)) (node (lf 15503532199) (lf 95669054717996) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 9150593962542034059310) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 8781280757807751200776) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3441023) (lf 129755526299716) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 139653278580836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845519) (lf 135805524607027) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 9445732839631948070920) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 963857191004717086) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023609) (lf 8265006121918684200988) (lf 2023609) (lf 2023609)) (node (lf 8389353501) (lf 882783596854009870) (lf 8389353501) (lf 8389353501)) (node (lf 8389566573) (lf 8707863078881247084556) (lf 8389566573) (lf 8389566573))) (node (node (lf 35736342749209) (lf 1035951072684589152) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 9150548923247225389096) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731139018789) (lf 14899634270) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 9445777878926756741134) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3227993) (lf 8781695102167609573408) (lf 10134560903)) (node (lf 57727649128457) (lf 125356003328046) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 1117002671636545600) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127639725) (lf 6936669400828223897608) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670931) (lf 13087801408) (lf 8560172052492199690288) (lf 14295670931)) (node (lf 1071961176731410574) (lf 963880281621315608) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 1112516660436992008) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8191048000041778364428) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093911069) (lf 963877534318641198) (lf 4093911069) (lf 4093911069)) (node (lf 8120705081) (lf 9371909845535072895004) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 12013748250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457101795695841518534718) (lf 8707556835206096961550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106113677893785) (lf 94568200896536) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 8264952087519248678956) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705543946405) (lf 1044933531652653104) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260687) (lf 9445471640749164757018) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 8781532969282489057306) (lf 155659)) (node (lf 55528894308389) (lf 136349911810076) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 9150539918246993887276) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598311524) (lf 1062971569863491678) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 900812293645844612) (lf 3228009) (lf 8781496945983028166692) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 138551351017536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679555) (lf 1135043458961997944) (lf 1679555) (lf 1679555)) (node (lf 17114718383) (lf 8707601867903835865096) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 864774700667502616) (lf 9445777908613570691140) (lf 14429659287)) (node (lf 864788446912544936) (lf 8412471988117571960860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510272597) (lf 1112485874379390988) (lf 6510272597) (lf 6510272597)) (node (lf 2023639) (lf 8560027917512914272268) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 1135014321366990912) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844221082) (lf 8486276985408123666472) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338081) (lf 882803943993278496) (lf 6510338081) (lf 6510338081)) (node (lf 70926620958785) (lf 9445471634152094990350) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597603) (lf 3309885) (lf 8707601881097975398432) (lf 1597603)) (node (lf 125906229436549) (lf 95668786282536) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 9372080991117006307372) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016073) (lf 1153052358504087662) (lf 16712016073) (lf 16712016073))) (node (node (lf 774704907278172292) (lf 3473779) (lf 127555160834096) (lf 774704907278172292)) (node (lf 130304007577765) (lf 126458199326806) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 9298194964217533874272) (lf 15906480325) (lf 15906480325)) (node (lf 2105577) (lf 8191201120230085984264) (lf 2105577) (lf 2105577))) (node (node (lf 12416458905) (lf 109964250284060) (lf 12416458905) (lf 12416458905)) (node (lf 12416622757) (lf 900815593455075356) (lf 12416622757) (lf 12416622757)) (node (lf 745555) (lf 693632415926796302) (lf 745555) (lf 745555)) (node (lf 16980598971) (lf 8781442889593360089100) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592731) (lf 1026937276360065108) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977645) (lf 963880282695057448) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 1062947929356861476) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 8781496933888400261134) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1351813) (lf 3260743) (lf 8560136014899087638560) (lf 1351813)) (node (lf 15503581351) (lf 13423181868) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 7084387492795500675124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3309953) (lf 129757271130206) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 139654620758136) (lf 34637904994319) (lf 34637904994319)) (node (lf 1843407) (lf 1112467182413004808) (lf 1843407) (lf 1843407)) (node (lf 2056403) (lf 8781713103371979554824) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 1144001176099864606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564839) (lf 963880281889751068) (lf 1564839) (lf 1564839)) (node (lf 8389304349) (lf 1044913185855266830) (lf 8389304349) (lf 8389304349)) (node (lf 139104664527037) (lf 8781695091172493295628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293657) (lf 1135030264486920288) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 9298167911833444024360) (lf 103916399599773) (lf 103916399599773)) (node (lf 107598678058756990325784612) (lf 15570231400) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260681) (lf 87971265249306) (lf 3260681) (lf 3260681)))) (node (node (node (lf 747680011046158471) (lf 3244381) (lf 9445804910420125663264) (lf 747680011046158471)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 8412724209487914467392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590605) (lf 8707556831907562078216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147957893) (lf 14228676692) (lf 8707863098672456384560) (lf 12147957893)) (node (lf 35737416622125) (lf 1135017067461705752) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 1071955126732570632) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 9445426597056309575692) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638235) (lf 1116988374428614702) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1112496870435356698) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 87970459942926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 864779649745649816) (lf 117657945423896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 7084387488397454164012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003056068993060733092) (lf 1071955129416925232) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 127553684439066) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 8781650062872800903194) (lf 1204357)) (node (lf 95119098552483) (lf 95668115193886) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 9371909854331165917228) (lf 12819226783) (lf 12819226783)) (node (lf 15638257893) (lf 1062977062656868403) (lf 15638257893) (lf 15638257893))) (node (node (lf 106507) (lf 3195245) (lf 9445615761434799013924) (lf 106507)) (node (lf 33538393350181) (lf 15302459492) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695939) (lf 9150548947436481200212) (lf 1695939) (lf 1695939)) (node (lf 1958125) (lf 103363220307976) (lf 1958125) (lf 1958125))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 8707908159957497610334) (lf 14429708439)) (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 6510272537) (lf 1112511163147206668) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 96766418878476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357615247) (lf 117661167542358) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 6641611585233067819048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1056865) (lf 1153009474127421472) (lf 1056865) (lf 1056865)) (node (lf 14167680481138641207360) (lf 122055320911886) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 107762877497376) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 116559507521576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 8412580084404233699374) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 107764756545596) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 125359358771296) (lf 103915460010125) (lf 103915460010125)) (node (lf 909391) (lf 9298194966416557129828) (lf 909391) (lf 909391)) (node (lf 1153052362330144944) (lf 8191237149027105013768) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 32437673631771) (lf 963877533110681628) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 6862999529118679597084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 1112477078420455438) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 8707709956493916209164) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 1008923973604081750) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 1117002670025932840) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 11811577904) (lf 15772442787) (lf 15772442787)) (node (lf 17248821441) (lf 8781532962685419290638) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 8560172043696106668064) (lf 1006706695)) (node (lf 22542605918217) (lf 125355869110316) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 1639370194860933164) (lf 8190993954647226564616) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1728659) (lf 13087506460) (lf 130857453863016) (lf 1728659)) (node (lf 97318524477583) (lf 7895963151853741735960) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843401) (lf 16577003528) (lf 1843401) (lf 1843401)) (node (lf 1728691) (lf 7231763265011608305676) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 963877533915988008) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 1117002669220626460) (lf 2023591) (lf 2023591)) (node (lf 1567320846086340636) (lf 1062947927880466446) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1153060609606910140) (lf 9445804899425009385484) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10625756967207516225560) (lf 1135032463510175844) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 9371981909726180720680) (lf 106115557138589) (lf 106115557138589)) (node (lf 125909316706469) (lf 15972810803) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195149) (lf 90170288537626) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 122056797306916) (lf 1188972292462395396)) (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (node (lf 179227241070598) (lf 9298276011418640646208) (lf 179227241070598) (lf 179227241070598)) (node (lf 69826438324271) (lf 87970057289736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295670941) (lf 15033983072) (lf 8781713125362212110384) (lf 14295670941)) (node (lf 1369129474381430828) (lf 8265105198911463276568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 958549) (lf 1153057303420731400) (lf 958549) (lf 958549)) (node (lf 16980549813) (lf 6936696424625011425292) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813389) (lf 963877534721294388) (lf 10805813389) (lf 10805813389)) (node (lf 12953526441) (lf 9298185919634883772444) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 1062934181702950938) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 8191075022739054264334) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453079192) (lf 138548666662936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592315) (lf 9150449846254446313516) (lf 4362592315) (lf 4362592315)) (node (lf 7449944167) (lf 1044938479656304700) (lf 7449944167) (lf 7449944167)) (node (lf 3211553) (lf 7231916395095520575514) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 8781713113267584204826) (lf 1204359)) (node (lf 125905692565667) (lf 13423067166) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 9371954890327439704108) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638257865) (lf 1071984266676387944) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171595) (lf 3342701) (lf 9445732855025110859812) (lf 1171595)) (node (lf 59927477755949) (lf 17047289982) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 8486511197877514797142) (lf 1794243) (lf 1794243)) (node (lf 17248936113) (lf 129751499767816) (lf 17248936113) (lf 17248936113))) (node (node (lf 18143619768329) (lf 1035935126880305176) (lf 9445795937305731367006) (lf 18143619768329)) (node (lf 1466531) (lf 900814493943431196) (lf 1466531) (lf 1466531)) (node (lf 8120868889) (lf 1062947927746248716) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315186360) (lf 127552744914956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326807) (lf 126457260105830) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 900822191330246696) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821471) (lf 16577232932) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 140747018862606) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 130852622024736) (lf 4630814725)) (node (lf 6912548903) (lf 126455112319016) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 1035937877135769646) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 7231754255613330292744) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 130854501072956) (lf 9961593105863866925062)) (node (lf 846773498580074636) (lf 139653010145376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731087) (lf 9372081021903331885156) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 9445615746041636225032) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515699) (lf 7822257242551085383708) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9529876494) (lf 16846119067) (lf 16846119067)) (node (lf 8389615725) (lf 8707745985290935238668) (lf 8389615725) (lf 8389615725))) (node (node (lf 8191210140077751713934) (lf 1117010368419266646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570745373) (lf 8265096200508301541416) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162520133) (lf 12616958003) (lf 59930162520133) (lf 59930162520133)) (node (lf 3252619) (lf 8781650056275731136526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 122887) (lf 3342667) (lf 8560289137286418513952) (lf 122887)) (node (lf 57727649128485) (lf 105564793733166) (lf 57727649128485) (lf 57727649128485)) (node (lf 178127595151364) (lf 8486511182484352008250) (lf 178127595151364) (lf 178127595151364)) (node (lf 15906726117) (lf 9445372551661757775880) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147957907) (lf 13087653934) (lf 140753461313646) (lf 12147957907)) (node (lf 131404458745999) (lf 7895981166252251250712) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 882803942382665736) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 84671790792716) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378253) (lf 1135014319756378152) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 9150539909450900865052) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 1153019920428040206) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 6936669404126758780942) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472861) (lf 900815594528817196) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474179749) (lf 17181892736) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 8191093043734633545754) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001325703) (lf 3293535) (lf 140748495257636) (lf 92919001325703)) (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 1144031966519083094) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538449985582) (lf 8560009900915381501960) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 954862087250788484) (lf 16644595832) (lf 8560289152679581302844) (lf 954862087250788484)) (node (lf 11879702701) (lf 7895918118056491204636) (lf 11879702701) (lf 11879702701)) (node (lf 134154714497220) (lf 720652914179440652) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023543) (lf 8707583855704349605900) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413228684) (lf 109964250579008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622825) (lf 9372080982320913285148) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 1153057304628690970) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 9445453619753585475598) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6644080675) (lf 95667980976156) (lf 6644080675) (lf 6644080675)) (node (lf 4228341807) (lf 963880282963492908) (lf 4228341807) (lf 4228341807)) (node (lf 1108013067185963174) (lf 1044942877702815812) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391779) (lf 8781442897289941483546) (lf 3391779) (lf 3391779)))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 8191237158922709663770) (lf 90119)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 1153057307447263300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 110512261243017) (lf 3457381) (lf 7231970443788607258660) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 1035953272043389028) (lf 876635) (lf 876635)) (node (lf 17114718439) (lf 6936714436824497684488) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 711652313336627224) (lf 9445732872617296904260) (lf 10268893331)) (node (lf 11879686313) (lf 900812294920142876) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951382) (lf 12013633548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040055) (lf 6936714439023520940044) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915351) (lf 1026927930309902400) (lf 52228882915351) (lf 52228882915351)) (node (lf 11585104751532957909018) (lf 900814494748737576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 16577200160) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 8191093037137563779086) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597579) (lf 3359035) (lf 6936714450018637217824) (lf 1597579)) (node (lf 125905424130181) (lf 138549069316126) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862469153) (lf 9150620983040286703660) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638241449) (lf 1071986465699643500) (lf 15638241449) (lf 15638241449))) (node (node (lf 1206988890263601156) (lf 3482023) (lf 103365904662576) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 138552693194836) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679557) (lf 9150612004428334268512) (lf 1679557) (lf 1679557)) (node (lf 2105581) (lf 8560081958509419560968) (lf 2105581) (lf 2105581))) (node (node (lf 10268893321) (lf 774704907143184412) (lf 10268893321) (lf 10268893321)) (node (lf 11363716797751741530148) (lf 9150359765465805717532) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248956256280) (lf 1153019920293822476) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114833147) (lf 8191147079233580695564) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076311) (lf 138551888470140) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064438813) (lf 9298023796645367906344) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 882803944261713956) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 8781442890692871716878) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1155205) (lf 3162439) (lf 8707655924293503942688) (lf 1155205)) (node (lf 11745419427) (lf 98967589650476) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 8486529190285791756334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 9445363544462503018504) (lf 16040943843) (lf 16040943843))) (node (node (lf 927828394254614662) (lf 3539327) (lf 130855037943876) (lf 927828394254614662)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972559) (lf 806221308240166920) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8707908112678497615880) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 1008893187278503966) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564851) (lf 9150449837458353291292) (lf 1564851) (lf 1564851)) (node (lf 8389402709) (lf 882803942785318926) (lf 8389402709) (lf 8389402709)) (node (lf 8389500989) (lf 8781650055176219508748) (lf 8389500989) (lf 8389500989))) (node (node (lf 53328528793625) (lf 1117015862219309152) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 8412724196293774934056) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918501) (lf 16577708126) (lf 64328745918501) (lf 64328745918501)) (node (lf 3178761) (lf 8781713106670514438158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 9445777888822361391136) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 126455514972206) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8412670172896167502018) (lf 1135017070146060352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980484325) (lf 7231817306008113594376) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537345157) (lf 1638539) (lf 8707746005082144538672) (lf 10537345157)) (node (lf 8781505959783715618958) (lf 1008916277895102488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 1062947927477813256) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 8559982881516640485388) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878285) (lf 1008913530592428078) (lf 4093878285) (lf 4093878285)) (node (lf 3825541145) (lf 8412724189696705167388) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186910) (lf 1112485875318915098) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304358985951) (lf 8781343811501069385742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863938201) (lf 95667712540696) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 9150395803058917769260) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229124) (lf 1112516663121346608) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293455) (lf 96767358402586) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 9518673074317735018500) (lf 3244337) (lf 9445615755937240875034) (lf 9518673074317735018500)) (node (lf 55528894341157) (lf 138548935098396) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 1621353597059760168) (lf 1112518865231642718) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 8191237164420267802660) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 139650862661696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794253) (lf 1144052857240010876) (lf 1794253) (lf 1794253)) (node (lf 140203773485231) (lf 8781388844198808289288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 109964250251288) (lf 8781713136357328388164) (lf 10671546515)) (node (lf 1466419) (lf 8486258964412544385052) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 846775145632071692) (lf 8120885333) (lf 8120885333)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 1144019867797536832) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004373065261234) (lf 9150359772062875484200) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 1044933530578911264) (lf 8657838175) (lf 8657838175)) (node (lf 14167680482238421467232) (lf 96766553096206) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9445471644047699640352) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 900818893197967406) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016041) (lf 1153057310265835630) (lf 16712016041) (lf 16712016041))) (node (node (lf 918820095354028164) (lf 3539315) (lf 129754184122416) (lf 918820095354028164)) (node (lf 103915728511117) (lf 136353804124246) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 9298276029010826690656) (lf 13758931085) (lf 13758931085)) (node (lf 17248886961) (lf 8560136001704948105224) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416393353) (lf 954848892238331932) (lf 12416393353) (lf 12416393353)) (node (lf 12685058213) (lf 7822203199355556839452) (lf 12685058213) (lf 12685058213)) (node (lf 1007707) (lf 720654009127665678) (lf 1007707) (lf 1007707)) (node (lf 17114816747) (lf 9445525676248111906828) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218043535) (lf 1035944475614822484) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977629) (lf 1008916278968844328) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 1112518861339328548) (lf 15772459235) (lf 15772459235)) (node (lf 17249018081) (lf 8191237152325639897102) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1613957) (lf 3293511) (lf 8707709967489032486944) (lf 1613957)) (node (lf 15503515783) (lf 116559775957036) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 9297996781644673400884) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792478765) (lf 6493893499862860808200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 10201686040) (lf 130856782774366) (lf 1204243)) (node (lf 61027123601455) (lf 139654889193596) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101173961) (lf 806234502379896840) (lf 15101173961) (lf 15101173961)) (node (lf 2056371) (lf 9445795890026731372552) (lf 2056371) (lf 2056371))) (node (node (lf 8043618171440365453450) (lf 109964250382376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564823) (lf 1008916278163537948) (lf 1564823) (lf 1564823)) (node (lf 1567320846489043028) (lf 1044933529370951694) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1153060609606975724) (lf 9445777877827245113356) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625612834976808796184) (lf 1144037459983581280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 9371954888128416448552) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474425541) (lf 16577790056) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293449) (lf 6936696432321592819738) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3277149) (lf 96768029491236) (lf 1122313)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 8781343808202534502408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295441541) (lf 14362435670) (lf 8781650074967428808752) (lf 14295441541)) (node (lf 35737416622121) (lf 7896161310237346398232) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 1071931486091722760) (lf 5704933445) (lf 5704933445)) (node (lf 16712114357) (lf 6051252709085342334988) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537361549) (lf 1116999921649516590) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 999883785980239898) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106334) (lf 6493974567954688507918) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008894837821505688) (lf 123155503644696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298010295745849426076) (lf 9150422824656682041388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074083391570215076) (lf 1112519961656279088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 129752707727386) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8707908122574102265882) (lf 1335429)) (node (lf 99517145063587) (lf 98966650126366) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 8412724198492798189612) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659657) (lf 1062977067421630568) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 122891) (lf 3244397) (lf 8560289139485441769508) (lf 122891)) (node (lf 26941055082509) (lf 15436677222) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794255) (lf 8486511196778003169364) (lf 1794255) (lf 1794255)) (node (lf 16040960177) (lf 107761266884616) (lf 16040960177) (lf 16040960177))) (node (node (lf 14429642887) (lf 1008889888743620632) (lf 8781695136252470034526) (lf 14429642887)) (node (lf 417811) (lf 6641602571436743295004) (lf 417811) (lf 417811)) (node (lf 8120885273) (lf 1044933529236733964) (lf 8120885273) (lf 8120885273)) (node (lf 9445854497302812360888) (lf 103363488743436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282395) (lf 123158725222496) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 794657) (lf 1153009474127978528) (lf 794657) (lf 794657)) (node (lf 17249067261) (lf 127552879132686) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 122056528871456) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 117659019165736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 9298023799943902789678) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3449251) (lf 122058407919676) (lf 1171471)) (node (lf 130304812884133) (lf 126458870415456) (lf 130304812884133) (lf 130304812884133)) (node (lf 647183) (lf 9371981942711529554020) (lf 647183) (lf 647183)) (node (lf 111830139851395718072385586) (lf 8560172030501967134728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859659795) (lf 1008892087766876188) (lf 50029859659795) (lf 50029859659795)) (node (lf 466983) (lf 7084360458003596869660) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 738668407637180430) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 8781496932788888633356) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104918) (lf 1008923977362178134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 1135017068535447592) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 12013928496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171569856) (lf 9445615749340171108366) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 8707745996286051516448) (lf 1543577607)) (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 963880283903017018) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517228) (lf 8559928836122088685576) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10403111059) (lf 10604339230) (lf 140753058660456) (lf 10403111059)) (node (lf 105015240155279) (lf 8264898033328603856920) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159128408264) (lf 806241099449761800) (lf 123159128408264) (lf 123159128408264)) (node (lf 9224480056518695862450) (lf 9445372553860781031436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 1008898684836642856) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 1135017067730141212) (lf 2023575) (lf 2023575)) (node (lf 1567320846488993820) (lf 1112518859862933518) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1139548161054703804) (lf 6051225688587089690638) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10625756967207516209176) (lf 1117019164512288870) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9298275998224501112872) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132933) (lf 15973376110) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 6493992588950267789338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 127554355527716) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 105565599039546) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387799558) (lf 1008923977697722454) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 69826438291503) (lf 6493974564656153624584) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 810733705035399300) (lf 15301959780) (lf 8560172059089269456956) (lf 810733705035399300)) (node (lf 1369129474381414440) (lf 9150548914451132366872) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852433477) (lf 806229005090111500) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 7231844329804901122060) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684894365) (lf 1008913530995081268) (lf 12684894365) (lf 12684894365)) (node (lf 12953526425) (lf 9150620974244193681436) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 1062934182441615386) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 8560009904213916385294) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453062808) (lf 86871887822876) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 1071960072789655603) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 8191147086930162090010) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 9445795899922336022554) (lf 1335431)) (node (lf 125906229436579) (lf 116558836432926) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 8486529189186280128556) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638257833) (lf 1071984262649856104) (lf 15638257833) (lf 15638257833))) (node (node (lf 1269899) (lf 3162479) (lf 8781695104366632828964) (lf 1269899)) (node (lf 59926672416781) (lf 117661971955796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 9150593984532266614870) (lf 1925315) (lf 1925315)) (node (lf 1958065) (lf 130851011411976) (lf 1958065) (lf 1958065))) (node (node (lf 1677910025) (lf 1116976279800709144) (lf 8781713156148537688168) (lf 1677910025)) (node (lf 1466515) (lf 7822194192156302082076) (lf 1466515) (lf 1466515)) (node (lf 8120967193) (lf 1062926485860220940) (lf 8120967193) (lf 8120967193)) (node (lf 8523849851) (lf 129751768203276) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 126457260564582) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 9297996775047603634216) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321377) (lf 806241101328810020) (lf 15101321377) (lf 15101321377)) (node (lf 17249067233) (lf 7231916388498450808846) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 140748226822176) (lf 9463472261)) (node (lf 11342766243) (lf 136350717116456) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 1117002670428586030) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 8190984947447971807240) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 140750105870396) (lf 9961593105864873598986)) (node (lf 1062952877965025444) (lf 126459138850916) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1827023) (lf 9298276032309361573990) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 8560289124092278980616) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 1116999920441557020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 8264979100320919928860) (lf 1564857) (lf 1564857)) (node (lf 1126021967331868826) (lf 12013649934) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067565) (lf 8781532961585907662860) (lf 8658067565) (lf 8658067565))) (node (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 9150539916047970631720) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162520101) (lf 12617932860) (lf 59930162520101) (lf 59930162520101)) (node (lf 3318163) (lf 9445732842930482954254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3162451) (lf 8707863089876363362336) (lf 188423)) (node (lf 31338833158153) (lf 13423198254) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459221260487139332) (lf 8486529196882861523002) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16980484331) (lf 6051225685288554807304) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295441555) (lf 12080734260) (lf 7231970450385677025328) (lf 14295441555)) (node (lf 855780697969049742) (lf 9150359763266782461976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 999897532694511624) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 6493947545257412608012) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878299) (lf 837764098019508268) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 1152999578523328526) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747998) (lf 7231817309306648477710) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677910169) (lf 1144050654123114616) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 8412499018511429255212) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079493) (lf 846775148047990832) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162383) (lf 8560027925209495666714) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 7231916400593078714404) (lf 110511187370119)) (node (lf 128104447385737) (lf 136351925076026) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 1026943873765376096) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538181550126) (lf 8707583853505326350344) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954862087519223940) (lf 16912572540) (lf 8707863105269526151228) (lf 954862087519223940)) (node (lf 106114751783081) (lf 8264852999531353325596) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1112477078286237708) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8781370831999322030092) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 963875882702389312) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 900812295054360606) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 806234503990509600) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 90169483231246) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10699552943005363372067) (lf 105563585773596) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228341791) (lf 1035937877001551916) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365787996326) (lf 1062957276212330564) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457315) (lf 7231970438291049119770) (lf 3457315) (lf 3457315)))))))
set_option maxRecDepth 524288 in
private def p37787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e44c181bf038e1cec251809f093602744e789130efe06d49108109036642cc2bd8351120d06e60df81c7013e027448687a10372244e3ce921b0946126c4a38581242d24360e38377037e113420692268f3b24340e3921b0e7606fc251809f093602743ce81b5244204240d983510ed6102c2bd89078f6e1ab48fa871a8f3b486c251849b0f3a16042c890aa8f3b1e7490d80270f42250a3ced21b0946126c90b858103921e8447141c7a43647dc3ce91c3038e1e84483890d8b3642ca483d21b11e51e768fb921b037e241c4868917136a244c4c192050f3a145c4e34913a436009c8fb490da3ee241c0df921b12fe244c013890d240a1e74289891e92ff47dc0e6859b0a3e145485989bb0f3a25fa483d21b0946126c2be8906a3ef486c0df84a3013e126c04e91f70af606d4483d217128a251c28a8906a3ef47dc90d81bf0946126c90792298b024862907c09f013a102c08a81b2a3ef486c39d81bf0946027c009849b004602740e381b5244215ec386811523ee1edc356871b0dda1bbc07e51f78e1a42cc90791f58d7e14220e3c1c7130647d448b41c7838e47dc48641c7839a071a913d21b037e128c24d90b3240a160490b89470efa253290cc1bf013e02740da9218a44b488c46948ef8a2e23ba911c09f013605640b18edea443027c04e921f86860cfc0d95205813e0274902521d918222fa90dc4d511cd486646b9217813e027490b8ff703023e8290bc09f013a060c0c28f5a9313477c4c452158e0e0df438b52138a66062409d5211869e1132907c719131d483657980a6a417027c04e810901d206cc46f84110816238489388e2a4131f8441ec8bb1079481e4238892a40b102c22683430365480e89987d2a40300ec8fd80a4a31718cc8c551ff89ba14228fec0a723f7116c579c7dd105e21122bcc84b11621f8a013c1bf013e009c01280130036126c04e91fb036a15e420c81b315e623cc0e688cea3f7235c0e488f2a3f3235c0e288ce903722dc40d48279182209a8fbc1c9120d47d60e281cd128d248e4e581cd124547b646991ed11ad206630f8818a3e71c2430f8687052147c647188fb0f06240a40cc2450bf91f063e08819064947be45a8324a3c31c1c3158716a3931c1c8e451438de2199c3a749df8d9a1d4a4c7c98f13bd201e133833b2286201a8c8c33b23221fc24c7d1e1131d0c961888324a3db070c47151c783d2027c04d91c6a3d710e43aa51e98cce1d52404c8a71011479e77881591db947963358754931f263c3c689cea3c71bc43a941c7838e250a8f0c7810f06260a45ad1cb1169477e8ef89cb0f12260a8efc7870f1a262a8eec109083206ca0dcc109081606ca0dac1b5069e06e28edc1d123b31f548ebc8bb0fe9475637886670bce1b2c3a751c38832470a41bc6f50ea51f0e3e18836a3a716b42f351c3813e027408a91c2a3a31c1c37783730e2d473e2d685fca39b20cc8e5c8bd1031207e39987728f8b1f1440f833a849b093434485fea3931ba438b51c787ba05f28e2c6cf06b1470e2bc81bca3831cb43a751bf86320cd28ded06f215e0a9478a51bb854e429a1fec3fd23731c841c2c3130709276e3c589da85cb1c9c3b842e385c60d3417251b7840209423acc31b071e1b0c1ac47558eb21aec3aa51b58e0e1bac57b51b38de21d5c8d8c6cb0bd146be18d838c92b71c1c8d749578de61d5a4a8c95712b614644a851818676450c41845f18e0e46022f5c70b049216cc2fd444f8bd61af42f8444b889e0cfc2254ba597522e8c3c08ba4a35f0df4376871aa35b1bdc2f351ab86f60a3a8d4c049225d469e099817582ea468a8d2c0eb2347026c02380aea34304cc0d18358a33f0ddc0ef8132887f10fc2188358911f210c30787bf8f7e223a8cec09b057212c402480b0a33745a48b69199912e20fe458883ea32f0d34223519586f21c728c9cbcb0e0e464a431c83d1176218a8c9cad723062f2a896c04b2259464645b8822a31f1c1c8c5518d8136012c25780b0a3170df438e49df93be271c3c28988a3130dd41bd81f48ae71c3434184a509c615cc3988507069e1dca8c3c6bb0d9a13f28c2c2ab01610a4612285fe85170a2c1a0829095ef0df438d4af38212041c2be84a3005d2bc65788af315ee143457d518386fe1c728c0c37f0e3545fe57a8bc5179614345df4af595ea2f042878bbc95eb144c28c8bba95e32bbc57a850f15e12bbe289851915dd45f604e80c8a2f7167c2c15179849a16b42fd51778dd61c528bac039052e45ce053917185e645be3ea88bb101944be04d912ea2db170401b845ca2d7029c3dec7d70f7a20fc22e51698b8219528b3c7d922cb228c43751638b9200f422e51618de21b5a8afc03504c201d28aec6410949456e421880390fe200a8acc05d22af0b4405e51558a7212928a9c7470cb1029e04a80a6a2a300f412d914f80b601d28a6c6e90e3102f604b80bca297007c00b9149850602328a3c08d01160dec144514586ee1132423c8b9108d450e460881ea28309dc046513f80ba02f289ec27f011944ee2fa8bfea2731f4c89bc8b90fbd44d60948358a26722e43f55131913621fc3ed512f895602c2400c8b11001039e26180c881b7036c073802e844f0864113802ea25b12bc235512b849a1802894c10d0a0d328e38187051945449e1ae83990851088610a8221005d) (ReplayFast.packedGroup 6 0x180638586008bf31c2c2fc45fb8e1617ea2ffc70b0bfd16de22a85b688cf1144233446f88a211ba236c45108d911ae228846a840b0c7410240c7813a031a073c09d01cd02c604d80b0815f026c05751298e1a44a2282c70d0a09141e38685068a171c3428540c9899203224afc6c912bd46d6261898a8c5718ac8da4ca38dfe328a896c451225921ee451887aa5771c4430952b986b204b419680f6a56f20f43e452b584f208ca17fc12b24b20a0413888eb05fe07b2959c501091211cc42a88bb10914ac616a8358914b21fc45252af8b9e176c36b52ad8eba19f217fc8eb013a10bc17f835900d2031294ec12b25394aae21e92a2a553013411952a780760a942e4916aa54b025c3e487e100e602ec08d817f03dd4a8e032806706b14a7694e80f8a54318dc33e4807929201cc1b38806a53f17d4306529d803a022294dc45d2332195294cc51100e54a5e03987d1905e1f42141c2a520e1024e14180918122004404952958e8e154a949c05b12914a46090859703ad09f602d9252847309f41ac42318472005c11840c9813a01ac16d80c8a51f137c29f528d834a0d62945c03b22d54a263aa8a8ca50f244c32c528582fa27ea142c28506b1209619d883910491fb645d87eca46b01e43fbd2350fed4a0e01480fca3af0dd4222486ba3ae21aa940c2c3047149fe22884a708d1498e04e85390356498a93ecfcf1dea05647704fcf82c605747e7527b853e3c5a93cc26500f149de3e487d591761f5293ac427150549ce111828aa4e3109c85f526f884e1cfc546526d853e42ea935d22d150d49a6228805108d5499e019924090df21bc4518840a4cb146c2aa526382960074063526182ce057c772525f8e620e3292ec7470cad496e0198265014e45bc17b494b8066252a5ebcbd7179a1e045ed525980c6495e0208088a4ab1f5445d87c924a704840394ed982ca059c0af8ed8a4a31d1c546524f8d3640fa926ca8f150e1e04545524b8b32154a1c8c31b0721492620f82f4902b20bc40a524783e607bc1bb8446a48b004491d524384f604bc044524184ca453a91fc12100e122a645486b6a47b007c119523b803e08ba409c7db0faa21fc45d88130fea0bd40e99239859205fc06552378b72195291ac8a30f9948ce01d85c122d548c60278451094e11ba917c5970aa148b626a8a82a4570994914c12100f1489e09081d08f970084252407b91621f2c03cc07b000201e2912c4f32401488e1a78444901f0bdc3e588b1101d486e228921aa33f04248cf52218fb245340eb521b809e11ba90cc24105c1485e41e87f4871f0c6c1c747eb8fd622e43f9520f807e02323fdc82f0ff547fe38691fea417192432386d6819702740655205883e074a8fcc235065a0d628fbc2c3163547d62ca854ea3e3010c098827b012547b6396838ea3bf115436b51dd86ee11128e3c58b0aa5470e2558174a31704ac04551758956468a3eec82f0fb945ce031917ca29b228c3fb5127917621aa4edc57f0a6a1426386850893971bcc3a84989813626224c7c1650aa5262e04e898980c6031a4c1c033014d25fe247848b0e1a1c242bd495f86921b4c2fd488f911e11724a5c0a50fa61f5445c88bb0fd61f2409d800900e9252601980748fdf228c3f74943808a023a494c25d22e9249e48380a692470aa4186491f8e8e0a9c0b38657226202a248bc6571227226c4384441886611041ac490d863e0c740174907a262195a481c25b042123fe019826522e523be43f881291d7066c0cf835891c744c432a489b90fe226a470c4af0169160e1bd81328aff160c24b857e91bf1264250857c8adb1cc4384879f0ada1dba341c68b0d06129240fc1110a0d1dce3848413103d0e363848772866b0c6c1e48335071a013410d80d3005d1e9618d87a491af01cc3efc7df11721f1a467c98923be276c4e348c182ba3bca45fc055112b029c42ec7d511761f2403947c390ba12223d2c41107191c6638387188f3b1c1c8c547998fae01d438ec8b10f951b7e38383790c5a1c722b8c71111f5126e383871c837306e449483a9124d06e61d583bd12bd009e0dc88ff244a009c0df83dd089615c401381bf0f32126c90c4571837223fc2b88027037e1eb490288d68ae3489490b8027037215c40df849b11fe0f743cc844a8ae3009c0dc91c711fd126e251849b0b02483c2bd40278372009c47f43658fc2072e45d8894804f009c0df8365244215c436f81bf013e027425181b5093615ec08a81b308220fcc2ac88f311c6240c47081cb039a1c0439288d3119e1d8c46387c324151b7e3bc8797131d15c60dc88ff0dbe0d9404f81bf013a06d42b89221004e1e7485987a511f623bc467479d8ef247c43cbc70722991b7e013890306ca06fc04f809d021206cc20888e10e4a1c040dc88ff07e60d440da85590dbe1d8c45f92231182234c418920a8dbf1de40e391f086cb009c1b288e3216606e4251849b0dbe485c2c289030f061c348fc88fb038e23fa36fc94d12961e0c4a48707038e47e21b2c0270946126c91488e323f21de40dc81bf013e026c46b91ed11fe0fe40be83d10f4a03ac074839711c223ec47588df06ca1b7c89381c9a39a0c92013c1b9037e027c04e80270f2e1e7c4c589cb0392248c8ee894a804f486c859859b004e260a0e3c37f229906e690d879d0372260c013879d2436)) (q (ReplayFast.packedGroup 6 0x4ed42c6913325e94f4625c87fea787018c9e193c8a563031c958917ca79f1ef405553cd82c622b29e5c2db05ba0d629e4c06325914f1e28881d0a78b06bc0d88358a787031c8be812f024e4ac620a92b0a783010c031914089cb1394284532b8b1a4caa9dfc0d3029d4ef69dc827ca5ef09f402d84b30a024bda9ddc4a5029e1cd41c753b98f921f5496253b7843e00ba9dac1830a6604ea9d9c06900d60d629d8c051091e14f429d92d908dd4b4e25a92d2a51b06a494653afa6d612929d6caef0b091fae298818102761fac0e853ab8a620604984813aa75304bc95153a7803e08d29d2d20b22a94e8e93b827ca74305fc05d539f830a16449cc939d83a24e6e8a687e4a73312ec0c280baa72f017425b818102aa44e605d913901494e5631b8654a2ab027c8aa539384c2453a9c8c12125954e3e01d85c1271b1ef4052538b8b16153a9c4c03f015d4e1e2588174a70b12c415c804901694e0e14b80a6a6ab1bbc9aa5381895a175c95e536da6da44fa9bfc50126dd4df62808c798bea31e29bdc04101154de61ba8288a6ef12ec0c480bea6eb03dc37d80f893170684263898aa6e7140497f936526dd4dc61b791bea5871324961536f896a17d4238516b80760a5c2e2916aa6db1f843ea80a6a6d7191432186d6a6d303dc07c86fb237d4d9e09592c8a6cb212c43653638f7e184a9b0c8ef05e54d7e2808472a6bb114425684a4a63f12d498f535b897646829acc04f08d54d3e256934ea6af4bbc3ef8070a6ab0dcc38c535381aa13a29a8c02904654d3e2f1926882034d1494940fb8202005407d534d852e096c4c1927712914d2e019826126424adc4a448898a761b5a442d277014d172e44488850b954d260ca92ea90af103c42b5347a68a499a8a8c29722a24d1693b8982a68713244c453418a022a4299fc06303b2067c0cd933d84e2022299dc7e10faa02a299cc2b323194cde02885e308dd4cd620987330eed221e2d685fa90ab172c4438854a66723ac06380cb00d20b5c1ac5331818e01a41ac46a58d4a17b2977c4bd25dd4cbe1328075256e116a996c531027d4cae2958550a26b04c489a52ff8a564bfa994c7dd01494c9e3e980a4a64b4c8c22d531f8b8a4c7a991c84710754c862e2845ca63f11742fa883b108e11d298ec565263721ec42653198c22082c306531790921f540525315908e1f1a989c037262320fc97042ab80920aac056530f907e116a986c10f022600ba985d13701754c263f787e501754c1e2578174a60b1cfc32d5303803a022a980c5c30c1d4bfe2c48550a2ab13148aa52fd88d24bee37b85e8a5f31cfc32b52f78f8e211c23952f590d21542979d2a301114bc6257804b015d4bbe02a9156a5db110c0fa52eb82d24b1a974c6cd0a1111de348857f0be613fc23b52e785ae0e3a972c52b0f854b8e01d92e189e6116a96fc53102794b7627c86d6918f1d941c2882b9056231a96dc4870aa546160b49184a5b317542f286d6825304a413852b9809a4ae296bc8a50cf54b5629887fea5a717d423a52d188ea4b3e33d92cd914a213a964c04325914b2e02a8072a59309dc04452c781a6052a955c42f25554b1601980a4a4af04ac92b52c385b245f2960c03b08b5498e28088b8a44b015405d5213853e260a900c125025a0d628f6c4c90195468602a80bca30b034c07c517b8b022bbe3998413071d2336168913e9153062445488cb801202ea45ec02901ed22ee31b82d10cf909c6138828106b122e602e8472916f01543e99137017907fe0ff8854916313fc23948078066201a345c109234115ce3458572915f0a7493d48ad812a4892455c095240122a604c9212914f12fc8bd48a38136461244fc51f15dd17de38185f6870f0c4c1c347138dfe1c4a3b1c7010ec51d7e380875e8ecb1c043b247618e021d8209cc099027104fe04c813e827b026409e413b813204ea05fc097017d0c8e1888322864f0c4419340b9812e02e2060c097018102ee04b80ba814b025405240a9812a02a2055c0950155215e18d91ec9073131c931482b907220aa417c8b710ad0cee45b833a900b20bc40247e9905e1fa2411c8bb104507fe45381fe910f229c443488d917a22a23ddc8bd0f75221645e8884905322f4414487f90fe2332416c87f105921d645188ca90cf228c433400f9162003a432c8b11119217e4588864909722c442544db9172136a3ffc8b90ffd1ee645c87b890b722e444f4859917221d235bc8af0d6d215e45586b690ab22b435b44db90be136a244c8590911214e42b848890472154244482190b612223ffc85309110cee411833a8ffb208419d41ff8ffe07fa3ddc7fd03fd003e3dd800e8f731ee400752bf82d602bc247814aa27f12dc04b913ea57b011423541c78e0e071a470c09b11c11b7e3d886de90331c2c40c481f89ca207a172c70905c947861be91e0849b1c2c12651cf8e16473a8c1c707230545de3839176a32b1c1c8ca4af78e0e2bda8bcc70b22f10a463858290829b027c0a64149813e05220a7c09f029d054604f8150818b027406240cd813a03323b7c7090edd0e5618d839487270c6c1c947778e121dda3b8c7090ee1052e04f814a89d3114c27440b3813602ca05ac09b016902b604d80ac8e371c1c38d47178e0e1c5a38ac7070e2911a622884688eeb1c243ba45fd8e1617f2895c70b2255) (q (ReplayFast.packedGroup 6 0x4b3e25a92cf08e931ce63987851955551602e92d310a21fa425e80bcaa872a64aa0c4d5157154fe2d685f8aa7b4c5403b553b80c6039aa9cc03f225d54de02d914f262a4b4aa9ac17703ed54ce0cb81ec890706040e987f50fe61fb489b80bf0172120c004813aaa630594902552f865e08baa96c171107154ae068812701f954a60ae813aaa4f459c05455258bc2174c36b55238e8e18dc4835521809a0cbc11a8029063a547e10092b8aa3b0f6c3aa48b9896e22e2934c4a724d118fe31b863f10a9546e25882bb01654ffe931805d27fe214240ec4ab1039546602d8501263a11caa8bc53102b204eaa5bc1650b1a14ac94a48b9908e44dc02e88b9017613fca5b534b80aa4d2a23ac05b08e9545612d8074aa270a7c05355118066058c9de550f88b621bc2a7550d824227a28bcc0c703ea01a403584408c2b18548bc550b82c654262a99329a65221caa59d4b30155541e0ae88acaa0b21b441f8458aa07058ca80d4b301514e262559388a9ff12bc23454fd809611baa7dc0590f894a0e0269283046d0c9e2cd81d684cf099c4048326a9f30e3c0a754f782aa51f2224c377089153d60868508a9e70d3c19f8132a9e32834501850f14094e9e00893a6a9df12fc26b489580aa00cc44a54ed941a146450354eb809a03f4a74c0290469539e9d38088a9cb0e6c53754e3896e22e203dc07b0fad2d362878b4ca9c3094c03c54df854202aaa6ec4c3018d534e379874e97c710643ba40ef81de037c0174b1b8a0e2bc258bc201093a128c0218067005d0ee696c83b380a211ba1d7c3b307720e9c62643a3875e0e7458b839916350e761d7839d07462f8a5f6c055261601d25f0d0d316330a9c85c43af96322f841d78beca1c30a6c8dd90ae97e32fc479ad4d31e692fc65f891bb1e292fc68708f2a97d353745fb8be907322fc2a6ed4dd17da0e945f154dd873e0ec45f054db84ca09846d054d9887607ca083c10b020e00baa6bc03700e5535601d80a691af015446b80bca9a70a7c87048a9a26644dc25d88a8a9a3170422e538d80764e32a67c111005d53363048a98a997128424b94c58e161c2434850e1a98a43841509082a98b0a6c14b908a9e6b531479a82951e1d3c365298a510a26295a575cf0d0b923d2a573c05501712b9657294cb15ce144c57554cb8a2e14546414ae598ee2b9428f8c7aa993017405c54c784ca097474654c5853e0a6414e8f06a9870a7c8fe53f58dc24fd28fec03b23f9530602a8074a97f013407b54bd81a203da997c037265d326624e84a3069601b44864c958b82170c6d34af195e2227c648cc910a2a144464c4c91992a146c64f489f8a3a227c28b8c90a977140479354b9853e195aa5bc17f0af9500ea0187d883e305dc21d81f09197232c09d54b582ba14c409d54b3a2ce1542a58c53102b248baa57c05d08e952b6a448982a957105417054a9895602baa53c155053e02a2a52c15d140d528e08981090115528601d9450a93f45942ab549d807e4fbaa4dc4c309ad15a63ae8568a933216441d4907920e02aaa4bc539033215f2a4ac86f0aa9524e279949188b621bc2a85369825601042178439087a4da495180d12679523e0ca80c6a91b06548da548b8962468aa44c03300aa468405d894900e6100c08182eb0476201aa43c12f290b0cac07b54838c9e1ffaa40c05b08e551fe0ae947d80760292a3dc53128954fbe25893eea8f313248b95477845e08cc31191d095ef18cc57b54758a720532395c02f121a091c1ac47298e521cac25254738022007c11b547185ba51be0cf80caa86700e42e19432a8db1c7c3b0546b8e7e415aa34d0630e7e419aa33c6830ee1322625392bc990f321c5da8bb30c0a2ec2643cc890c1618246434c899916181c64454658e4e0e328e3c52b238d518e01c9461854a029aa2fc5f528bb183ca2dc7bf109d516620c877691471ffc4498656903b01244514809901220729f8d3f1258d4b7627d92dca8af14e4a2ac16f258d514e019945182c60292985d30b0f8d513e275944d82ba14c42a8544b891251268b2854ea88f05a40cc92c6a88b0a9485d5443898e06840635441a5fe14ac9f4543f8592032aa1ec17f0b0150ee0c080baa8734b4c31b9406a86f131c2be5435806650ce32a9131014d50c62988822a85f44dc405542d8b824a6aa15d137281150a629c81baa84f00dc97053fd8df24ff2a12d2d71041508e0058074a8430e3c39a84a4a80b1ffca02541f8a0215928add15b0425507601b941b89e65066917886f08b5505e3e88074a82b4ac4a09c1af018d504629b85350ba1503e44d8820a81b00f42e4845ea81714c4917540980ba12dc05d54079096214aa02c869245d500e8b2922ea80348bc434886d226620fc09d800508b54ffe3f49398a7fb08ac8df53dd82424f729c0c47d27014fee26381b113114fe616880bea2af12f48ab53f78e7e16642ab53f586c21c4a9f9c35305c11cce39984130ee14fc6208814ea7df0acc05853ed85324e529f5c867109946068c084288ba317442ef86d6a7d3459424453e7a6564e649f2c7e910e54f8e33d88a50fcd4f862868472a7bf060491253dd80aa4e7a917c4f3245d4c3e275930ea7ab018c958827127a94f6e3ee80aaa7b306940d4827127af0d649eac12f24b14f4e08a850a90c7116c4318522850b09cc14252f58a62) (ReplayFast.packedGroup 6 0x8c27e7c0a11db23f3ab18d5c302f958be01d815d2c5658b68b380aaa82701a4a09562b8a6205742a95629803a0542b13c32f02ee589621c83f0a6670134999823128e608dc13582752ad60c74998533386320cb49998353256301ac958562385ae032ab0dc195029957fe0b3815d200956f60b39050a3f747ec055556b85ae067c06254e18a6214ac734541582564962988c16326554a0e25a94809bef14cc3ff4df3865e4a0c118811b29c136f61189473060245f26c1c05b25a535ee13a961a9af3131c0319414827b14cc0c1813c9adf0c6418d83ee9ad30c7c18d814e801f003c1498d6389e647f209cc4c70356031a007d5ff1a7a360c26186950d4e1aac6b18db5062e0c4c01d800f2886031c0bf8195033e1dd46b48d6f0536056c09c80a69adf1aac6f98dbd1bee56f485f4d699ad235ec6bc8d6f053656f2007cd63062e0c5401d809500a6003c3eb96229ac7358c6c184c30d56065406380d300d61a54ab54d838076360c98887d6abf7034c0b8804d065e03fa444c53d1111358eafd8d629b0752846c156238d5600ec6de80a6ac43123c250866e9b7b36d414d8dbc8a4f1c44293561f898e0684065561d8bea4b3ab0dc3290461586637c91beac2f1aec36585eca66323ac998561587d2050c1f852ad89724ab2b09c12724b156f63ae8a5aa2b700f48ad554b896a56f2a94c1692a9551863be9460aa470a9ca9153ab82b24eaa3f5c1590fd54b5604c92d4aa330574a9453ff896654621d7c4b727fd0e761d7839ca8670a94a19531f807a4c7a97ac15925e9584601b9252923f025448f514988fe4522188c035062122d61b088b4ab2f45dcacb557d8b4255f2931c4b724c543861cb90e0a3770a7c8dd489f8236227aa43c041290d0a0e153828299330d2464c5321807a4c82b00c03526411eee18a87baa29711fc8a555f38b6a5802acec4b12be51d862058760aa570104a9543fb87f65672a57c4b7295d583e25580b2a8e31324a3855ab87ae56aaa7fc04b29fd53f625794fcac1b04348ff481f8e1a207a8f0c6eb23c157fe355803b0d2a57fab05c32f046157fe6ea805d2bfe36d2b04cacd151e1e24567513d808644f2901c109037504e69018138ac0f1024173560584fe0242b01c52b0ac9580639a864aa807058ca0194a0abff025c18b8315001e1f8c8ab55fd8e7e18dca2555fb82ba51fc90195f8aa6701048c5812b02d204a49559532a30b01040959184abf30c5c189932cab4b010cad255f78a021c4463d552fa4025212644c04d2a5d238602588e0920711ec6444311862a0c4448154d780b6535aafac16d0712065c0a44129abea022c094808cabeb019c032913504e20242af9c2bb016157c615280aaabdf17d433d557b8b2214042598564a31701048c5515980ba12dcabd9158a283010c8a054aba36a52aca9d55ed8bea223aaf5c04508fa4522af4c14b092e031aaf3d29908e5579627992fea54b015495255e381ba00ba989d3130fad4e6602a9398abc30a7c91951df88a6477aa0bc265282e45b2aefc6ed0e2957762438654abb716e49ca45dd88f21772aecc2c5149917762ee9268abaf17d454b55d58066499c93b9512aba714ac25987fea5cf14f406592e72b6d57462dc8466a88f14e4a2355cf895a486aae6c05b26bd572e25684790bae11aaae4c05b0fa6571e423935ea66f12b499b515ba2b61172ae2c83d25c1570e0698150ab8300cc9c855bf897602eaa0bd417108956f604b805d287156ee26e8504a7a314ac9e852c380c64b0aadcc04f08d156b614b80aaaab712fcaad558380c646d4ac1953a8ec3077c224440188021c941c2882b0ec122d6ad688b527e902d625880b4ab6f034c0a4535f89664d7a192c6e7064956d604f809b24fb3b6493e471386d21c4a40bc827102d56ce197823695ef1bb457b55b18dc60c92ad7c62f231d56b63708322ab570db437a91beab531e9c1bc8796a88b1c447a55071a0e2511478b55a7821206caad2c2770465568e3748714ab43026c16182770589567e20b8774ab3b1dfc3b1c71f0ec5566e1f59599881e0e52acbc02500264d548c78234ab2b0aa4117533d833a068c99e55938dd617c2ac8c1590905518638f83fb102e472c90e88330ec61634215493b8c1224ea579c03b28c22bcca06558f882e5192a94c5312a52480c05453b9806601549dc8074ab1b1a5416143738dde0dcc38d558b86e61bbc8df5589907e214a4a2c55b0abe2512ac3c45329e9561647a88f3005d4afe0ca816b257e02bc00e848b018d560e20a808b011a528c097824106b145be17b916f015156063888595157155fe37685f0aafb1dac0d18580aaf715e49695579953255de8c1918f012122063f48880aaeb1e748c18088aae70f64225479188421d0c3c8541f8a56507aab8c163015143e687c829b1e794e0e01c9382aadf0554052556d84b60a5c17b556b832a05b40a480cb07120b82a7dc05729f5252e04a894aaad3015c038556782de468aab2d2ef05a250bea1782f2aabf0124aaf556380920ad40585561883e0594948555f856a02d2aaec3750899556e2cf84d6aab3181451f47c18ffa1b9c3e0555780ba4b4aaaac11b03ad554e3ae9110aaa317d45d9530ba61601caaa7c293061955360958090aa97034c975853b2a934dd427e80f8a47b004491e5393806a4e4aaa3c4b508e9)))) (q (q (ReplayFast.packedGroup 6 0x5b0eb6194268a871cfc01d80950c6e5a244838893112e1ffc41f854308b55a0601d845d23325bd2987c4c3288606842cf961f2826004400f806b247a0b5cb39823506b20bec1b881f4924710e44914ca9995232e43c68c70a13f17242e0909e91c7260c31b88e2a53b1cfcb4448e38b92238a6e6c4891b4b45942aa4ce58d9a1d3a671c2c92991201e6728ce306b10b4e6d286b10d66201cb4092330d3e0b4a6e4c277247a4d9a169c2d321ae1cfc01d8dc902a602ac3ed889b2d1243526e4c03b009a4354b448dc9112e09dc987929c9b9300ec31b9689113a241c3ee89832de50b4e34f803b2d8a081c17496eb1b9a372486a827705a63a6ab40c8070d6600ecb4096f70b821174421889b1f3a196c3a08f90adef1ac47cb5681900e3694358803b055205dc19796250e763e5c964c5c12d021172403c6b10d660a9c4038b190d3e5bda955d2ab25915bde85f803b0b821174421889b217a522639f96f4a54b07dc26a80909c3f211caab4807adee369470f869f0b820a4c19781772c4a1cec01d845d1086226cb7a88450fa220ec89b8439100e3a7c91dc04d025609dc91d92c89c3f1a7c01d86b30d623694b7b96f908ba21048b28843113620f421c829302ee0cbcb12873b040e194c24286371c3e448c6ea948925495be621c829302ee0cbc1f396250e5a013432685b9046e00a4a6980feadef0a9c7c8803b0d6236947cb85c108ba210c44d829302ee0cbcb12873b2dea1a7c7cd56f58c6e194ab73c73b17e658943c491d118414e3e0a9938e900f015496589490236094c0f6880706194c2e02a930a9b4b1acc3588da52dcd5bce0b38eae9b4b3694945d08925154a96764812b03ee161c2cf91170e7e13cc295854ea1131724b794da58c9a115c22782a5054e5bd484485c10076117442287d1107a368c6d2938d152a054c26a869f2dee42349b484bd254a3a1ab7ac03b2dea117442287d102ee10e4152864d08ae113cb7b864d08ae113c26a8a94adef2a240fb8ab5023604ac96591831d221e3456056f5854a5bce2e09076ad470cbcb5154898f921f84a4456f1890e153a756c52b1d595bbe23f954cad475a8c64456ed88fe024e095809298cb1dfc3bd8c6485a70b4c4c156eb8552582a169c4bd00aa1f4c3eb91370e3a02ec05e82d300e55ba61549626adcf4a9c7bf56e5812a210c41d884511361ffc3ee86590a8a02aab71d2a71d055b864448150adbf1f8cb6ec84b24c55b6e0bf81f2adb300ec279816723f5548e0b3952295cf05749dc480782fe0b2457342d38206100c1698806ad875a9c41d568d82c6492a137c155030609ba925c73f249559161979644abcf016caf356678b725a32a90c1772a4154aeb6187d289bb046428286bf09ba599ca958177237d4a66941805b25315b5e2c89662a78f14349e356d582aa0742b69c15b02aa413a8b4c63722d15b462e096d0a9a300eca6856d1807657b2b49c0d12d2507fe18a81fead9f1cfc4834df7896637dab66c2652a6d5b2e22a8203005d45c619483808c7f45c4a89463d8c7a18fab64c36d06b15b1e1608a4cad8b16e494552bf852e41e20b5c16b257d52562799495284d5b0e25c8df6ad7f509c29896bead83035427e56bfad4220eaa12c637284957a6489865a82d7004400a819502d657a2b5ec0c7003a03dc1b681ecad7714242c256b9865a0e02451c29d013214c445156b78e1a1c242bf56b5853a1d1c32d4285850a44d404856b38a66208c45056b18e8e057c2a956af8e621dc2b56c24105115aae2999438ad53102417056a7908e5732b52c63727a14ed63f693b4ad4700a4a5f56a18c6e12d43ff54238c6e12d4411515b806e458c2e4829904b621148ad87d128455a7e0ac969d8a625072b4dc7b508955a6614e88a38e8e228ab47c5992d1d527ea4f8840ad2f1294b4ac73507255a4e06981b6ad2320f4a13568f884e1cfc3ca45b7840616dab3cc1212cf15a3627594eaad170a743a396898c6e195ab43c235005203fab42c0ff005208da9dfc16f277d172e2d385cb0bed59761328f4aab8f18dcb3a488f896a223a96bc12f2cb94a6e00095c6911f17d42e0863708ba4a6c447884305d64b5ab41c0052266545aa0cc4f30a620564a0c53f3869e4fcab40c8432cff226c32d567d8b92456ab3dc40b07b21112b3cc4f310c559de2e4965681af035c0175675807a172414c929aace70c6418e8234ace318dc858566f863e0c6407e566d800a545ab35c17b015959a618c831d0d821b4c2f38234accf010409380d101f159961a681b6acab09ec1368358a48705c40a741af835e490cb2a56638a021592b30c2f105da2e5ab2fc10906b1597619694bea4930a74924565b8002596642392d28233049c0688118acaf18dc94d540189e614c40ac9400acab584c0db5651881e0b820d7c04300c606bcb2852438086018c921928caca700a41175651a4860d62b27c157240959262989648914718dc451564d90ea1e52b25d6470cb559260ac855084df109c2c981d2847309bc11c4565830614cc2b25647ac8e0bdaa5bd4b70e8e245ab23c1cb101959160698171297d37de04c8df6ab8714e4ae156438b920a6432a564188161112b1fc16f2b6d58f621382f6ac7705942c694b710d64812b1cc5990846074ab1bc06309014ede11693b6a6a300549a8563586320c7411b5633865a) (q (ReplayFast.packedGroup 6 0x2c64827c16702c6413a73fc8ad065e013458c803b02a639fca9587c9107a3ac622e845b0b7213acb424e7f82c639fa6e4d08b009a0a4cb40860308ae3ac409582771b9248ec7ef80910b720ccc9c685e702a61b1495596ea9d630a4c945908b254a2c647588e9d00764c4c0524eb1963243fc0b38eb0a1ff013458c816700aa00ec22b942702ba20ec4229003226e1f44a2392cb21fe046c25d93a12a514a960bb84392c4e0cbc1f3872d009a5c6401482370de24a92b8cc0ff0de64a96359874ea1172c64b40908b254a4c8442287dd294240ea952c8ad1632422c0b1902ca1172c6495297191632422c0b388acae330a8485d52a5a5165a04b8c803b163210e40bb812b03da05fcb8380410c064a942cf85a3231e5c6ca15883aae3b1c44560571b88b64c8427590a301f21c4440f89f30a222abab8cd28b2d022c6474e8b19269641e2b8bc277261d5c562988554ae2700249af424b8e56092c1ac57119f220a847bf570f9d2a0a84741570d949a0c245414ce382fe338a454c15d115156a60e395a903ed5c2e0b181671ee15c261c195c2ae0f05dc21c81f6ae0b1d0c8e357038a025c062c7875d19414aae09592ab26d15bfe25d930aadfb034cb7dc16901ed5be61238c88a54b04ac21c92a4add713540fb56818d561ac4b4056e782ba3f32b68c15d1fa55b2695b9426aa2f0604a8b56c58a22538ab59c8450fa2494ab57cb19217554ae01d952b04a65302b40cb1921a54ea636384fca5172c647cc4569897a14cc0c4856896332c646b14d7b8fae20fc9714b199af6067c1539033163200ec2e0845d108a1f74a504b199af61ac458c514b808202349d48090a12f48cc81c4df380c601048a44d799af2131c1a1833f27a935ee8a58df304ee35ec84b514b8d6235ec9454d9d82e24b1a6bdcdf30c9a115c1498d7b1b3a4f04261847f008609dc7ef96eb19124f0c2d896b29fbf0c6418e822e9b3b37cc6bd82a52a76130c16b86b1258641ec6cd8d9d27aa5be412996129af70a4c6f9864d08ae3f7c3018d7b04ee452a6bdcfdf0076170422e88450fba52846bd538f82fe50228a5d38f261d3f7e15282931be6067c326803b08ae3f7cb7d827719125bac2d8914b235a3e5cafd93971fd93f7e81182771912452c81c4df3ad5e48cc7ef8df328170a9c74a4fdfad0200ecb5785c108ba21048b286031fbe37cc0b1940b04a65b4434f8e9ea8170aa43268457261e05c4a058e60ad671ae42f356af9be65aae3588e9a9fbf37cc7ef5681adc637ce6f9916d108a1f74a298df3033e54bcaf7c69f207954be8b6883b285b211c6c15333854a408a8fcc04d2ce6007c03491f89be71ac46f9805b0076029c3eb871d2c224cca7eac3192d9137ce326803b285a3f543588be102c602949c688ab0fae16e4275871d1be554ae01d96eb065e32242dc802908ba52fc422811b291b1f449654fd5a85a4a9c01d948d277a054c0aa8fd510724bdc83a548da85a4a9c01d8f7f24ab01540b19255014950b60cf86b1207137ce1548df2a667067c81c530f809a0cbcb758c890052080c8d680fea1fb05547f650dda506428642387d2a13f47640525097ad8a5baa7efc19f1ce935ee953819f204535ce08d964485f31d6c92687830f0a2ae2169c16d03d9067e34f86b305a6067c86e42d385a600ec60286b1033e0be2602c6372859248e29f84a485a70b4c0cf86b321b90b4e15382a5033e0b4c04a8c052c3e1ac426180e70196014c0ca8d730d6642fc49182532da20be26b9c6b3214242747f284b92d55301631b819f00760b2435882f90b8211744218653914a12d4af742f98d66435a0cfc2d3033e018c9b382d3033e54ec164948d2586262c358864d0076115c22782f91fbe427c22e8843108a226c3ee80ab02a6425c32d42f9812a0a94b7990751faa18dca97419f8d3e00ec329819f05f2170422e88430a87226c98242f98d6243520cfc6532a560b4c358803b05f2587c0cf82a92a46150a0cfc77905a654ac32982f92c3e130c065819f0eea039c03580110076595c2e085b90d62115c91e963504ea4cc4705875d0902301217cc03b2cae17042dc82d309861ac417c82fd1af635cc0634d7b860248f26b9c2c9012a065499986371c1635cc95685332846228217cc2d705aa130ca2181a10b3e0044b5b930f04ea0be4b1a93308a8700ecb2b85c121fa12e42a14653854e54ac16984c30d6200ec6bd90d50b821174421883b1136211c32980e7019601ac6ec8dd7217a5a0447546538ef20b5c74f873f0ca61214a4084ff2d5e573486756af898606842cf88a72d5e15f26bdd52b05a600ec31b8d7b0b821174421883b114a211cb7396b301cd5b9e16492ad2dce360c74c56e7a8865ace02992d29af70a9c16984c30d6235ec07380cb00d6067c6e58dcf21724cc4b40c275124535ee153829305a6130c35882d505ae372c6e790b9266235ec2dc873f2d0154be25c96b3255954aeb7e86b10c9a115c22782d3098600eca95909f08ba210c422889b0fba196c055874102a6425c07380cb003a00440358069033e37646eb90bd2a5e0d6284bc7410ef242f421c9096aa5700ec8449656a12f0bf4b734fdf807618dcb2b85c90b82425c7ef952b014d5bf6152803b2df6170422e883b2de6211c6c18e82adf70a943589076adf35b4483b56f78e825a22b79c2a520f5) (ReplayFast.packedGroup 6 0x1602b59d427006e0154b5957a18b72486abcfc03f2b395a3614f95710fb61f6444d916525f2121cb46569787261cdcb4b579d806602aabcdc1732abd16ce12485b30bf953e60c09408a75302a43ed87d91136459498ed2db0cb1202625d8501263a538a086c7b10c461c5a042c10d026613942fe807f010a092401743238f661c62134c323101209a22fdc61b0e2a126c35e83410bf54b5e31191769ad7034c96b809f16722cdc8c38043254635ac078812706b259541008235005e1bdc8ef4d6b81a6461c9ba964509fa137ca7c4b398d724ea259bc6d50d8213f259ac15d1ad50e8e2f18902873b0e8c1ce8b39166a0e6c59b4b39875a0e8459c42a18542429aad9c04d2b65042e084810b018d5e663bd8a8caf2f0be455e57958e7e249abc9c7111e655e468be8415018d5e3e0ae80a4af1b01540c093ab000a4c2aadfc0552b7d5e2e32090c6adf70104b7d578986360c7c0ca816902915bee18c831f02565beabc3c6c10daa0c6418f84fd01fd5e1636086d5008213f4bbe5783863a0c64026823499af098412e8cd6af030c7418c8049057208babbfc1792a355df6095966ea9f714044784831a9f620c2baec06d2eb95dee18e83190bc608d2bbccdb7052e366abbbc25b2525224604e8890aeeb376c2138d849037206c46246e38dc6518419157739bae0b4469f5771810601f4017576f89da20babb6d757053636fabb5c051056e5d6abb4c03f0da61b0418e8319056a08dc117827f0bcd5d9e20f88e4aecb011cace5753867a0d2c18c831f2ea55d8e14a8dbe92c3107c4b057618242278a537c31b06320e965378a77074a2a32bafc5c915295d7604d845100962432a14c2a51ba135a61a3834b06360c7c0a494291ad150aea1587d2aeb70c7418c85e3046d5d668d28090ae3f09dcb8f575786920d1c19e834b2e415d560c1853327fd22460318890aea704cc07b5751857602d2ba7c0f906e203faba6d13127295b9eb738f0aae971c443ca524381a60e2c921536782ca4d9aba4d3d10fa55bde15396f6ae8f1f648b285970aad5966602916900025964449574596323a5a148c2912a7e17ac11957438eba54aea95884e917b22f4644574186ee04ca329c0470ca55cfeb48884884f33f7c13c8d16ae7b00d49295297a52e2112b75d6eb0fad50de29c81ab286d5cee1c18150ac5358a40665739896a1404ae6875d2e6f213443d8562a82b17142fa826128295cd625882b3008e02c2b99c1ab2b8557ae01a95eaae4b034c921524b8a620564925566b80b650e625a9438abd70984a9b53dba7b62272ab5c52b2a8f501cae6553d8e8e42fa140c035050151762fa82610b865056a2e9546a787016c130953d25a54f0696992070ca94d9e3a38556a67f16bc3254d798a564ffa140c27d054a22120d7c281278211ec6bc81af0502018c9b3456580024d7a0d7c1af013a018c2b241af850209dc02181af0c06130c9e18df39fbe0ab4b344565912259aa0d7c28104ee15946f98dfd2a7646d416a82d7035d4b0e3df861085034b0c03195eb05021b1435c89030d5617a2961c2811af315946e142818aca018c961809d050235e44488e009af359ac6bc514982de4bc26bcc2810aca4b0c86342818aca018c04e82811b82224622880451219137625a875d0b1e14042b542ffa5e2010404580eb29fd0a068a48d790082018cab5941505fe09c4140933f09b9201630788051121537e01c94dea29359ac8a453d9a30632aa9eac5912e654526020856500c654ec8da84c322920b5416b817f27aa4f64a0990c3218240d4b928feaae67140464e57318bea1404556572fa80e4dfab96c8930ca95cae2d7864b0d7617a2b94c711191527c628b89f0ae4b14ccb89571ba5aa21a2b89c5012af64c6c9b7566b808a11ecac15613a0e60a9478c53d78b862e2a5f2cbe51712083460b53c9821a142a843c2a7054a421a680d0b5054241ca2b2c5652792049cb0984c3103a5c6a329c2af2cd515962b2953b05fa54e22a0c54108b1159696196131e4215940318041229254ec16a82d70592584c3298d031a020c049eb46538c6e458c42186531e391596961806300824524a9d82d50bfe1aac22b844f2c263c3cb928f4a827714040c185650a66055c43b88790fda212cb89813aae4f135464e57258bea171455f5413898e504ab91c03d2ced33de67c8cf706b15c866858d0706b15c7e0218fdeabdb1714af6571ba2e60b5c6858d0727a95c663628204ae2f4df478556eb907e117ab73c75d1e255b4e79981571df52e2e60f8b8b0c123082b13c1632dcd584e355953b05ae130c58c8dd11ba64f541809612ab4b389c714835885a7065416949df8d7e277a9ebd61327ad54ae4528678a87b04240db53a182a2052c0b6838ea38b1b0c8e253138d7a192a955c177065e0f9a758c32f009a3ac2952c6f709fa1b442f6528b80764c4c053500382ce05748014fd3ada6400c0b08fd2a4770aa49524dc99b92358a87fd429029d422e1ef80fc96b71d6ca1e4b0996122d6c3048b5ca09f017498f4e7f897a4c2a135c27504d60d626e4cdc92116013414996810c062c6473f8277209e4e342dc95a5247a08c41018201011217f40748a0b93f2181c505504f8526115c0a99717209d39fe6e4928b1cfe2c6474e803b014a1f5c38e8b1900aa494c81d4e7f85264a2c8458dc91cfe))) (q (ReplayFast.packedGroup 6 0x151c5015833941e2a9c2a48abaa1f343e414e829f1e6160c65908b290a8e2c7a3acc2010eb160be9db9618abc703b4af1581984866062c16d5e526ca4d7a458c8b1292d5ef609597bca4ab00cc92a48df8cca1d52347c4a10b0a237c34784170b3a1dc2b5dc4a10d9a1cbcb5d582b8c921292bddd7bb10e560a62ce86b4aad712bcab552658a624994b1558278b2a1cfcb1551c78e7e471ac12c4fb077150862479420adff0614b7f58238d4e42ea3dec0370f7a260ac10c5012e6e498a910d45302c64882c0fc18527f1607685a8b191e2d606e26a8a00b03308fc01758178b6200bac0ac4d5140d5d56397876ead2f13cc2ca9490acc714042c78520989b172462653db8076059c9e7516980764f6c8b4515d813a13248ae557bae9a02a23b5c76b082a1602285c0c700d2142a329c3dd0ea9099e32982670e8e55eab00d2632646458aabdc04727de099cabd8652827712cc09d557b8e861acc86d556ba34a53fa329c0470ca655ac13353b58b2214cc9da556ba7de42ec39f86b3217d4ed60c184b32cc655ec43b80092769541682685c3204d51562288480a63b14c404c966aa3631aec8d842058b6208128e6c6d10d9614fa6d2d12703964c72564cda511312b0e27995050aad248e259956a8b6b00b410286d10d9616d44914ab18da21af427e47cb89861f2c0734267808e194c9f782670d661d52192d1cd0649207e40f802f022e142a4fac06f0265099e54d82671596240425595670ca6026c26594552d2e2a02133c267153518ce106907684cf2074329958b14ea0ba4319862904ce1b9c5614633903a194c02384ab225e4fbc3198307148118ce31989f51586181c56486b30d3e17ea4fac44f0d665f9a319d58b14ea41dc1068ac3089e1bac23185f1154e03f44fa81110a222ac2133c6030c6618a43108a4115862b241af820d047a099aa2ac047225e0c2454686b3095602bc32991c31536135455d878d217e40fc1cc81cd14ea03a44fa5421a35e0e3c069853d2775505e1a6833f050d4fd615f912ea75f00dca0b47f7a38640fa3f5c1590fd6060400281d10fee4e429acc53928aa4efc0d6979b2841273e13093b88afb12fc2cf81a12826032c2be89cf0a114c5e0199317295d4bde32084c526b947be256804f08a212fc23d890324fe1bdca0884f9275d174602785d108d546e63f1884b2b99330601992f6994b1644baa4c4d854a5baa60ec1fd0f71305629e853b255d303e27084df029d2e162539358970753043e4883d2c01273e36685352f8a16022bec57d0afe14dcbe249c185b64a324dac31906de0d624a6c3ff2371251e6528cc10ab632b21ddc3bb07523132370c6e123de4fd24a2c945139e26d42b08946928b25144e0855d12992e065c08c0f1706158460e4b81982a2e042ad8b84982b15742af8c14989f0e6c1da83ad189d604e1a0835302654b0e961884eafef13ac2a7567bacf65df612d826520ed59ee757825d1d0d438687097f68d13129c34442a1852e0a82648c1db2cf5227e44f8c90917712f445d410d86f204329f8c0d327e15dee028977aaeb70144bad44e580825df208cc0650231044608884e488ef131423b53bb813e4eeac08c72f0949603e3f087d5270560363df87ceb017165ca805683830248be2cb84f30a6248bca48968310d1602606993f11ad5601e3889578a93312cca4c53c3806a4f0ac02c4f9255d600e89b94f8b003163c2999738afff1324064947126615ff68ac90f6aff7167485b52d5897a4b543e99451000200149d557f989f2482abd6c4a72f595fde8dd90baafeb511c7ff5515806a5452a07c637281e4e52bf9c6d10bd15fc614c821286cb4e541b288ccafdf012cae557eda5de5a443f054ad909221443ea87d10fd24e0ca5657eb852647f2a5cc637297124a61688928ae8f13cc0b1974729415fa635985a4af2b0a9431b9794afcf45dcaef921aafcb1c44bf1c5f519155f863ef9278a7f312f49fc57df8d563722193c42702420c9a344c47b09ad18563448614adeb1c4485f5371842e4dc22a0c5c10c6e072c41e88230a825bd2beec73f2a794c0e00a9302a57f0a7c95f4bfb97f630042878bfcafb70c641b788ea87cf0f9c1f8872d07295f66095817703d90b7e26982deafaf059ca6f57d585365b62be9d557259b4b342fa8637096a19eabe8c5310b125f3e0c48808af9b170478e57cb82fe054c0f757c9a35a1bdc36884fcaf8b1a3420b8770ad5b0d7c134498b802a00740464017803e005c04642df82560b7a317d79105c10b7e268809104820c04be282df0c5e1a64173898b236a066c2858ae485bf1344be297c92d5a0d0c285898b05be0242b56c70d01225ab4021808b00ca4a8c36a850885bf0904be2830105bd5f2626880912f921a6cad78ae4af935f1426880912f8f0c0490c57c5881210540fa57bf80ba3b52b75c03b2dd52baebdf8aeaadd75bac05557c3af7e5f0686285c31e115efe2e085c51e1d50bea1780bcad5b0c04b5657bd808254a2a4cc5010b124b8ca4c9602a7cf4c440b193e710e60004bddc7dd28a1490e29e9242aaf74d7c98d957aaf7316e4a7e57b78a723672bdac045257a11a437b97b38b5e17a2a3ad63128e95ec689b9156af5f1b5c27c84e8af5b11ecaad57ab82e620e2bd4c17b23455e9e09c81ab2e6601acb2880caaf4b1bb438d57a38356) (q (ReplayFast.packedGroup 6 0xea458e40858816055a009c6ab01e2254407480a30a92004c04281b90d7a0aac1b8840706060c24185831908921d543888697217e031434e8fd50c121c3457a44498ec256dc15583090c060d541a691b700360084951848109a21a7c26585d50e221d5485f8449094a1a5c34e860915ea138c284469d8d3a146460583bd19351a7665683ab18b91a5e584851916d2182458544498c961b3439796bb29ea2c0c3048449161214645b44449a4c22e041de8946837303a41848603080e1c2c224842f02563f54a2a8b010e2242fc8f481b912c625ec1d38940889316b4224834d0bf9004e35e8951043e0c2c34e80e9014603c43d086a9088610c42a486bd05560dc406e8303010a0c2c0098407026606bc03f8b75236e49f40d98fd516121c34b5b8afd0a3260fa2a4c0a301d2101c1848085061603c434b87390f56152234bc6bd01e2180c4a885ad137645041b886f901ba03a41168309010a101c0998443134a4edc22882910d2e179a4d2c603092611a438891d5217e06e44d249bb849e17f239cc9bb14161ce453ecb070c122d4a505cc590c122e724ddcb870c122ffa39cc3a72de9028e35e89510df203a41b8822d080e021418580f113761ce403f80a28e731ed40f58449069a180c8e787390a121b44355927f0bcd1ce63da83090e72282c55186091755282e2878c570e2242fc1d38bfa8e732d3458444e989d21ce436b49bb83d60dc435e813309aa45024a8c4070d7a0c24042830b002603c418c923d01da03a411982ab040223ec562895103d61ed422484d5228253ca4a8cab514fa1e044a8851916b125461848951217e0e9c52a495188862d9421f48fb8e1210347ea47598f021e1c65e460d80fe01b48f685fe810b101c53f8309010a295a0abcb7503650316205842f2b6e49f2042c37100262b0406e80c5010a01fc54c40c591f623f4c17408581d2021450640a383d604ca042c3710d7a004c0748ac101ba0aac08d83a71e2e3a5405188fb11fa60bc02980730f9e1efc30685f50d3e42f2009c30b0b721af4301801300a202142d98758810b03a4184895101e216e435e801329fa101c1d9848f26a2053c505401386121af402689bb09aa1af42dc8233040226ec4a88013080e2c4c3b08449081a102407485b9247a03149a896cb04660dc41558149141600b430185eb010a1a5c5918b251e32170485d8ee902ae3bf2592c57f1b923f4c5928b81054e42d2592d0b702c2414a591c57f15fa2c8c6e490c096473ce42e08f44941749f45054b1392a21af42038319087e1c2c07486a90f560aac5b28b2316863444b578df092a326ec26886bd085e16e407883b306122542582c77b179d2c0e5928b0516260ea45814b258afe49845c083bd074e2e7a4ddca990c1628ca4d8cb070c162d524a8c60301da04ac119848104023f543858c86802716e435e8013004a1d6618482328d7b1af41b8961911ee46fc35f958b061603a407887592b6a07ac4a8860b138e26c4286850913751d6649e860b12491af61b891bf0d7a1ae407495ab2b165864301840706321d647ea843f081a2c9418585fd16822d8462f8b71196632d465b83a716ef1dec85f4b61992e2b025a0cb43217e2d04303955896832b1c3058bd30ef62f52592c30b01d20374205814906e246fc35e80ed2b56562cb0c86030bfa10bc3018309015a2e2c5b08b230d5642ec2e195051e0e05547ec4b23964e1814592475986e246fc35e86b901d2037407695ab2b1658642038319069a1d64c0c8b01061202b45a092a300d61aac5918b7717152c8e8388b4316452dde184811b16c2318a5a0c0ed01d20dc4b0c958b01ba0c6407884072b5646fc35c86bd0eb260645808309015a0d3435d8b4116ee2e345b0cbef0c0a182c5b04bef98522c9c1d58bee971b0c0c08d8b8d03be4da40628c6398c61aac85d4cbb9712182c60c4c638b863c1c74388951f052e36184860308921ed435490bb0b865414783816330612dde1818b4320e21a5c5bb86a908912dde08d81eb03be4da422180c5217e1dc45bb8b8d17ae182c3038cbe971b42fc3018b8d0e22464c3be8bd8971b181c5c64b7798c62c465bb86071621318e30197930c165c449dc970e9687318c1d483bd160a182c5a14c6398c60e9c589860b16f1318e6318607173d2d061848b4103d6110c5c58cbb16472c8c1de83a718c132ee5c590bf20e21a5c3b88cb9192e2afa65cccbb19721df46534c978c1228ea5a0c30908921aa409981af16ea2d048388a5496eb43fc0a44b419db22c8e5ba8b4107522c8a580c24916011d66185802d00421d6418182508eb3180c34f85f8880f0dc42038759307246fa580c24f2bc51d662038371063203a4580838f0d861d64951919e975f15342a58aa0971b15342a58c9696c32c3c5c683bd17a515262a48a970c122d54641854b191915265d78b070a922eaa3acd84106e2101c1c791c516c2111418c86c304d611243ac82510d3b0c24357869d2a7e4aa2c20c371080e2d841818444b07f2d9485b8d151c1e5086153874727512d965b28cff02ca34425b2c16302ce362a5b0c1df03ca2c062038b01258e46ba580c497093a508257ecafd16022d842b08b6e9603157c2ae8b6495fb2bfc57e855b160160f63888caea9bb01aca6e42d580d60b54062583b8a1a23c2c1cc6bb071d60dec198a07306b) (ReplayFast.packedGroup 6 0x8ee0ac815d1df5087e71c8f2904c23c1210bc431306d07963888ee6826b079410b8135140e1e1c507421795021e1c53d41e594461e1c51341b9941a29fc09a8a24830f16542c48f488147123424f866e810701ac063407f83d61ed4226401386e2004c03f8083069a1eac22340858a3223f2041c371002601fc1a684470f620214041854d06e2004c03f834d088a07ac55d83ab010b03c45538371002601fc1a6844503d603c4550854b0107020c009807f06e20d3422281e503d603c42208a0681070dc4009807f069a1ec4223407f830e180c1b9818701d2037417d801306e2020c03f8493091a0214c17855c810b021417d80dd01d2061c00980830c06102c0dc80a3043e183427440a386e2101c17d80dd01d2061c11d8013010601fc0dc93fd09a22c1c0518b2d163a0bac85340838c060dc414491ab010601f4043821704a324ac496802e80ff061c07482fb00fe157210fc21f16222dca10fc21f161a1814587421f8c12182c5b8407f81d208ec0c3860305f602142058351037223ec2038251239e0c4c10f807f0996032c036421f86e2586410f80f109150c4e49e893b124909461b886f92c3208b4009843f030e180c07482fb01e211a42af91d3110e1a4c225812b070d08ee009823a830f0dc40c386f504a21e9c38c42518026061c11dc251047603a417d80f1140e1464501425183d61eb4225423b85f603a4506418781d20bec078823b06d2061c5ae8b790a8e2daa0c3c0f1080e23ec042840b05f603a41b8825127fa08ec1b486970ab606e41f9831308662cfc5b68b6f0ef60e1c0c38087169d10ce07882fb01d208ec1b4983508651a5e5ac8b730a322d9a2adc6dd0dca2d72220c6971405061e57f8b6b1616061c5b7443396be2db428c8b78870f03a407882fb010a0dc409984330d5d0da61b8825101d20bec042835111f6101c07883190dde562c10d8719088204cc1b488d309150da603f8a0086272cbc598851916661ec49aa423b802610fa0c3c72106261bfc11d83690e2622cc413921d0f8a1d8c0c3838684a3101c17d855b01d2004c47d86a101e21ce421f82510a8e283a350c0f10f421a845948b1f16562c9c3bd90bf0a8e1d82350c9350d4224c249ad0a724f642ea350c6a1217124c685f892f941e28443bd8a0c8f430dc437787b10e311d863da8b208ea72e4c3058c248ab70bec00980f10ab6112c0f581e50d5f280c9aa94ec8d2f146450646218f0e1df45bd455b85f603a4310948b0026037407691a3015a123407482bf0ab62802310c371063202141a884410265094659f825116d9157e53e8b548abb2824506860b13f1156e024809b00fe00bc10d80ac8a93180c2fe8c8689d326c45a842fb80260bec21fc1eb2d350bee0a980850816101c17d95b7087e49f2271c2030dad122e19980dd01da0c64af196cb093a127cac384e8887f054c17d8371271204ca218c153175e60ca1d3d0a702ce057c76f42fb880e23ec042840b08664d5407882fb0afe0e9c2a5843125d220da218caa70757146456543a7a6aa29ec55c8abd097e160429b883715760eac5bb43238916123c2c042fb82a656dc19191c305f50c8e0ab91290d7e1b343a983231542153455d43238646157c566851915510c8e50f85191449055e34b81571452156c51042fba4c242da0abc55d0abe2aca042c371002611147ea840703be0794adb81eb11f6055cb5b870d010906e647d8013080e0dc420484451faa07ac0ef81e50e1a5adcadb808502af470c0dc4013802613440ab408595fa371a009c6b106e202140789619243603a48d180130a9109461d48b2082b71e045be414f96d62db43bd8b6e810b0214074814f26aa09440ad8a0c84a303a404280f11405056e28c815b010a03a4503415b89aa055a0a7c7b5029e0dc4078808501d20ccc1288157088604cc03f843100260becaf182010d5e056a17dc92f0a3224da0a7c15701da0dc42218133010e01fc0a780f1010a03a43da82fa829f0c6438383730c5210fc3108201029e0aaa17dc3710666094418c8b5d127a2dacaf1850d04022d8c386843e84a324c4ac389350a1e143449f83231271053e17d8250810b0e9c0a9840701ba56dc0a781df091e02121d3c30902a60e9c00986b108db11b4773815f1e6511b60b390b8874f03b405642ab840208ca0dcc1b902ce2cd20dcc35506a233dc0af8d10818b05647ae408582a6101c1b8831901ba468c0628b65010a3f520abc40701d2055c20d8a012e1a0e9c53c415b9b9e3f520abc15701d20dc48df8013080e056c0f581df088656dc85f82ab0d623ccc80085952949056e1b88157080e46fc07482ab00260c2435886ab0d663ccc3b08be12b6e056c4fd41578df203b418480e9015a03c42368013080e055c3588f3303721d84354981d217506e6adb900102ba28020abc6b90dea03b418480e9015a037420383710632028c0628fd5010a1ac40dc4085ab6e053c0ef8157010906e637a86f90026101c07480f101da11b418480ad0146138c07680e9015a06e239ccb1f167a0ea45af43bd877a42ea35ecaeb1e7509c6138914a8d3b5a048614697957a2aac2b08a228a9306e4861415b82b65b4c773415b82b640040b08fd082b7056c0aa904c89c7402487b815b1e75112615390c483735a0478e40138c060dcc0094157892e4ac2051cb571676))))) (q (q (q (ReplayFast.packedGroup 6 0xad62fe84d50442020427286d506961ad431284790c5a14246518761056a339c3498e26856b334c1a586d50a121a4c7008f0d061e456c15a8db0861f380401b84b7061e348c8fe94ad2d8a22fa349c05505a2150c37182f504b61a4a3b0cd591aaa351c31b96752f0634e2349d2ef0fc21f9c3ea81cb114a260c3498db3253a36b2349c7610c6e22ec3b18d27246e1a4a3b1c77f2d111d867158d1d0842012485d82b51fbd1c4e1688a5e8ddf339c67986cf0d820d1c19e8cdb088e1d4438946e380aa0d1c1a4833d0696203440581cb226e4bbc05e95a51c5a121497c45fd89ca0d1c1a482e70c3e297a110c2211b96139430f83470d460d241738a4505820afc1b2c17b27110a1e1608a448443020437780431fbe19a42dc8d3f09ca375c1b28dd08103139412982870f42139419e8349050e0a3c1448043068e0b9c360831d063e088426a8081010e1c6c30f958514d2147c4f3422184420d2414384e5068e0b9c2fe861faee636da2fec33d06920a24272861f0d8217f435a86e317ba30fc61e82230ec11b8e1cb820706321ec43d1879b0f5e30bc6188c43188230e41ae86e28bfb1a9c90a87628443139430f8349050e094c1a382e70d82088435392150bfa1e846db97730ec730f45ee8c3f0cd21d863028c3a8bfb0cf411086a7050e1b0490a84e506920a2430f828f0086094c26a80811b6e0cf41a384470d9e1dc41a482e72ee617f43b085f51c5a37e4210924c8ec325a44b5890c8443139419e8349050e0a3c1448043068e0b9c36986c10daa0d2c18f876109aa11ec04085e70e361424b1a95a104421d8cbb9896f12ce144c4b247638ec637923b0c28709ca0cf41a48289068e0b9c3b08db704461394bb98a448ec313941298287067a0d2414787a112061d843b1cded1bc259646f447619206209c3b196590ec1209e4818349068e0cf41a595a51c02170454a47c5acb2351a3d0cde50bfb38742fe8d4e8c17182c6fc47398956558a389c4210e8230da143c4e50c3e189c31886ad0d460a1c13f8349068e0b9c1a5831f00da36dcbb988dd11b60884522428786920cf41438903068e1b3c3b8825305ce0d2c39c87132b4a36c4baf8e008e271c4c3b087630b9217f469c47638bfa351a3b0c5fd1aa91ce66f68d9f1bc237a42e48713957e299433b8ac48c3f187c4af46ff857e2f72377c0432ce51b8602e97b08d7b5a843e946a58c6e375a2fec05d0a8712dc168942e86c30d8437044e58d2a374434f85430d32139434d86bd09560cf41a4828f0da61b042fe86a52ac617a46cf8cd70b8628ea352d0b30d9e1b041a3833d06360c6422387511bbe1d043068a6e8bfb0cf4360871709560d2414786cf068e0c642fe9563088e1d443528265147e28bc5188a4107621e2485f45fd8da61b041a486a10bd217f436446a599e6182c66d454389ca1a6436986c1067a150c34f86950d361a946f48de50e2e42cc2f38de10b825c7236ecc95157e295456083070c121b22357cc951b95150e2a182e90da61a641a484e50bfa1b0419e86950d364e2438b86a50bce1bbc14486af02f205cc36e86c91b951b766e5938902a609746d38d7f2d063582357c2e9067a0d2414486c10e2e1b3c1a384470ea21abc364825d0dba182c6d146ef8d820ba43678347067a5da422387511b7e182c6ed46af85d20cf41a384471c46182c6fa46a5aa721b4c36086ae8a87139434c86d30d821a5434d93892a72150c35286af920611ec2f482232ad60242352cd5d1aaa353c17486d30d82179c6a386a50b8205e41ec8a89084e34c22a1c33d0d821a6c38b953927121a54174803f01364d0ca3c86af00c632443468e2b121a2394482878311f9139634f8db70d3e1a5434d854309ca37441a48347067a0d2cb908ddb2d1a361236ece2304ba36ca272cdd10d9e1b041a3833d06320c7c02084e52df604ac27580f702a605dc3a784470dba349c3058d0e8dbb02a43ec8d6522ca376c39f97148a871a6c34a869f0d321b746e8833d06920a3c3778cd31bb6341c90985430fb51bd62dc8349068e0cf41a588070b86170466786e519b91bbe6e585b90b8617046cd8dc10dcb0144b3946dd8d3e36da364ca3f147a181451d46bd8d32372a352cd5d1a8e350c2e086a48d5f1a6c9a186c10da622442f393892a720cf41748c910d920d2c04d8347063e00fc031953b0e561b3c3a791c30dba1abc6c686bd1c091b767118d8f0d7b1cfc213898c8d5f1704bba89868d4b1b3c3608347067a0c6c18c83970e82111c3a88c7118a60e6463046a1aefa0d241a3833d0696201c12e8cce8d2f1b4c36097810cd246342f64693809259ca306ca7507322a02305c42114dd15766368789194d151e55c8abb0ef62af21ebc06701190f0e854829f1e31085e01d920d08bd03b632e97b28027004c1ea83d701da03c410b41358e1204d2076c1eb0f6a151c00983d307aa0f0c07680ad0b4a15742f7c5392e491576b1391e68ab71dec521454b8d4a17ba2a3c01307aa606a274c77b14b5127e206838c8927131c041448b9e920a7c88e44419e5e1cfc795443fa37a0a64781443382c65b42218d3332075101e139914a87572bacbe086bc870f1e1c3be8c2a86d3128c24e802e8627584c862423ba57e46f209ad6b7026906e611d8ee702c63f4209ac7070e1a055c6b88e13026a06e217dc3552561) (ReplayFast.packedGroup 6 0x5a844494387867a0d241a58347010206f40d7828d0442201c68b803303ba0e1c35796571bf90e1e3268279051a088483b86c10da617a468b81bd01020bf43598e23067a0d241a58347035e201c07380110d9e13943b881dd094e11bc23591ff09aa0a046c7961f2e063822146c26701010886040827905fa06f40738053067a1b043598717060e0c24272895f03ba18dc32681af0da612d42fa82210bd2321c26a92d3109e229433c85f5051a170ca2e8cb30e2233ca146cdb30e2231ca110c1dd0bea12d4040827905fa06f407380110d660c1c31b864d035e027427286d30d9e37cc110864b094e16e43e585291bb618cc6c18849109e072c45287bf0cb619e43bd929e84f302040de81af04f246341c34279837a130c27281dd0c6e193404081af013a1b4c36786c1051a16e42f485e708a2129c0288fdf04a6192c25285290c6615d431282788c6718dc6638625812a5a84b964575a8be360a2a4c0952cd50a3619e86c101021acc38b81bd098613944af81af06920c646de828d0aea152471193d71b6515d66108b8f17ce309c2aec6070c65152604081bd035e0d2419e84c3063236f414683470d9e139435987710a9230945f58b930ea618ca2a4c081037a06bc1a4833d09860c646de828d0d821acc38b84e512be077431b864d0eba1dec3c085490dea157464384d51975157618d831920ee345c704803517ca241cb99859f0371152636086cf0e9e308a0dec1dd0102139436986cf0d820d1c19e81bd0d621aac359895f0ee21c5c2a4971f2a7217a448186250d2e1abc60f8c25184219dc3c18bdf06062fca2a4c0810d56374404081bd0d621b0435581dd0da615d42f489030d5e152439d865b1126211c6e595570f89152604086b10aea06f435586c10da617a448186af03ba1acc2728697060e0c2419e8717068e1b3c3b883490aba13542a48dca8abb32a4349855c8d2f388cb2c8e048aeb020418381bd0d621b0435986ab0d9e010c1548df30ea211ec6ed8dbf0e822a6a2b8c33d0d821c5c5cc8c351892312c62387830c12388a2a5c8b7130506f62a5975719a602040de8575044216e40ee82b5037a15d402880810d620cf436086b30e2e1aac70b8e2b08a20d241a5806d0ae224322bac0810d56152c2ba8625a18a372468e457581021ac42a585751bfa2c6468b457583ba18dc2ba919b1b8115d604086ab0a9633746e48cc6837b020435886ab0a9607740de85750d2e43143128dad1aaa4d2c68e469781021ac419e84e512be1b0435987170d561b4c2f481dd0a9606f436e857586920d1c19e834b1c2e37f44038d1711c641da0dec0810d621aac35983470d9e13943b8804f094e114436086d30bd20d241a3834b08d611bc26a84cb23fe01b464c857b121a027c47b81bd128a382470685c31b55152e1a4834b2eba020435883878102139436986cf0d820d241a3833d12be0e1c66e8dfd0d561acc40e85e71bfe1dc438b8e05051a369c9eb8c8704c20c2415784d50ea21b8a1c3c0810da61b042ba82070a961aac1a4833d0aea081c146803d0d820e1c38b83470d9e13943b8895f03ba020434b85c5190e2e2c60284d506120abc3128e2b0ea209843714697807a59dc70b457581021aac34b8575103a41da34bc81d1b5918963558ce68aeb077404086372336207466743878d660202110c0510dca0c1cb1a41dd89ca375a040c34709ca020426183490ec20d1c27280810692189419e83470aea1a9c0ee844d0d461b0438b86cf09ca1dc44af8db706920a3c11086a10d2e13541c386c9067a1b0438b8d8f1c46109c5d246979b6e15d4351833d06920a3c11086a10d4e1b0438b86970dde19a45c346ef8da60d241a3833d0696152440381011a2d1a5e2ba86a3067a1b0435387170da60d2434b85490ddd07762ba8081098613941a483470eb207743b1c2e10195077625484c309ae0c6418f81dd03c203dc1a483470ec30044170917c8eb302042728349068e18942ba86a3067a36dc1a4828f09025dec3508759070f0cf41a485750d460a3c26a86c10d4e1c5c1a386cf09ca1dc4334866717122e441c38dda8eb315d435184811b6e15d4351833d06920a3cbbd86a10d821a9c38b84e512be1b24377c30f0ae9088611096728dc72e945eb877f0f121e2c65846d580665b322bac5751ba11a962c696028aeb15d43529757013202041a384e506920b84a9d8db70a62375c66986bd24251a961a484e501020d1c170953b0d4a15d46db831b19a6341c6b29213012a5ccc3e995d31b8915d6040809d09ca1b4c3678349068e12ac37182e10c961f2c04084c3068e13941a482e10196039c00894a9028a1b3c36a853f034215d42b785771b0a334c255808129360d1c272834905c2039c00894a90986032c19e80b119221b4c3008db70dde0a3c6e58265145a28c451e8a43083e19dcbd48df88ddf12ac360833d0daa0d2c23c862d09fa469c57846e386920d1c31246938eb232e2312c2e12a7502060408db6844319a47ef408189ca0884040977306920d1c1738dd70bea299a305c0eb012117f631b86551126227489b87dd22ae000405342b5ae9a260a110c4e506921b4c300408181021ab46e54081844202041a4834709ca0b9c19e85fd061e1ad415a862508f2111c3b0860b19da0b44377460b8d821b3c3a886930c1638b2187c6a31b95)) (q (ReplayFast.packedGroup 6 0x11442298f53235a17044e189d30a3e144c48d94f513712c4e2798b1196061144587d1c31e812c0e5818b01003200840f384d501152c0e2288b031602054c050849d091a008424a84d708fe443458494431f6e2c3c85991591172444c3e9869502ee43e40544b0f88a24434355869f2222444caa5853102d2403a584c45108a6141488385010b1226da581cb0102ee2c0a4d7c5f5135d2c1e279861e96072c0458181e70b3e0064010808901161e74229850511a223f428b88f09607123424a84d700762c040a9801908a6008409580890f3a2c0c0639443035e066c54a80ab0fae20fc96084eb16352c0e01d802d0032008401597df152a02ac3eb883f2582021604295849603114400c8453005604acaa44aff898e027429b982a8453086c114802e95fb01942844af586864842562d3eb0a452b0624897b4957f00ac0a583cd02a12ade9cd92048277164409d4ab581f65b0407b48bd809a0cbc15b817711792ace02a932e955b14ac2c5950e955314c4a844aa78f4e1392551c5372a492a5685f829b21652a2677681591e012a0622a981694ff03f4498958a8c7f0dcc4ad80fc893f5734a46885082af07cc0ab843b093d150e14f854305a2000431f4a7dade24be253cc4b525a110561bd841494eb1e243c18bda81af027c03280d694df14e426397a28c2f185ca9f4a6989be13f2533c40b0812032a532c7a923c90c161ba8305088d0436375810c947b1a6c34c905b0b82419a4ebd81128cd1b9e9d980cc84d31b9c1068268923b275c4e2851f123928961b683d3088d288690f96408ba312b42e84a0fa5de0b4425e93e2941b0264b5f4a0b883e05848b749f9852e3c624f8d53b048252aa4f3c2d1218d10fe1499539047710fc11d8f1e926b24d4870829d1e2910fe11d843e9277011493f4939927624e24e5c497091e135a4ddc4f32a1d26c614b8d62934b00ec6bd9512882b090420a49878b8a0974388897b8c66117a46ec03b2a25138e3a4874d266e178c27c84e311b925be55d8ab90f122a1a4b5c5f5193925a631b87fe92cf4b349bf496584ba57b24b1c7112cc5257e2ff824d049e039a4a8c5f52a56360a4a3c75d14852516388858f0a49250e95b92789283016c9af84b30bea5d0a336c343067e06ea331c6630cda129249fc3e917d2429a49dc93b17ee1dec5fa493b8f061dfc6144939985a2fe43c48c2a9263422c07c492da8224bda495c53b2a4924961b68375046923ee313808c91c7236c15b80a291bb0adcad948db8e921d348ef48d38a561cfc9c548bfa82e475a45bc25b006a1b4a459c7291395221e1a6833f051d209e20581ba901b14ac25c944a88cf129c233480b856602d2403c2fd22f91f7e29c814a8f971cfcaf491c68f8b13acae847a18c6e50ca2fec29f0bf91d8614c825b2ac91d669a4819502d2125c973443188623bc23a9c4ab2f5117ae14f85eb20751c4e25f8535094917ae2f5829720461a542ec90390b72178c81a803b08ba210c41d87bf108e1c4c73a82650c261c443a8c6a7207d1c4e2ec903d1b0e361417480430ea2560c7b682e30e251d4681c903d0b7254fc2fa936f253e144c26a8ab68bd70a6c14b8293204640cc353903f0b2a1a8c81c86a7207e1c4434a903d065e56cc11885eb231e5504bf14741af2206da37ac055275d1bbeae6936525fd1b9611197588dbb1d1ca1384f3293d1b4e02a94c10fbe455a367c04f2b951abe29593050e7e162ca2488988d4309845c146978c6e4f02349c2a5130518ce9b188428c4b129c23c846a8c3f00ec0ae85758a6252422b8c7472a1113961bc871688fb0cbc0269686882b1054b2f43e3808a60644a1438787c620da1a3c1430f49045e08b94ce861f13acbdc428581f203f4197817c84e709cc0338065050909ce045808d04e644d2185c58f2e7109e631b8922844318dc25e87c2841f0a94a80420b958e27c455641dd8e2214041308bc4812711f404941bd86920cf4147966881030884105830f037a02046e882991b3506f60de86a304f106f6040820f051a06f4040829306920d1c19e831d06960c64185862703ba08da185c08105260d241a3833d063a0d2c18c822f03bb0124b9041bd83ba02041498349067a0a3c0de428d81020a4c0218fdf04fe09e66e5820b83ba0d241a3827904421a541708dd7041654ec8ac8d3e84170204149827903ba082cbbc975b04423704050976d0c060d2419e8319051e08c42dc8667271a054c6b7427983ba36dc1058081041f0a7c6e8420b8c060d241a3833d0696082c1079721010207741498349067a54e414781bd1b3508860ee8db6841f082c6cd919d1a0d082e10581dd01025d8c6db420b84425d5cbbf8603067a088435383470d9e1a543b881dd01020a4c1a482e112be081c144831b063211341f48667041609e430f420b863215c4105820f172909e630182210d2a257c0ee833d0692081c14486c10d4e1c5c1a382e12a76335c36442219ba2077404082991b6d07761338d0701021aaca1486ab1ba21acc35586cf0d821d3c13386ab0d620204149831b0632366c0de830b07d2341c1538dbe837b1b4c360831d063208bc11880510bcd020604081bd0d5637420dec0810d6219340de809d03ba020427286d30d9e09e417e83070d66039c008828d0442388c68b8095070e0aa46f9864b1bea129c3e596f70a52) (q (ReplayFast.packedGroup 6 0x188c3fb45e78cd2179a40cc455133e20644a747898f12028a4c8c9d328a926364aa8991131a1df44c249818e121c9c04091de8bcf115422886eb0c46179a4bac62d134d1f0e3fd87c28d0f115434344499e32112485a4973878643124b0c62d11d125564aa89e10f0a27324aac78b0efe274246dc8db13ba1e344e64931abbe460c07e42e588320b9248ecf9313ce42a2471c8e321be109c82548e38842108c82046318c6223a23c4c78911f9236e3c4878b13911a1e34385f891b30d048cb48078e121c9c8ef47f788aa1144016801928ee1bac2f646ed933618144d142b19a023c6211bc97d13461e244d34157ac5a154a058c15d1ffd028e22890c901461ac448e80b1100e1fdc0ab906b1d9e028c158802d2166238c8a890a32b66189c64440b18d46028e48e80b101463d4c11b86ab216508de3fb80b10146391c01b8f4f123a3d4cb6686951ea9028e3fb891d02ae1bb485990d7046e028c767906b24ce1f243ea94a0846f0ac454a88d881471fdc8b58081123a0ac449880a3046e236c36a86951c5d24c601d85b908ba21143e892411d411bb648e86ed0d564482376c91d0d3e1aacbef895f0dda449248ec451219224c458c891c92a7061489c4931923a0ac40588451005a00647a089310b7217042e48f4f256a3c4a498c45101623d043fb8e47006e117442287d108a202c47a087f71c8e00dc0ab827d1e0124760588f2321660a7c15888d892130a7c86d48e3952a42cc158815711c642fa3fbc8d50fed238e225896091ab135447447f78fee123424a84d708fe274c468c45311fa147c28988d129ea23c23fbc02d00320084015958485630ac405881571e02238c27988ed0fee391c431c0372d9209f23fbc2b10162055c780859711c613cc3fb849d08a20064229802b09fa24249ba811b11aa2a2449893f102fe35ac789803d08b6218c41d8501226e3d24a0489551dad24260a981711dda48bcb41817f236a3b5a158c7f705622424275849d003200acb928171079203fa484d7eb11c50ac6484895311c61fdc14991fd11d213ac48e8e71056211fc859901b2bc245ac80f82b71fc9247614988e329aa1f5c38e803b0fee0064015891c9213238c4848155115925560d5893092a73e74484829311c653543e9913700761fdc9cb940902fe3fcc498c49d157d247602d8073023624c2158c7f70562238c0d78b191d9d246e29896a0921715e48d048d78066235a3fbc90b21661fdc149845508a21ac434f85f911f2246c88685f52225246e34f86ab0d6202c4bef8f4f1ea659647aa490ba17e02c40ab82e90896242cbb38f009217055c174844b217e1144485976720b5242e0ab82e9089642fc149803b29aa1f6c3e987d711de44dc423871d107e47f422e88e5083e242c47490bf02ae0ba422588e5083e0a4c05884550042039c16482f32b1a41b489588f90c0e419c23f92991d01242e0ab84511eda23348368695147a41aa403c0b11e451fde0108495100d02c60ab87f7121623942468019016202bc9f7957292171fdc48582b30576246a485c48d003202c23fbc2670fee055c2468019016202bcab988e48fef242c24687f72ac642fa3fbc81d0fed246e85f87f7a166107c3fb490b84ce42cc48588e321b641f48ad8ea09217242c85f848d2f51242e9c481572a72099cab990b32ece1fda484c157207d238e22890c88ddf099436946ed8bea23e20abc6ed02ae2474228802d00321bbc4718993135e12049aa879d0c5225cc4a98235130226b2471c4510dde24743768157003200ac471848112aa242428d851d13924d5407e490988a200b400c89190a3224849aa879d0c52242c11a89091302246a4aac451123a1bb437788e30902114ca7a89550a1a143c31689c892ab11440168019136e14644de93550f3a18a44ba823512aa26e44c0c20d2129238e4cc850d0a362654ac3890e914f146c28e8bca8ddb167c37686ef82ae13cc47646ed88a6141422894fb220d122e0bc94a8846f33d476788e31d21055e8e186ed09d6114400c84530056461c27e86f70de61bec4c093750dde08dc0ab81eb1365055e48e803b08b621143ee845329ea1234228849509ae120435886990d4642cc4d9842d03be1dc445380a702ae122a4d9d7eb07e108de85f8167046d1bbe24e845100561bbc0ae900f0296511c0f08b089303054c0bb82370ddf24742288ebd0066127424a86ef220e167c2be8fb711724c9a11bd0bf005a006401d845b108a1f74a6f80ab05260a9c11b80a320f11bb648e84510032114c0158f411c8e016c01b86ed09fa4dd4a13811b252d1bb60a984511e822474723803700b613ac22984fd01d605a43769427305a3bb441d8f490a62211c2be94911dae538c28a8513124124762288453160624742cf85051366470c27e8f49160203d4379850102ee07a44ba89bf217e0ec44c049b396022c44229891d0b3e141400c802109e6079c4d4808b011224443ce8517136524765818451161e470c48e49af935626bc4d949d380320084aba49af88a6147c289891129ea26a248ecb13091a125426b847f160600847a7891d135616247a494431dae26bc34a8f530b8226b422c9177107626cc423851329c526be7a784551eaa17e44d7491d891a125426b847f16063d3c22a80190042577c09589d301121a5440c8f550bea24724e9cf4f08aa) (ReplayFast.packedGroup 6 0x3d0a594c5311dbd2c9e3a190ba964b145c54c4b238a625ac21c5c16d07160532590c01529d1279e32289e689db13d4276888c963f10e4bec4b1d9d1e06bc7c54b1b9fb6511c8474b139f0e06bc7454b11a90e4a8a587ce8b27024262584d4b502fe15fa581d31525052c06a238eda95ff511c7eb4af791aa429a55fc1672e0911de02e9137108e02f423b9408954f1f549c18e82952b180c132879a920b16e448246a1806e1a82544d20b094929969b087ce947b57143f044e789f225521b4c4e706d126e64dc8ffa941f57e469549f18b8224424e9c4c513a5279e29b84a493c3112c4e28a8293bb0bac61941c18382148a4ecc2b72c15275e0bf90ab28ae3f9a4ead5632171274e29b8649094927463fd9560861f0c3c9b349cd835614e4b99952d275927261d78f0a938b268c8598423214d270e1d78f1a937f0a8c3a381651b4926f608881509373034c3ef90ec936f13e492192ae93671d1c02584af29fe11ac27585b9250e4d9a4c7c747131d1c16381870508e126be27588d2935b13ac9b349ab82de034c4d4d3f112b1269e74594571cbd268e20f9270818b0594062499b82ca05647324999813250c24cac0f1046911de0bf82c908ed08a6394853e8033006411440d78032035a4c9c01915fd198e00c8662930b00644eb48b3803222ca4c0c01926190f8e00c83e28497006412541178032045a4bec0192ee125de00c935892e30064c0c41078032041a4b2c0192bc5258600c915c903f006440f40ef803203ba486c01912191ca600c87288e570064395495980324eea4aac0192749254e00c91548d0700643414573803215ca113c019044d129600c84a481b7006406d402f803200ba271c2b709c619ba490c419123315dc3d54915853e40c2488c4f308b1243e29997ce920b18d432a4901a6124b7a1c9c737072523f612e930091f300f44b248f5ad0240d2478c7d1272523b621082f691d31cfc3c748e5806600dc77b48d582ce4a5237dd5671f9908ce119823104061bec36b481182d256da18bc87510210c5618a83170f7118661228619239d19b697e92bc866b062425d815d227106ee2f594d4822700640698047277e052c9f881bb0cda04240899375066a03da468cc9f0f063282460c77f0f062b2a40cc637141d201e090923525211ec602e84b7275600149cb424f80320924127802e8f5b006420b824a8f57006492f981107191e9e29592b28f373b2412e8e8e8f33055499d94f88f03609c85946ed82c623047e646d98fa6518a318c05b0c3b14aca1c45f9aefa43ac1328261210111461ae84508bcf0274171445580661e64bce445382c6254a1fac34324450d861a28351088d0d7e0b9975084d3445c88a90eb1f723d0c051c29f010f0b4401d936c810b0d7c134402da81a4664b21401991d2135400c80a3010e1e8c1fa401980320214472802d11e9021604386e9010908de1f291e4810b021447a420d853a40ea042c01911ca021c3c28981120900b63c688fc80571ab4351875480430d141a884448033021c3d58087010200643798807041a241200cc8ed005a0064010802b010a2354ac280870e4e1c2422a845301021b5c37488d0810b2414042820d841a235447a420d8146021c3c088fd12c22552042c087005a0064010802b0f5a1e9c04240879202179c0438019004208dc044808d00de561c2fc861d0f5e1ec41b0862d06e617c436c86ed307625644e18977130a08f4303820d0c611bb60438019004208dc044808d0c3a18b4abf88ec8c630ec4b56461d8c6223f22fcc0870032008411b808d0bce23e422a861d0d3617e2318c631010e08dc016802b00320084ac280892b0e144c4784631810e0064010823709aa0232314cec70e8e3aba24ec5c50b9243c211bc901046e1ab4a2a88e883d707ac8a2449580764f3a1b0c6eb0032008404680890c5217c2057c17b015d021e480863104a6114c11b86a7010e13542ce850506c111461d895b086c308dc3d78495121e23f411b87b50f5e1de422a8451103225f44ca850f132603c48d689710dda0ec41b044959346145c4ca448d86860d4c1474087846e123424a84d7010e24443cd849c9223246457b8921122a266448849219242266428a89aa924326dc28d89a8923324644cd89b70a3e26f248cc9191242144c48a449d893a114c24a8505022b142408a8580810f123424a84d70c62021a4cfc06f0901266e28b851513912666288850d12311e6e3cd83f5805a0064010802b13310e1639083f5073e0e124ccc8d12b09021e043945493231d1c7984713835e27c21ddc4530e2501fe1bb807e876b0ed41dd498d89665b5a4bcc03b08b925d61f28a6487fb0ea41fe495d8986523a329c7ad0ca525563748aa6927711ec49d42378e7608da4a7c12d2d79236e03591f88fef0564b41468782ca58e230dd6fb2a65179e4808237814608dc46a802d0032008401588fd0f0e561211bc2370dbe23a22aec1891f9908de47280a3083608dc3ad877f131a13544d342378146106c2ae82370aba028c26a88da8abb179c2ae89a70c5226422aec5e712ea179c4f0861b13b247444d3879d12f22754016801912ba08d42ae461b8c361a1a3c4c62d2bbd179e3c480a30f1623544aa95af1332253c4e185e70fed26663168998929f16e44ac802d00324744343823512ee15744e247f7a3c2)))) (q (q (ReplayFast.packedGroup 6 0x44a6f9c41b03d937c616b946e9bdb405c2e28fe09bd3068c1ca47ad8e121eb26f2c0372cf137860c0939d27bd31163888c449b9f373c8384ac5ab9a14045624ddf86a659926edc40f18812c2627593368fdf05940af8fcc8cf35ea485344898a62025431b84890fde508c45088490bea50e49b78679001213fc3ad8b088fdb1f543f6966d28a1375e99b8e8e8e6f1cd439b4c41871e1cd4620468b81f25d3cc09868a935314e44d44dcf85463c0a6e5c88925d5371e4cc88489b8b48048bc4dc18e223c026c2c2a71b0936fe975852929965fdc9d84c91854e32426dec2532d4536ce0b88a00935714e44d54db1871248026d5c17f2a511cde39b84a4984f0cbc6134cb99972367240ad68b05a2227440a9248956f05942c68ab69b47131c031809d09624fec8b991a305c2486492c824701b5367e29c94749b3709742e1964a956f061455b981e844314c41104d1782ee345a6c6c52b1935361e071802e9b0b247c2438c909af7010cb2a80889adf05747f34d6badca50326b2c29b24d9345e0958d1681bb037459040a7853e1b840534d61885a0fac20897d89abb0b447904d598a623b92457c8af21c23c7a6a1d37514d203e2621cc4326ed1b8637087d2947b00f451e88cc9a7f0b44be94d39a3064d548c7917729cd349e2e193049a2f0cbc5bc4d118dc220ea628c7470a6226643ff884910d23142687c1991a0305b40f944958b82125267bc03b259133ce095953499db13cc0ad4cdd8a62326a23bc4b708ed336e01c95ac8163059c0584cd7a646555a65fc8510fd2532265ed42b015132ee9af936511a932e69f892032c8900b631b802c921b12ccaa3434b86960d24036890c996f2f747744cb5807a32c2659c4f327cd32c6279932524c532a604c892298bf208c3f04c4b9896607a437c4f3281a21bc62f4ca1a53621a264dcc4b119932660198e96992f05a40f74c9584ba170cbf8450ba7a6142a5b6d77d16d932460b3952711a931d635f97f2829b065c1c4814c98e70614b1d4c6d82422252631d45f26fd318631b974887af473c30c83d698bf14ac2c487470a9d31762958b8a98b300cca854c57ab92484a440c8812c05315688085c3211d314e0c0964e98a32c8c9f08554989f4fe4625c7e904411d5e3ab89570bca11ba624c12b169d311e13791d929ed30c6baa876f0e6212922b4c74318610626beb9167157d030625e81890ad222040604c43910215a20a6c16d0299310661291af187f027c2524c3dabbe4cda61dc0d1169d30e60bb812b2d45246624b891892030564480479baefa1e6a4a8c4b512a11bb605086ec986b058cade4acda2ee2b324e6c4c71399138ebb584e285f70d2417d4921813612ac341869b09921a3449080ca926b193449a4969812e25a2142c04d0509282e14d8a0a87c7019c1f14221812e088217dc35305f525de04f89768d1f12643474c33869a01b2070c0e1164130c60b39508985f0d141aa828e93bb59844ee8ba297af03945904b79964252fa274ca5709d22962283c32907d1045e08b850696971c4463a4b498b2a2c1a551c53515452b368e8918f04611e3692682f92f2e1e34566401581c20054b294a478742291a545cb4b16921dec5a348c1ac122304bcc8a8a8ab729042ad8a3e960b2f5c5828bca8c4310643d5415b807647ea0a7c14f0c42056c5bc460d874a1832616ca9b15321dec54e4a6d8052547a306d0bf075b0be4b0443a1875a0e84a7243ad94da0eb453b43a5874a18341cf83b114d92fa685f816702be3bb21dacc2b17d20ed462883a118a930ae20d8c4f17d1309e069804d301203fa14ac2952169309639b838e979b2f345d14c23aefa411205ac04702de02d2524c41928c9291e5238a490732292a5e6cbcd0efe2f3a5cac7431729307e3eb871d29811a1e3a18687084605fcb9d83be9817511c730494b82ba14c44a54bff82423bc25fdc05522bd1d063a080c697f314c4a0d4bf7807a50625fac531171518ce3ec9165229a1f4c42c8163030a12ec319931091971fd43f987ed226e232a2dac04111d9009601285b48d4b0d042224633a78e1a9208cc0412946046222cc5c504ba13cc388863308b10496026832f02ee0494a5e4b6d96da39025f9c16729be2fbe8b392fe97d7059c0ae8f5c89eb13d4bb74be7a5e62f964b8828897bf14c40ae94b297bb010c095918502d254a40cb8d6a920312dc02e89008abb06142ae4bd3ab2e26825d7c15d24c92e960ca8810973b109c2cc81d297335e3ca288fcc95cf09845734901830224025cac5952c552e4e0bf8b8d896614042c496029717058cc054b83851628aa5b6cb6d04ba38d25c0c0d501a614fa476c09f01a600ba18bc4210e86165438888ed062e1e52403c26502ca107c4034b7dacf6429a5bbc59702422b8a5b9c01d02912dc6388954296df011c8974b6daefa087a5b4d11b288e40725b3cdbb16812d8e04f80d301020144154832f16825b2c2ea947296c305747304b5f853e3a4a5aece9305363a525acc1f3082a07da373c24b0dcd2d56154930e96a35a8c8534b4f865e05dca5f4b4da6d612925a1cdc921892d0692192dd2bf5138e99b84fb09f24dac25685e309c518be317917c967f059c0ae97f5216d2cf614d90b4967727648534b35853642f2599c7d5107a3ac4598c15328f92cbeb2290a6965b04445784b2b875e) (q (ReplayFast.packedGroup 6 0x8ec49347619d0a465c746803122a217f2233c4bf0b3e1a8c35697ad1e06216c23387611e3d119e2cf84bf0d5a1a8c23c90b3088216542538997190a1ca48a1874f0de6119a42dc4bd1c72390c723863705324be4449913710b625a49fc88bb0a522d6a4e7c24f1636273c5f688b7201d2fb6bd68bed12523a6a5f6d7ad1d25273ebd691df1d0526e601c84bd04c21e844e78bed02a605740bf89b8a01f57ac8564b1ba1fe2c6c45b90ff16363af6af58f2896375eb48a249918b2a3c4a43ac033234d093e4c8824f0d6221d2588cb1b246a3a2243acb110d5621d2474c17f2f7a403a43ad0911b92430c8b791eb0d6643142c48637054a170c9ca943511323af443a87110eba23a28f5c5890a5647acaa5955321f147ae09585890a56168c976817f101145be8b79102a12337248394b118ab21aac8488dc900721aaca2380971622442480482a50a62057435e80aa96231aac5884b3f8072555c2fa8849109e1f543df97d70156169c85f4b118072511c2ac90c50c6e0a942e19395286a22743ee80ab02ba2cfc5888b60a12341dc6e4909116363f96298954a849f264404086b1049d3a464899488849f48bc355824e8bbf177c27d95ce849f3a4402784a7012e19c435997e7049e11a423584fb2a7e46c43b7874f2bae30b47f2509d8c6e4832127c6b3012e19c426a84cb213a093c7f2859511e630c42a391eb0f19486602e84bd012e3b1c90c8ebe9fcb3b2c89082792231093e33895570bea3f94428809f01a61f445fd91c50b2a1c44655824f0bfd4716762852b2389427683b958121464274926c52b2a953a4625394470d56167c35997e71d2200e47f2924d24b246847f6525980723b1c5b08637054a5b3a926cecb2342406a7f2c0392aae17d4424884f10a21f543df87d117f62d8405582a50b4e3b3a748d0772b023a447f2923580664682574c5f518f2322c28b8ae8a45f1aac23d86b3120645dc09597ad127656ec572937b003613e42538129158246c41a8861b0a7e487a90cc6370f4d26460408990a1f312f4aab85012e6d38ae8278f4093231aac4c84b1f8e224b0a4c8cf03245e264458f90f9006a31fc7a28cb11e7931fe04b863712463c6a58fd447163e1ac479d8e411e9628347734b1f8b3e180c22784810d6638acbe1859518fd264678196ed246a486490885890a5620244c8817f163d48d609596ed1e0612f404b94470b3e5c1c02e89911e963b9c799846d0c6e31424c8c05d2aae4c7c4248f3d0396170c4c8522fa45e3c0c04b923510421ac492052498a565734185884928463d4a920ce411e9609e47a14821894e12f404b94470d661ac47a78f4b1dce165431b873f0a622084a25889b09d65e84a44523580ba025c91a92410a564924359830b1c554926a1c8e42a48338fca2e8f44a46b180c253955b0d665f9c71587110b2a5502715ce2b1ea548be253804f2dda04acbd6847b12762b04094937b0d6619b4abb95bb06a2006c911cae50c36473490fc4cd0949486679d8cb51e8548468278f38937b525c4de85809b5736ac76d4b018a6214ac580520d8e7e2032580cb011e15468625e80970a620574bc793170fa644dc3ff8673234147ee02e931f2d0147e625e8097280e555a8f6d58928192ebe3a38baf00e5169e388931889df4b0427784f70b4d47a6c0788cc9cfb40d48b590309cef39f48ac8e76a3c3418c0539044a3bf00cc8d3906ea3af458c87590f12c0243928b1d16f22c5475687597d11ff1474eb8381f3023605fc8df51c5aa963b3a8dfc033261546f68e895df01f546b681285fd2059469ebbe86d2a32f3a140538e8ca3271e8481d5179814e44228b7c2a50b864e5470f8892a2c7413c873515da6fa410a094c04508f619b43628128a2b756ec9be46a5854e02aa204d60708121a928aac03500aa096c9ab4a21872e06fc0c08a1514422972305d3892a7211ec49d89030446182a65fccbf2aad45462dc8624a28b39048ac8e38a26b4bbc78a45278b36149a895ce371e3a3c7ca978f18a253041c09951118b3628e287fd07722b23c1287cce431c7a580471f50df8f8e20ecb9e8e4322c638f24dec733137938b601a8e2c9c47388c78e508ba4c63c6a838cf432fa63d12829d71720ed0a8e1519722a0034bbc09097e09fbf4a7ca2d95569fb31ab48594fd3adbe23327e8c5330c6e243276ccf411db23c92797c90308f654fc54b4ed988423cc2621c58f188525ee12e85c512f538b63888e2c9daf467447c90229dab3cf469f8ed49c5b09842e18077301a184a715ce4728ba3c4a711ce3728ba3c0a70ec0532315385e0bf9708962335b45884e13807a4b825aac17116a938368538743216538264f88f429c03471c85f4991932238047984e058b822b0a700c2a30cb5148e2798522984f05c46134b11810201045884dff80ba3ed26fec4f511892c4621c97d902ee04ac0d18b11267936c60c096d4987309dcaa64b11803a2c4209dcfd702764202276c4ed0ff9302e1548c3897074f9c867494f809e03ac23448e182ba302a42ac53128491c8e14982f111c2054c94847038a72129233fcf9705a2435233ec2e904760b04bbe8b828cf7031c008894e8c7b055473045a78cfe18f4411867d0cf61c8c2d388548cff1c04381867e902336c4408499b8fde266c73c4df9a7e61d026fac047013605bcab380ad091e) (ReplayFast.packedGroup 6 0x39d2127d023049e40c44949038849f408c49d84eb120616e423d84a7097e1aac26b8ac10b0e167401c84bd012e093c83194690c6e0a94a2589070a5230fc0dc424faaae3f7c4248711039641ac1529394829b03047778efb029a413c77b414d9dde3bec0a695eb1c6506762fa92c2829b129c25f847b1206135c2dc859d1b823f7a060c24f018205340ce8323093a09cc27997ed04f219cc01686d98d463a72339c2732fda3a0a13cc47f04f23f4c83a427385a212f41399073052e152c74b427385a211fc3568279211e36a46d3909518863f6c02097bd032e09ca24ec19d0ce61272350d7ed1c6d19ce78c84f3007a00b465886a31e89127625e8f0b0a56162435696e730410c8e12780c1029a0c8a1d3c0390c6e0a942e48d6a86473c5419190a9007232c485543238ce641fa0cec19d06461274406885a864706741d383230d4200f465892111e851a8678585890a565f444048041025636aa191cf091e763ce42958c851e7a1a9c350419d833a0c8c01d92e31076211c6588675aaae43aa339c03b19624202191d0e521c60c8c2c484bd0a0219d4aab4323a3ae41fa0cecf271e0a32d4792414d818215640a6819d064619cc36c97ed13623a0a36cd1e9162119ce33984f32fda38d401e805d08b648248ab46738db23c22191c2d1097e167c16fc47f09ae0b7c52f419d829a03041278081033a0c8c85494472a0e3f9a191c4bd012e3c9471c80550347509c41d9137108e511c76f85310ffe52bc33980bc833b12fc2cf847f09ae25fc020812b04e6068c191840d03e90536060814d033a12743b0880d901a22dc8b58e9a901b0a5c16884bd1252152c75b476190ea3a243a6c8e11159127624e86d9007a22dc279802d1c82390c4bd87110d4e391a24ecf0909e6127236cc8b71c7912767849077156638d20cec19d074f47a40c3419d85a2167c0ce94470256127435386a1007a13cc1d38e131e9e3b9c41d85950a6244dca4897cb29911a8679d8f4104ba555c2fa8b1e893b017424e84f3005a4c7c7a5449d9daa3cea1d3c03d130e38aa0cec59f1e1241dc2798b0102565f4caab8cbf1e1e21240bf912703de054c35389910aa10536060824f029a06741d39447093a541c731934b1ff1127675190e515ce3fd21d3d07f054322b40ae8afe833b3ca47828f250d4238e20a6c4bf0b3e053436c849d0952135c353812b0082511c0ce874d02ee0a841d3474da37a2cb407c419d8256511c85985950ce24a948c387890ec20e9c0bb8cf303de10b40ce877123fe15ec29a84fd0e9a35bc0a743a7a14e0e9cb6c8b3f21c91d86275812b00720a4c150817719e607bc216819d0ee247fc2bd85292c4242a439d950e893b1b6401c84bd22c6439487892e3093a18dc15296e48db341fc233d077007613cc66b845a829b3ca4782904f1e49030612784bd08ce03040a686d905a220343b08297117614ac9c1854b0fa644dc454896927f205fc3518e6d19d2339c027887d25d522ee14b82d1097a152c74c47618d9e0b4425e88bb0ec121f660a8624901b0b4423c890312761ab42dc86f70b9e17f413c9381008a01bc5878daf1b5a428c62182731fc2065c6e546d9829a093c23380c10102203443e90ab0d9e14ac04b86d9012e242e4918637215d1b6675496a10db121f623c84a721023a146d0852b0b12015401983351fae013c31284692b9626dc8418c91214d203604b890312764e0435684eb2166203443e852b21661d742c784bd012e14042b18877284642ba43ec0391bc643b431b82a50e7e548c48390a702ba26dc7fb480da102420c2c4909c829b093c23380c1029a20348f4885b90ea3a0a406c47b030e09e69c187d3226e38748ab4187a2b241da0a6c24f08ce03040a6818704f2162425e85010cea555cae68ea68ceb14ac426887b0ac61d7435390b28af347e487c95570cea242a13ccea5210257ac875418780ba061c2958279097a025c93187a710a218dc3e890f117f63aa213cd0772a96420a0c3cea5210226e4875414d8ce211ec481893b008a2fb41eb86f70d4e1c548598595029a1d7429590f921590536bf290ea8183216c4e780c1029a1b3c02e818722ae15e429595cd1936390a0c3c8b71c7d05364e786cf1e4e216c4e780c11c72025c13c8f2a818311e404b890312764e0435685b90dee173c2758187101a2e5c1689381008a12f402e8f1b0a5614043ae80c10ac621dc43e912710fe234c3c88d1d1a423ba485d8273111205325cbc4bd012e3d4c7a482990a56503a406cf271e56110431b880c939f216c4e7828b172e22dc1458ebd172f38fc71c8e410a561624168825d190a390c5cb85a31c8e1d7487c4b979c7e19c45cb86a72b3e391c3ae8bce990b12f404b82990b86503a4e7c67108f6240c49d953f2b76273c168867108f6240ca9f893b2b762fb464285a32bbe04ac5748f1c990b1a9c0c382e314c52fb649d95bb120611ec09580910c562d6e5728b1b8b461ad24e7cf29297631e242dcf051e16216c71a91b925dd265ebbe8a3290b73c2c2c4852b097a025c23d8903127613acadd885b27021ab478795fd1e25216e338953f20a5119e12797ad139e1ab4351846710b600e44cb88b721665e548574997a3d200e475497952165216e35197ad097a1d8442d82d111774afc2a5485baf5a1a8c3b080330d5a420c85986370e7e))) (q (ReplayFast.packedGroup 6 0x1edc306442d89661e9a089c09f022508ceb39823285bf18dc79041f3a1521aac2cf8e97006607cc85a9523218907cea2382a908725ba40bb92ab0e5a37a40f941a38332041c0a681a305a2167c25f82df085a1aa668892e2885b010c174859f05a219c42a186a10d4e34e417190c3085a43222a1c6370bfa150c48f85b904a6345cbfe46a1a2b244220d1c14d0886066408381a32fbe13cc01d944708b6541c41d8e1f1ff10b960ae815a834742a4a23859f0d56431486184bd09123faa0ccc107029a068c0cc86a11e310666221978505d212fc2cf867105c60b940cc8539292e119c2c081112afa1d9c9d042e58b3e010c16882e51e3e1a9c69c8f1d1e4610b62ca8c4485cb04ac25e80970c6e34fc68c805d0d523124679842d187600746bd41a3820e0b940d145418a623b720d1c4bd012e01742a086b11e4a068c71c45418da63c9479485411c711b4e355912a8a835cfcaab42e5820e0534172844384fe5bba172cf150d563c74aab8849097a025c78c85411e3d041e0a684430bba041c17286d3074622ec466803325de1bbc3f1884b2b9a432a466cfd322b23afa45dce93215a21f62fa93171b76059c27190a68da7177443e861d0da521f633884a70102206443e8e93012e242c855487d8bba11ec49d812b23e256ec38d8b5a8da71b4c01992ef0dde1f843f187d51096484cae691148da7456475f8d8d1d8d187623d8903231604ac00e80911892088c6b28a4c88db46ec4c142e58bba5eb4a23861d0bc621f4172803325de1b4c37787e104a61f544ec846d014921f6a2397ad1d2600cc8d08fe690b75e3c7fd461da88e5eb42cf85dd10b6456430e485b9d2600cc42d91a11ff1216e25e90af09123f9a30ec8cd0fc21f5430e80332426468480b461d9d8e337473542e59d26456474d4107894e110c0a680810d66206435585dd094e5f9c33882e50ec2014430e885b24d249fca9f95bb10fa165454984cd0ce2239c083485b85ca177425397e70ce2216c2ca84d511e6132c618854710eb1ca43a7485b8bba0b943b084a72fce21f430e48198d721afc35d98248c3b19c42ee84a700a220642ca92190e2218745e9926924fe320c266953f2b76041e61881068c3b13542ee86711032129c028861d052219de2ca87110bea32aa30ec67105521d542658309075a233c61842e58ec2129c2ee84bd0b3e1aac35997e705ca0ecc2f2861d10fa165445d8aa11572294c28e871117c246fc21c81772db51876a2384bd0cee165430e885b0e223a6a172c4bd012e19c427584fb10ea21f42ca8ab90e2222ec5298be1087205dcb74878d05ca07ca45dc2a9061247944b7487d806622ec43e84392dd2470495548bb80660aa443ed0bf2a46436a43ad4470cee165430e885b0e223b1c73586370e7e51ea42dcb6116d630640bb940b1d3918762ca82a923ca3a7439f983d1d35041e30e81069043577c8bb83b28c3b12f430e4107abae4862036c10700d920668e28eca8cef3b3c76584891ce1187654b8a9915222a7428b867711ad15e629585891921157631b82a724b9110e0a6855d0bba110c1d18f1d2aae21443f491351c6d157622185dd0af217742ae80970c3a2084920847b189200748c5455da88e5eb42bc855d10323ca466e8ee6903317d4aa588191651208631b805d097a025cbe987a705a23c9a30ec05d012e2084794861d1e4d208625e809705a241c4be9852b2d323cca2bccf2b22b23d2a2aece391a7e3902221c6ab0102129c22182a908725ba495586b30e5a1d3c35c86bf0de60ee2221c55d012e15e463f8f450a56162492497d11012168c2218ee902fe20360b481f28af3511c410955710923c7c25e863713323b722aec7610bba15742bc8e428ec311ec61c457980ba12f404b86370af21e9c68a8e3f08f6186a2bcc63700ba12f404b85790d533ccc773846d18a115e631b805d097a025caa587a71ab11576a2397ad1c6239047f28e4288cf066429c89bc871714f41c5414d8182021c12784672046053481b8039196247a4820414d849e03040a6876108cf053436780c1010e05341278467206e40ec29582a50c6e025cb50804f112648dc312446788ce1b3c8164467a05618dc2c4852b1afe360425e809728465a84491887710d239cca0f88d5120624ec2ae89b7204d0c8e25e80970c6e47b20a6c0870182093c0a68467064600e42bc905d196241522bcc03912521aac8208cb120850c8e8159029007632c20a6c467029a203481c832310b61624295857921f21d743548e8090b757ac73d480d8ce2240ca9f880d0d5647a4822480d927656ec23d86ab10b5053683b902b0a5616240a68e730af312f42bc414da05641dc338847b1206053449d4467901a119a42dc92922b920368c9903888cf41dc816924d20550536a9f915a810f03040a68467049e1d8481a90310bd6021a3b0c60311e919ce2f58d62893b04143dc4467829a1b3c060814d049e119c356903b00725e5481f446788ce1ab4817902d1ce618dc39f80330862249a233c6ad120624ec9c085b90d6246b423385fd2075119e01c80811b12411c8598637054a1cfc48395230dda09ce4db90a6849f0304778414d81820534127827308ce39f481c4467a3f640d2139c4672051093e0a680c1049e09cc81143239cee57ac45b904484f360a426b4273a072555c42887d117f6) (q (ReplayFast.packedGroup 6 0x372481a42698d56035c05080b7029a09a4007903b006601bca9191a120660d5c7e64269801e39d406b80a1016e053425386c10bba0144040800f0ce209dc481893b08f6005c2ea953f012203ac078957f045e0aa4134855f207109a60508fcf16ca1d3206bc6ab04ce035a0d6d2d924d1035e06b855d2d663c6439a80d700de003c0d6826906af2d8cb22834f86ae0d1409941ad8e6a129c06b855d0d8202dc2cb812101020144037800f04d206b40cc94f3302601b41019203069e309462092c70996253a1a7c0d32b6e5b840a993dd1a2901b604f806d11d906b6069809f094e014403784bd016e19c425f8539094a06b4ae195f3188223b41a78c32835b14e40bf81ad12c2054c4ac47e78a7245ecae1426981ae1cd42ee84bd0aba04842cb87e704d11cd605b80d7097a053409085972d661f9c41188531a423cf468e8ee9094e013c23c809f01a611ac23485cf182a26dc96e90bb02ca4f744b08f4502fe12fc0a88735094925869ce922490a702dc31b8823097a035c0a681210b2e1f9cb59805500de025c33888531e123b8c86f8035108e574cb5094811cfe3ce429484ff02fe12fcae188b90b0a16743994853897a035c05b814d0242165c3f384a7009e020423c862508d216e44298961006a4e44b7f8e7f0f9205fc0e5948912d2034c4db81710fbe34524b4c6ad1dd9258668189b71db5214e02786250b9e16e423c84bd016e053409085970fce214c01a93910f92072c4df948911931ab485f4853809e129c2348d031db63c1c4e492dd013e05943a384bf0e522d5c4a78aec9047035c4118f0f2bd63d2a411c0d700de388a3f3c1591bc106664f484d513dd035e0cc881d1c6e1aac358819904ee1f9c40e80d708ae1fdc411826916aa3c5a411c19901ae20743f38f1f02ca165c3a397cd158509a677482691dcd1f9e0cc881d0ab906663588198871f5fec85f419984ce035c78e904f1e05035e35880d7103a3c6406b881d1c6e129c3608081016e2074026800f04ee240c49d847b22820f5c048898b002e175403280eb01e208bc15481990e9a0d44361838f16e91d368a5888927e115760078ef081af1ac41338f1904ce035c71b4541ae36592206bc6ab04ce013c2a0893b08f6240c1eb8081001e4bec36285b101ae09c42ae86a182e20e249f885ef2fd2272a2aecf1f1e3a0b146e7913a8a831aac78f8f1d04d31504aa54199801e05f493e8f1d0bea2d4a083d71b164503064cc87e12875003e060800f007632c400780c10d52066413440c1837e02dc00780a1020e0304351855d22b2430a2aec199037e02dc00780a10ab90abe99492fe801f03040df80b70332003c157919d020e3c54bf68f18801f0304157919d1c6e0abc060919d037e02dc083800f17ba3c6cbe88edc855f06fc05b91c3049d07ce3048a3283331aac060d1c3033207cc06082af2fda3a72157c1f3215e066415780b71b910abe0f98f1e818307cc0cc800f0d42030401d8cb10d5243b2060c1f3001e3d1405b80c10332115c15746a183e602dc060819908ae003c6e48f45055f5f4465b41f38332003c35081f3007632c401d80a7215507ce0cc81f30d4213cc31b800f097a025c157852b0b124f44a25883b0e7e27c4a138e470ceb1ab472042af9c7e5fb47934269801e42aa0f9c199016e030400786a1088618dc25e8097055e07cc05180b70ce209a433a8849107a5342350c1990c6e003c25e8097033e1ac40f982af8a565b7442941f39e86335c7044199a38606620d1c179055e583a0ccc1bf016e041c86281f3034606fc05b8107033212f474b86a105a20a7c2a546a1837e02dc2aec1072151150e05390e283471ac40d144efaa4642da0f9c1bf016e18dc0838199001e025c79c89231c79068e31b81bf016e041c0cc800f034607cc74b8961215107ce25e80971e7238f4792852b18be4bba0d1c0b7018248ec0f98637037e02dc083800f097a025c79c8f3b0a5616243598f410e7e1d74388878f104623220ccd1c3037e02dc08380c103460664873812b0d42117623f9604833302dc0608443034606fc05b80c1020e003c22e90c10a56150c0cc445d9e763b5479241a3837e02dc08386b1218a02dc06082771816068c0f9c1bf016e041c00781f30a56162422e88d510e2226c2ae445daa9643da0f9d0b72202555c903855c834718dc0df80b7020e003c04b8f392f7e10b20ccd54b21c9003e8e1800e810f5a2c3a38ac8801f068c0df80b7010e066410381f312d225bc326800f0e9a00ec16884bd012e4bbc37787e10fce20f445284ef08b925be0df80b7033225a401d81f305a2021c0d184bd12de4bbc2a587e105262ccc6b2496f8076029c74e496992d21a8c0df80b7033207cc16882e9020e068c25e8e9712e6152a4b4c1bf016e06640f9810703463a5c01986ef2185258601986ef22f107ce05b81bf0332068c0f997df09e600ec04392c1108a1f447498055115a47f4039894902a6059c149811b04a62d42494c11b1b7907ce0d181bf016e021c08381f30331068e0df80b72386068a48cc03d12f5242e0b88cb891e752746d148e18532366a3abc0510ead044e0b7811291af0494a9048cf80725e52466c0431a7122ee259941e915f460c8de481985d23cd23d3c2e9115d1d9e25189188d831b0440c42fb86820bea369c4a912c11a1e0b286868c1b) (ReplayFast.packedGroup 6 0x41c09d863708ae061c00784bd0b2e13cc2a08545005a20543388273271205bc0bd8fe884e712ac13995631cca0f8c85b42738956011c04d8ccf19a2397c74589a71d0e05bc0699243097e14e434582a30949028e083813b0c6e12f42cb84f30a8209cc0518edc84e7041c09d839108ae035c2ae8273184e14a464d455d8aba04ea2a2c52b18950e4608386370276061c25e859709e615041c880a31c610e460c3813b0722041c279859701ae02dc168867101a605c492186e10fbe05fc1718c4f13fa298c53085450b3a534c53546e1830e0e440b8810709e600b406b80b7001e0b4433886e112160b8c29489fd1896058c71f46e1830e38d43708e8a8277035c08387e30276061c7548323a7121fdc0b78ffa8277041c27987e301ae04eca9c9389052605ec85386370b2e1d1c48b936682771f8c09d84bf0956011c083863701ae009c6db8457030e003c25e867119b2165c2a08e6302de515c06985390d1612948c382a39562192a09dc13b02a6041c0c380d709564e24752852b09e6059419190a72abe3a1209dc10709e6025c25e80d7020e18dc0c388232a724e24149816f02f6429c09d82a32cb24752151c0d708fe581489e811b00a64e7c855413b820e035c151813a9047510475247e5a4c642aa3f1c0d71e2a1f869e681068e075d944d546ef81a626a2372d5390cd2240a370c1630b2e0614c0f93e70dc21f948a693c68dc312f40c28881303d0f8e25f8976820f0f8c083455d85a2035c33880b705c60b0c3d38a4487c7165c16880d70ce202dc1718a6309aa297a1c8c8151c760a7c3709570850f0604b2493e527f109ce05b82d10ce2093e171823b050d041e06b824f020e42a425880470ce2572c1399389120624ec23d953f09f2469407182ff012218fc57e8ae901ae42b2083c24f030e035c25e859707223a8c87393890c6e05bc0bd8ff5020e429a1c8c4ab072209cca9c8903127611ec37243918956035c01382732712240c49d847b02de05ec8d280f501c6429c04883e30a8646c48d9828926f20cfc1c883a48a87189c048424f849e035c0138db7030e150c6868f251c7247bc1d78f268a87093c06b85432151152e25f87028a87035c0138db704e624ec27593e7215636ec8f74453804e36dc22991ef0f62359a229c93b09d64f9c3d88ff684e7035c0c38e92849f035c78a80d7049e09cc3d88ffa84e718dc96a8fe6849f093c2a581630b2e035c0c390af04e6240c74942738baa16e46db942116ce429a127c597030e035c127854304e6114a2a1c47b08f23aa474287a11d4d093e06b824f08a6129c0278469047613ac5c585311fcd114e8738ff50c6e4b52127c1630b2e035c013867104e6129c027846b08d208ec275957127ce2e2c3ec824f0a52459425f84a50aae16bcb95864b0d5a490c7064273a1ce017483f803902c612f422991390a8605fc29c8d9d1b0a429a134d421214d093e2dc8db7210243b46f187a1284209cc8754187801e061c1278220830f5acc0c3424fafda061a110c0d72061061e007855d206a093c1108269116e467402595cb030d088613492ef0fd2093c2ae800f229240ec1108fcc84d3003c06b855d2061093e2ae826901ae003c05b824f1de6177416895451df515763f186ef25de1f948a687e109561574ab0956321691f8e377812122aa157483947e18aba09a478c46ef8a96157609086ef0aba5fbc3f0900122aa467483b47e18dde157409084bd2f1a165c06b9765214e05949ee89d712c11bbe253855d0dde17743f092ef0fca4534800956113a91f8609084bd2f1a165c253806f01ae003cab190a702ca25840bf84a72ac60664a798fe70e4705bc069814b184a58fa377c55d00960484377900125de45543f087e30fca41dc0e5871d229a189403c85b90e464e5483c46ef8242035c25e978d20de12f401a96ff13ae4c2a2aec2690dde17742ae90011e391bbe03780d7016e003c09086710aba0b44800915520ee11e44f48a5f29e6604c173455d84d2035c78a426981ae003c25e92550aba09a4820455d814202dc0a6803301ae003c2ee855d20721bbc43e455d814202dc0a685dd0066035c00791e10dde40c22a5c0d7215109e625f827889971ab42d28597152509a616885eb0a95035e26588230aba035c1348853a79a3a5a2aec823099615743558e9c8abb208c2ae84cb01ae09a431b8cd5123e4b5474a8b631cc1208e41182688abb09a42ae8823a4aa035a34ec1210b2e4882265c06f0aba132c34e86ab01ae02dc5a144cb8d3a09dc33885dd120611ec1d185e5012217c426590d28d3b1ac433880d704d2058c2cb869d0c6e4b543268277279a3fac48f8b5521691a7613b80430bba240c49d847b0b7217940488017284217c426590b901e256522aec0d70aba1a7441180d70aba1a7474d8e8310a61b3c74e4853919e1ab4750469d81ae09a442986b10d39214e253893b08f61ac427593e70f62432c7f684bf0a72027c3558ac10949208eb408e968d3b1a7406b45b1836a28722aec6ab0aba035c05b8dc9218a1e84839455d81ae09a42ae955710921f542d88e8d007251422d8c0d70f423a0a2aec04f0c0619c4481893b08f631d4a9f92fb0b62157439ac47b1276180c06f957f0996239c4be455d8122022c3158afd15d1132e23d86031466533479742698d5609a406b80b7001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c0cc45458c6655c21c8c59b24d50c8e14f8c6c84e721143ee88dd1e35041e2808106802f005c007839104e60c8c79684ab2ace1fdc7fe4323802e0e441398f150a8a0c8c3fb859727121a640a9817b02de429c7fc87471c0915161c882732d663a4a292c83b108e422a273d6b31c6d12f6260820f0d11124648993f687230e44139800f216212ac34d97a9138a112c7069288881304843f543c38e521d5a1c8c273002e3c940078f2d0b2e1a6479483578d36129c85997e716e10c1e24886490c8e4b7423742d1a73a5022151c04f094e11e4312980508d10a1e3a3873f071d0a061d78e3e84e7005c34f826704d3003c790414d8b2e003c7a38e45030a35e200bc01704d205349e690e6829b005c134800f21ea37ac6db84a7029a240c49d86f709d64f9c87687b109ce3fea134c0b71b92005c358814d0d3e003c88f910f127611ec2cb84eb27ce446c549859d300e44920a6c01724aa3a72067d2551cd9009e1d792551d81005e9e680a1019e009c00b869f07861e6200bc027002e3faa013c0cf002e05343d8869f1ace009c49d84eb12061bdc04084a7098213e4376920b0b2e4f9c2528ff70a5214dca8092d9054a3f5a0a6c7b10299083e34d85a4830f05540908033213e36c20a6c01724aa3982067c017019e04ee00790c6819f033c007813b029a0554858847b094e09dc048894f140105362ee847b1ffa40648a08277003e1cd4048413b819e24ec275800f02763ff437690850b2e14c4107413b927613ac23d84a7001e02dc3588ac1027606042d88181097e135c2c380d702364dec048801b060e12942b796f3142504ee0078fe3054a4f9c5c5901511ce14a409d40cf829a003c06794531d3d033e2cb80a10fa61f5c3ec91330e3a45940c380d72a2e592408d80cf09d60a120c3c00f2b8239ba0a6c00f030e1f648b287d70e3a1f4c89b804f001e165c0b1814d29f2003c7378fe317f640620a6c4790d5a49fc275964927ee408203ed1db0151019600792551d85005e0a6801700ca01f434f84c101a6165c11090a723763244ab885290a561f6c3e987d921c620b489b914d0d0e42cc2ce8769271e1602110c0a12bf6309c4b984eb0a522e2a03ec69f094e240c23d85dd0d8217542dc808101a6027c2cb81632842429cb228171168217c43858de70abe01f41134065802e0534032869f2151019649d84fb09d6240c2dc847b094e1a7c02080d3013e165c0b1942127ce429c0b894870d3219b45608be50e3616b42a5855f21d5005e0a6800f00ca431c04089030b72175400b8def1682165c0b18268802f177448185d5094e1b0423d82770122005c39a894f1c421d32032c14d001e019487490930b2e058c358910b089e170c504942102e243ea032c081013e003c2538903127616e427580651bde165c0b1942127ce429c87789b72e56152a032c47b1206129c02080d3013e0284358866d0d8a2a0403296f304e21a84aec414d829a495474942058d3642ca0a6c14d0d3e003c86384a706ae003c2cb816324aa3acc15394212ae216e43ec83b322ca26b2036c4a7013e01b44a989d30c8e4b72036c4a72436013c06989530c8e17a437c80fd30260814036414d8d3e0534007859702c649547478ec9054a170c1d78cbd28423b0c0bf97b71d6505360078221030e1f648b28479001e165c0a64221a1260a0475d414d82c6027c02784a70102189493f85cf09d64f9c0a69243136e192c2a58e10830f518ca298e8e829b4fdc9b388c8820f11cc42688670a49035e0c087ed0fea36c2053d1672ae1028e349927717f5003e00780a3020e029c06b814d0dca40d476b86a32071035e05381070146035c007814d271254e40a9816f02f63f3415f860b206a13cc8198531010e40ea0a6c0a3030e003c73a40a7820e028c00780b7029a029c77880a3030e003c2f58e750746358c81a40a78146041c0c3800f1de239d481d80a70bfa00ec2dc89032069041e00782210147102405183912eca041c06b800f097a19c405b859709e60b8c2a282d1050e15749c48153233a09cc1518a3d1fb9157608384f30b2e15141438409030e39822a2c409020e035c3fb8fe68813028c1c8810708ae003c05ac0b7016a05bcbb284b1271210242a0c4bf0e051026069816f008e044c6a194f324061c8a1c8c7e3020e165c27982870fc23b743f08391020e1f8c22b84091fa63c6c29c8c27147a3c0a204c7e1030e38da1c8c5970fc60b4406b800f0ce202dc1718fd304e61f8478d42a3830a57949f280be84e71024531859d138904ee25f84a481470a8c051813b05a2041c06b800f0ce202dc2cb84f3050e09cc1c883890956558c85d82e3083e2adc2049012872309cc15180d7271254e40bd82be871305bc9c442a3814604ec083859709e60a1c7f782a304e6028c0838457001e02dc069839121760cbc61381712bf6490cb2294870a7214ec58b8d6916722ac436b81270de60d641c495b7104e0faa1c8c10709e6165c051813b05a2035c0078671016e0e5c20f8ab707223d14171840994c629742ce844a854704ec2cb810709e60a1c05182a30d523ba2151c0d70ce202dc17180d702760b4413980a3054642ec0b8843f05822c540b18f1e854704ec16880d7001e19c405b8397083e0b1c40c82a28723059445542a39496102452242738146061c74e40a38146) (ReplayFast.packedGroup 6 0x3c0d98d6501521f6c44d882d036a107c0e1817f1979070eae183830e8e0efa0dac09f001e4f3487d84a7120624142a541b39ea23cdc2cb8747053a05940d981b50aad06ce0b2841f10e221cc41687fb077e385ca98406d80fe009c00b800f0366359461a806d0386151488d41c3801e165c05487d9229a4594902818526ce13ac279893b220906ce0d98f50836b13ac279893b1e7d06ce79b8c731e8d01fe3a9807e834f003c7f840d789d624ea05fc00f004e3c8203fc07f004e069c00780b9002e02fc06b87b10b2e003c80e8e6f2d1a04849ee902113de167480a40d78b2e003c7a88eeb1c8a060409093dd0d1606cc4f740bf8b2e003c00b8027034e02e406b81b50f62407405f968d115a0884810900d097e167434441b5801e3d447758181075e288c34581b39e8e16747aa40d7804e069c00780b9002e05fc13487b1017f407414f8cbc817305640b18eea80ff01fc0d38027002e02dc05f94f32b4e165c00780d70172407477583231cdd035e0da81b2817f01fc0d38027002e003c09380bf01d624ec0e182030b2e02e60c081530ab2046c1748a2301ae167420d83c707b2194c0f584831432284c51383f3081a1c841fe80b91451080e77593cd2019035e5118a1b0b3a109c7aa80d72041070e03f8127017e054c08d859702fe0b4205fc1a7004e005c00780bf036a165c0d941b5830205644fb41b3a03a3bac0b1968d140e167481040bf834e0e5c0138017001e02dc0d983f30832102c20885970ab202fc21385810b3a3d543d89020817f29dc5478725118d02e6415876480ff069c1cb8027002e0ba400780b7036a08842cb80b929e6604c51182e70b4a28543bc82cd0f3e28a42008a190406284c176807f143502e600780270b2e069c110811b0386054c07581d1127602e400780270b2e069c11080b7036a005c5118a1f049e169205cc7f3226e1fd43ea80bf017212ec00090152f1e3d1a127c00f049e284c17684f3143616c4806424f87b20f341f28a1b1432289c2d688170709070e0078027034e088405b81b5002e070c4fb4203a66a0f241e783c51452285c5138a1b08a2206ca3641c385d202dc17181c31429069e0b89175034e59140b88027002e0ba405b82c10476093c4fd81c382c635720d3c1712486034c04f8027002e0ba405b820329e6604c17381c30bde1f7c0d3919f0266160c1958287009a0f2c2a5864b2be616bc11a43cb8b2e134c2688a0102c63574531428785d20b0411d824f14960bbc51541c3816e009c00b82e9040653ccc0982e702e2003c90182872bf613ac0e18b831ab9070e0078a1513fa06140e18f470d3a3b0a143c2e9058208ec1438a128407490c04f80270796129c4818203267e152a101c3cb016e009c00b82e9001e24ec2cb80f108f6240c0b88d6909961ad454987b50f520fc41608203043a1cd471043cb824e034c0b89487008202dc6b49243013e009c1e58b391562139c29c93f125460d6432589710a96134404643cb808205c4069801705d257ec07f86330bde0f241e5823b13f60ba411d8a4f0a9a2962319c02709cf0a049e6800f075e441225ec47b13d10a1e0c290ce8503003c1d78f46844306040c29014841f0a1c5934027804e005c174869b1346112c1078597150d083e013801705d21a6c22589a32459079617487a723ed07160be927d13fd061e8a69560819f0714525406daae218cc85b40278ea6005c05b85970442083c0f28163004e1a6c140806d019e06040c387ed0d823b3a036c6991ba601b2140c1630b2e0ba414f968d0bfa49543d88e70804f058c00b9255004e0a7cb4680a90c661a6c76241e5802e0ba4110820f0d32129c2cb869b2fce07947218f4b1ea604841328711097a2a620f2c0170442083c140869b0d32139c35086e1084e479c94887f50ff2449c43f924b03ca5a3a370c1210b2e1fac77646a19c62391c0c0868a89cf02dc34c8d0b00d90a0600b82e90d32129c2cb864916560a040908265097b0664c0991ab09aa28e2107c017044212f410786a10dc2165c067818709cd1b860b1859705d217f44b996b31d391a860b1859705d20a7c2fe93cd0f62495473345fd81a605c43ef89fb02fe0b046b9807c841f12f40b18221041e17f475c8cb31d8117f6b5993dd2205139e9e68eb8841f12f40b18221002e0a7c0548633041e139c80396b31cd1139e2cb8187160e3ad2107c4bd02c6165c0b8820f140d12f611084e71e31088600b8221127613ac25e81630bfa1a843d88fee8d831fd45ce46a1853e5a345c585310d363fca2fec47b1b6512f6110893b09d612f42cb8edd2c92600c43444bd927613e427d84a7016e05c46b484bd1a162552110c6a10442058c45687b11fd5088635080170d3205c40b182e9044214e461385fc8d530b044fd422181a605c4a43809f00820ba49e68221089e2f9435483af22051aa60b1829f015218cc880908f18aa097458646a18d423c643fb8edc8d431a6400b82e9138614e4613823b089e0b041d58a548d170564925886b1739191ea008f3a80db129c4a9864702e235a45a0806c8c93130410784d6861f449c3a3830f1b4917f6160823b13f517a60c0853118a612dc465420381a6027c0278b41065e59142ea820312fa08d22e7cb2310d6314a2d8c1810f6a288a2d6c3e507be289c2288a168b032af42008a7a8abb)) (q (ReplayFast.packedGroup 6 0x543a0c0cf1f01ae02e4a13883b2d4e09ca06bc0d70d3e3caa06bc01701ae167c05c84c10d3e13cca13883b1082211c8b294e309fe525c76f85310442081206bc0b90d3e5b0c79340b98172035c74e81810172035cb714181817238dc06bc0d703021a6400b80b71b92080c114859f0d3626c483b90a3115a16543888153115e2ae2114c03b1ac60a5c6589098840700ec2608017029a167c0c3c69b030d060606b86992112005c0cf803b098225e441d8841108a211c8b287dd2a2606042cf869b216612dc02e847309fe525c1018229304e3fe2114c979108a1f7401d82a52a26005c0cf90b30e7e33da101d8271fad060600b803b211225e442287dd2a26020441d8847089e23dc0cf92631bc642042798181189a057409580411fee54a4b7e80d3032e0cac5f341c3a88a184a06bc01701ae070c2cf869b0d32080a110c73f23e9080e57589111076211c22782e9087e0b0425b805d08e6305c27985131812577c61041c381ae070c23f82e9087e5b1a0e1caeb0a4a244206bc69f1e2902e606b80b91d39069e39f859514f902e606b80b9034e0a7c91981b38d323a6a0d3c017033e3a4a06bc0d70171061e01d8017216612dc02e84f325c2165441d861f108e22c47fd414d996243b206bc0d7002e02dc6e4806517ba43848018cec81af005c0cf806521c2358a05ccf1f0d3e38dc00b812b17ba01941618f1508ba1e9c00b8edd2fa23c6c2cf869b119a1d54bee8ae11852147c60d4065825601340bb8125065e2d3cbc380fb156a007459c86f31ac235ea013c1772909005e05c8695002e40ec00b8065029a009c06b8e7500aa012c0c381a7204640e4a8a82990c4a1f242dc81cb260a1ab481f41a7802e009c1339030830f005c032818701af005c81d81a700aa005c01381b304ce40c481185c322be0a643e481cb01ad06ce00b8065004e069c0d98265094e4634ab1829320660c5c92741b3802e009c40e9030831b550464641378bd64d1a05ac0332426099460f4027816a005c0d98431029a003c04b8e7500aa009c01989830fa61f5c89b88470e3a12dc89f94092b9a1c14949831508ea520444a8403047a0d9c28188250676222c3f885f7031a16ac2d487b9026e1ffa0d9c065002e177481c80b58d3e053400b80b52076005c77895d52061069e00b814d1ce9061e2ee9038830b2ff456c85171801053600b814d0c06005c032847b0d36601c81f4181a3764f6c8534065802e40d40328017029b1a6481c4065802e019434f84f320622acc73a40658d2a0194a9c8293002e40ec4f885c11086226c06bc69b260a40fa060c73f1e0102e600b800f207902d600b8e7480cb1a5434c80170d3e009c81a80172062005c2f590972075009e7788017801e005c0328027016a02e406097650d9e4ce406b85970812044e0078e9e81af39bc80c9005100e3ff2060c065004e02e406087b1001e495473740c1801e3bac0898e44817302d400b86e5016a005c0138065001e02e41d1893b09d6030406b86a71fe206040a684530fda14c43fa8b8b173a0a5c852414d895a4e0435397e7001e34946918f4d1e5a3d548f787110bce35744b640d7801e0a041d787b1202903063558016816b009c0328017001e02dc06b80b501825d941338e9f2d6643ec8748597083e2474ac841138242165c3f540d7804e019400b80c1293a5d9400780d721d243ec20f818481af003c3fb8ff081830194013800f018240343d88f3e8183003c05c88ad001e1fdc77540bf8036008c12840b5801e4034b598e6e80ff08a42524065802e009c03284b1016a012c1af816f270a202c9c485410d9e003c05f879b01820484007807f00f200d43e681872119030600783af1d8502fe00783af21dd02d603280b5002d01fe00796ff219d01b6388891880cb005c013806d00fe019404f84ad0a9612fc321853901a61b3c05f804f016e027c1a58643095a279c007925519e24b7432e95ce817f12b44f385df001e34946918e451e9a5ebc96e84ff266e12dca408f11015b23c44284065804e01fc0a683af00c901fe00b806d095a027c03f89030cba152a03fc027001e0ebc867406d813e005c00784a900da152cbc593cd004e09a2036c4e7004f1a5400bc00f002e009c03f806d015a02fc06090d902ca165c007829d0b9e39bcb59956103864032060c017004e01fc03680ad017e003c9c481530b2e03042f4901c8183165c2e781a6817f003c80290bb03021a2c2cb84ab0136003c25b805d12020ebc0608401216e0e3c31a8abd097e288c2bb84a4815b01b4255807f02de02b425f86ee815b01b4023816f015a06cc00b80bf083e009c00780b70b2e044c29482031d9a035c88d4203801e31cc4c78ec313a221ca0e1c30f0fe906d622583a4817f01fc01380be83670e240364185816e0b8c806891d144102fe00790bc80db02fc00b802700fe01b46b2800f18da3a7a06bc1210b2206149cc939b03a901b603f8027002e003c03681b31aca035c0da901d0b2e06043f687f518a506d600b800f004e01fc03681b31aca035c93e80a90fb245342cb800f18a61d1ca1097470b72240c80640d7a00a165c2988b071716035c87d41b3801e3d447758f370b2e173a036c07f004e005c007806d097e14e406981b31aca30d40da90bb0b2e55c43ed87d9105a45343439205224a05fc2ce87e6836b) (q (ReplayFast.packedGroup 6 0x5eb45f64129802e0a84040847b0d665eb449d95bb1206129c3b080930256462c5609577025246c400d8ae506a2186c947921e85430a84166d1c3002d044e02e8112854304ec134805d002e003c01d82cd09e632c415088aa859b09a44d28017033e00ec02e800f012e12dc27992e3196220ec42090ef22ca511c7fe815d0a62056ca41855484d30174134413b80ba04ea150c15d16d108e611c88d685033aacaf08ec884e709cc49b405d8d2a0172139c93d0a2624ca128d3c926a508a68d5899484431bcc534405d802e470c02e414dabbe45dca7e40b9ad2a0e4c252405d802e0174a238699029a094405c80330442405c25b869b02ba14c4bc791210fa61f5c11487d8844309cc12880b90066015402e80170b3e1a640a69447098a09944a487c90f9e1f1c3ea887f226e1a6c45c913f0442128438884770eb616549a382ed0f2509ce12880b90066017400b8699029a511c34f8ffb10b612dc34d815d0a621f4c3eb87d9216608a6423871d22ca1654af38550817302e402e80170b3e1a640a684a70d363d4ca22822884a302e402e80170b3e1a64bd6814d094e3b1c34d8ecf0e2208a62ca97e715710886bc7901e829b005c02e94470d3e094413980330d36053411092130fb245943eb871d0fa6211c14f8895045200cc80d84b72902579c0ae85310a2a5402110c2212165053602e801704a209cc34d869f0b3e02d40a690b284e7017405c80172f5a167c34f944704a21a6c1398281050f0a7c5b0873f0b2a02a43ed87d91136459496d92f88503005cbd6869b1d4109ce262809721663a9c7318711304e14c425b873f0b2a21c443487ff10fe44dc42386350f1e538ca57875b09fe17cc2bf8ce30d21094678e824f00ba005c2cf869b029b1c4439f85950299093e34d8f22848728e451f85190a26147c51a8a372c1a278a114d8271fd9088607c8ff8840b1cfc2ca8b61040732bc5b58237183102f605e81f38d7e339207cc15d0e7e035e2ca8aa8817b0144040843905525ba40bb832f25561cb43a792d909f65a12056c747054e1a9448387d9090e459446a405d80ba433434c84bb015a017405c80bd0d3e035c07c8e191c2a43c4a5695cc81f300cc00b95cd093e2124428811b0faa449c3e887e924ce2fec9ad95bf0102420c164817f0b1259146df8983077a029206bc0d72fa2405a06bd5cd2fa221447fd87d124cd02f602e8f1e815b017405c80ad1d8211ec34d8699223a601c88a40ad80ba02e41028e9c80bb1a64056869f00ba42ac05e80b5219502f602e8e990172129c26080ad0d3e0174855829f002e1a6c0b6882101f2432a02ec0ad01ae315c05c869f015a035c260801700ba02f40b68e9a817b005c30e8e9a80bb02e434f80ad01ae130425d8017017a05b402e850108e62a9c42440bd853e07cc280805d00a2162429584a7098212ec04b9263085a212442688510c6a1f5443d87e90152158c05e8b610eb60b24669809f0d22531425285b30a7614f440f81ad09aa2aaa0f9c29f0d36233407c416d894e011423d8ac10cda04ac8c580910036019c14484a506de5bf48e640f980a2240c23d83d7149a2a6454b822303e5035e056869f0172005c07c8055006614ac2c483351922429c1018de71ff257340b680d71091080e2c4835682db020404f816d01a60494b228b412bf657d495c8a6d01de175412188d681f3005c25d869b2166163c07c805d1d4e140438894e3020e2124427884d0236449c43f887b0e7e471c45d879502a605fc6f940f98d3642cc49d84eb11a621b442f8963215902b634c8f1b1e3a02e434f82210d3603e42c484a704060a2c11480ad0e22265cbf39540815b3c4c05692628453391c71a9263240e061a101c0b90d36162425384c110423c8c39f87112a82080a07cc05d0b1212ec00b8f2921661c44931890f020e212476f804f0236449c0b480d3135e03e2110c0b9040b24ecadd847b2681080e253882124d22f4c64685e510e9061e14c8d2681af1f543499076817302e4862801701ae1a6434d859f017243242ca873f21861c440a640d78d3202e4862869f01ae02e40c382031d6a438c05a91008407080c8728eb724c6428490942039d2e015401980a3016a41fc2958589066a127c6488ff502362cba0c3c0b9030e440434d91070b2a1cfc1014187802e14ac2c4869b030e5f449318809109205fc89397bd238e40240a98711115e5504abc42038e2255e426a814c830f162429580172fa223a44044181afae459c46a414d9576568c55c40d79e3202e600b80b900aa035c0a681810442081400782070406061c422885104ca095c960897909ee12dc2e58474844302e406b824f03010816b4887c9288e5454a838fe0830f080c422803700aa01d49dc87c902a61f5410289828303005c0a6859f016e02e406b8dc90982061c05b8dc9002e4a9c11081810541053605c80d7029a093c1148037002e358c6b2820302ee2114102424f806e0a7ca8991fd112a1f4c288884729c5053605b8dc9006e0534953824f2d864202127c18104432114a1342038fba2cc4101420585263ac46b24203806e1f743e8898329824b2c14989291ac9060601b80550fba1f444c1846d28fa4b2c03a829302a624a206bc0b901ae060402a820309e64cbc34c8f4a8407005c01b86f50d361a647a784f3288e165439f8ee70a62) (ReplayFast.packedGroup 6 0x1e9e0078e5a8323003c0c8418f801e063a3cfc00f1f651e660078fa48f2b003c7bc4793801e393a3c7c00f1a911da60078d468ecb003c7d6475f801e3d723acc00f1ebd1d5e0078f588e9b003c7b34735801e3d6a397c00f1c911cb60078f568e4b003c7b14723801e3d82390c00f1f451c4e0078d528e17003c7c84705801e3e4a381c00f1a791be60078d408deb003c7c046ef801e3942373c00f19991b860078f848d9f003c7bf46c1801e3e0a352c00f1c951a860078d3a8d27003c7be4691801e3dba345c00f1ee51a260078f648d0f003c7694653801e3ef2327c00f1f4d190e0078fca8c77003c7cd4639801e3dea319c00f1f5518760078fa88c37003c7b84609801e3eda2fec00f1f6917de0078e528be7003c7cf45ef801e3e3a2f4c00f1f2d179e0078f6c8bbf003c7d045d1801e3dd22e7c00f1f29172e0078fb88b63003c72a45af801e3eba2d6c00f1f7516ae0078fbe8b03003c7e3457f801e3e722b4c00f1c9915560078fc28a9b003c72b4545801e3f122a1c00f1f6115060078f768a4b003c7c54503801e3e2227bc00f1ed5139e0078f8c89bb003c7e444cb801e3e62262c00f1cb912f60078f868977003c6a844b7801e332a24fc00f1a6512160078d5e8907003c69a4477801e34ba23ac00f1a8911b60078d4c88c3003c69b445d801e353a229c00f1ab510fe0078d308863097417b442d8bca1184544433386662c82206c40d15ba304428e8c06881b103456d851718191036288850f15bd102e6348c6b0a1e1444637959315c5102652587b314ad100e5038a53157a0f7c1ec875f14e62a1c46191cb08a10ff62cb85fc843f514c3ec914d043d0fee00e801101ed0fce04a80ab096614042c4852b0fa61f6442c95d322ca22ec2b186390c764bfc8e38553080a37f4a36431f853e0c7a191c8771142137491c83228797135463e43c98ab2164428093d32e4d0f1e8da8063271200fc0ec871301110efe23f804511f6240a1ded6892332116a1d7c8750e524c4a1c9ce9127ed0e3e31b89508177193417481bf0eaa112c4e2926f017504563668537071204542bd43898a6e0e1639784a487071b4432583ba86cf12ac1f18df486bf3cfc2fa8f3a86af21a444994890f8a234a1a5c53127d2492a19ace331b063bea191c63725590c7e0549131297104a68ec8b9c81b3013c09485d080470c7c01180d911122d3218bc637054e454a18ace01216d0c3e31b894085eb003c7e042ed91b25aa2173c03905a10b560b3857085a30a942e1974d01550b36b458913131d0a869b389132d1509a60ca82d50eb205a421c881103d9096635291671645087e2cb9226840b0bd41fd92a083df131cbd341bbaac2485ca13418b813a1b9a0b6c09918a104eeb45841f2c8d04a627c927e82271304bd6869902d903e67a785c31e2502f634a90c48177494485f40b59d965a347534097a94206ea036c73f0b324ea202ec15d189901565b6821e802f107c3a388e0801f003c02e809700da02d4367801700aa00cc05e80bb2efa01d43e487d5270641ea05ec0b5002e025c03686cf00ba003c05d8dd921aa138c59a9346802f01740078e9f012e01b436784a9002e11ec49d97ad02561a9cadd97e7097a02de5928a9081474fac4b1406d827602d4036803300aa025c02e8017001e509c4568d63108a059c3e892cb2982046c12980a3016e02ec9a6907a8177003c02e80a3216102de45e8b35214d02d602e8017001e470c790406d80ba005c00791c3016a01b475d8e8f1c8a028c4d88eaa80db02d404b805d002e003c05b812b014601b405e909321d237fc01c84b727061f4c89b80bb02fe5ef48068531115244142cf86a703de444c0bb85950ad243ea05ec06d0146005c05a809700ba003c05e94470d4622b40ae8ffd203245ac7f140bd89e600ec05e92c11076211442387dd27061f9205ec05d001e32c484d406d8146005c05a91c3012e01740078f3f1e223cb427986a70d463d540368f4c816b01740078e9f002e470c02e800f00ca2f7413495ff115a431a051c6ab012f0b3404b800f00ba436204bc2a100ba005c0078269012e028c25f859f0d5a1ac404081130066119c05a829f24261f4c89b804f0c4a16e4a1a8485244a05fcb5b82a30a6e22e205ad0b301f23ff2051c2a1012e177423c826900ba003c08980550d62013c93f84eb2b76028c90987d3108e573405a40a380ba005c00790ef014614042c485a318ed02d69a6909a8147017400790ef210a42cc349916711a5025e0898269012e017400790d500ba003c05a90b0812f09a415084a700ba005c0078097097e167c3598467014600ccbf380bd203203e489140bd8542005c134805d097e129caad859f0d66119c00784b7017a1d54aff93b9262e1824aa08acb0b2a54f205ec43902ee474a051c05d002e025c25f82a1094e167c359846704d204a40078ec91da21c44bf3820516c216541538b6b02ee3aca04bc2690542017400b800f0226025c70891170146426c05e90b7054e1d1c0b3898327724c5c3ed86072cfd02f6b7486b30179025e007805d21aa14ac2c480330976003c02e8dd5012e498c280849f12464ffc424884d10a2048c08f86390c76062c3ea912710f61f444c18563229e193c380825909da153a089c1130253005c150890308f604a40958542825304a400b82a100ba)))) (q (q (ReplayFast.packedGroup 6 0x12ca5480f5270e463499c82b3072e19ac35381b4891719a48c642b382e6012cace81730dca0acc2454141a7e6030c3a0862f0282091c01742b38ef205cc03a918d0096572c8ce84c3267212c404d828b16fa0acc85b86950cd619a461894fd225a577c26a858916090bae20b87aa856701d48ce81730096572c99c8b7d05161de42be844b0ef2012cae58075029a026c25884c313ce4634330866b0cd24d7489684d50dc65f142bb80ca82e701d4258864d013605cc35d86cb0c8a10442d490b70986467439484a50e62153c33782b330461a5435190bf05d60a2c5be90b9217a1d745e885ed11b213943008bd90c0a2f522f6cba914ea1c545ec454f8a9e05ca2d4c64509620aec3a4866f0a9f467435196168823131c4f340cdab320e5420880cc8a47189c14543e3898637e4073417380ea05ccbb286a30a46153c1f186a70af90f8e819919d2e6a2df41458a330d4e135485f844b07c5148e351976500ea05cc3208499216e0eec2918267214d15fe42f88788a474674320854f0a463a522a7c6612a71148e85e82e900de0a2cbbe894709171a9c85f43bba8b21ddc1b3c417019505ce03a84b10136130c2528173077614ec1b39735216e1b4435f8075233a1a9c34a86a313be42fc175876f05162df42f6858b21720f1c26a895f0e2a321a1e3cb0509ca2f320dbc62f00d206dc3b1436780ea130cbbf959d00221d041a986ab09861a5431741738d4612c404d80750986129434a817305d701d42618989271252740319173078e23cc0a28df882e712c404d80750986129434a8173233a1aac1458b7d05d61a9c85f836708960f8c828904b204e39e4a0a904c87c727142cc8ba286cf01d40b5857d0a7d0bae03a84b10136130c252869502e61aac175816b0b3e14fa175c4b1013601d426184a50d4e42fc2b6919d16fa0a2c2d2856f018e032c249801105c252a4897833f12ea126c2ad417380ea130c258979f2a3656740b980110a7e031c2b7949b0d46120203ac6950c76099c03a42e38136027434342b997521df45d342138d465df203acb6f2386179c2f780750ce20ae415d86a30d4e19a4335844b138a240c385857f0e861b3c1718c3718e224742e2867e80eb0ae436782bb0e1617bc03a825b0ad101d610985e70ad20a4c33895eb0bd25fbc03a891c842719c417182b9057628b445f8a5d083e179a0bcc5312cd5031624580c5040e04ec14c82eb02f200d412d8367272a225c38e88010426002c91f43678b721724896870482f305e42b4413b84ce17ba062c48b02f204ec062852306ce0f8c370969f0e590f8e1b38179018a148c09d848b103a17ccb4f873486cf05e406285230276122c2558367103a5e6c2f990a702ca165c36e43678b52031609d848b0a9e03141f183670dc206ec3604367891606fc1b343e3818a153c24584ab02f218dc37786a5053a52dc1f185b0818b05e42b4854f0c32122c06286252d3a1d7a312c1bb09151866382813b8276153e39c86ce827704ec2a785a984ce1bd22a7c81d0bdd148e3c9881d0d4904ee0bc856909161b3c257870b04ca04ea245d1c30bcd0bfe4a1916c82f716442cd85aa82f305ec17f817908f644b42dc94ff09d64e240a99539052612ac9ca889922ca470c245861a82f305ec9c4817905fe179a0bdd38902a6470c0bd816f04ce136c27985230c363f343488531010d136e30e875909b617ca291c5970c6e13cc29184b50a41148e39a82a10ebd148604c85312809136e25a88a285ff11ec89685b929fe13ac9c481532a720a4c33886370c9a12441338521272a22648b2932b06ca55ac17f84f901222bf430c862b0a4616ac85b8ae90d5a136a291c47b225a12ac31382788a43099c23d9539052612ac2cb89b30cf1122e3a3855725fe161ca7785d088e3189c51942eb85d60284290852308f2016c23886e12d925842238c0a104b611c424545238a4241dcbbe8299006a11c4532827c8a431484352854d2b8e11e42fb452188f611fc290448b8ce20ba417182eb0c9a17a436795c705321c1423c848b0dfd11c634382eb0c9a19c417484710bd21b3cae38299123a012c23c862509160afc3138b8689170bac2f4804b0c4a16e424585e70a46225c38e922906ca15a2291d3ed0d9d14862a195c720ed136e8e185410b2e0a82257c5dd0bd111c6238868680eb016c01b807488e3470c2f384ab2ac61c2c09dc29d027501d620f880f00e90bae31b867105d217d423892d314f2212442781cb0f7e136c175891d095e558cb45870a85d717d4b2c85c105d6183a26dc5f508e24b4c42787bf11fa1b3a238c5f500a6000402d888f08e21b3c000800b04ba170c4028c9488e3012438285692a72240c23d8223011910164f8888f2cb620ea1c2c7290f6e1cc41c2436b831a21d44d084d5138d041e25383b324d213544e38caf00c31bcc43a405f8966041a006c00d2d49001e28084b309e61624295883b1082211c42c886722ca4d7c23888bb0ac61484291854f000e002402f8061080a1c7c36d836b2ba6136c41285a90d6d00160ac92f5000a52423fbc29f0bdd1fcebdd93108923124494e47eb86aa5c62007c00f17d51fa60078b128fcf003c58e47e5801e283a062c00f01891f8e007970a8fc3003c69547df801e34b23e6c00f1aa91f160078d568f6b003c6a547b3801e3da23d8c00f1cb1) (q (ReplayFast.packedGroup 6 0xcc39090b30b2a1c4412c90a72fce1b3a143c1a30136511cbd681a105220a1c21cc69b09890a460d1829f01521f648b2809b288e1a640d081f10e4a609c34d854483e357540d1c09b0d325eb404281a10f321ec40d182f5006602943eb871d24cd068e0d0815d288e1a2204dc56d013602142cf81a10346193c90987d70fb21c748b294470e9a0a443b298270c861ab42aa826524f2252c08d817f03e10a4604281a10c9e484c3ec91650fae1c74019805b175d068e04d9447034618dc019829f124e1cfc90987d3012a0684b6696a10a621c9435687b28347025404281a10e6a14c4b3596a10e4221a4356878081375eb40d08568810b167c25f81a10d56026c35886b30d3e068cbd6854d0f621e9c04284670d0e12d4244872e834706840d185a0815b12d4244409b8d6206842d0809b0d56167c25f81a100661acc34f8467001e0a4421c85810eca190c2ca80ac887314c421c82f509ba42ec5ca93651b0510e601985492a4618ca148c6890e9a548c3af41a383421aac148409b8d5606840d1868701360a466e486b6813706840d186870066167c21c8d0f0d56129c359869f0d62026c17a84dd0d1216043888d830bea14c40ae85951092213c3ea91270f7e02ac2a8929f0b4e13ac2dc83b30a05026e2cf84a70d621a7c35981a103461a1c04a84391a1e026c154805110420a4433b853102ba1b0436585550b2a1c44367c17716d51b2e29880952d4221a4c1346778e4a1ecc33b874c8137026c392874d28ba1cb204dc033012a14c40ae86c1304e0254434887301361f74af846c18a8a59ac32146b783421c122d0d1c30d0d040e081818e8afb00ec64c456d899606862be80810341105e5819292834306842d084c72826587c2b6876b082e276a2b6c5a103425adca6e84c71b890e663a38b9f17360e645d3416da1e243cc7fc90a70c6e12d40b644a3a1ba484a250c375136a0ed2249c6e90e9d0ae62c4949282f7509c58c884521661f74909417385721e2c3c28bda810b1b0406287a6800b193425486a30d4e001474b934f05160214a4d84d70f26153435284bf04ba05ec51c40858926001474b84a1269e0a2c35380850f26153435284c50e2209742138a3f232a28c2042c4a10d2a001474b86a71cc2012c9a784a30926129c04e895f082215b40b986a7010202142138cf501b115b61458e411c8a0154aa84085899a161c9a78081010a334406c44a3837e1692250c493000a3a5c2538e610f62526c250859d09463b02250cea91d8e3b3c21387111506465454c4493800a3a5c2538e610bba1a8c3568e8d1d521ec476784c32936109c2c380851c860f5635185dd0c4908f6261809d09421a3c1c48584810b055401c8297102602aa002c6d9000a1a9c74e40058ad200140b98e61037e130c0428e431d9e1adc0aa8427271a28044f08a830b720f541ec8a67089a0dd411840859cc206fc34a895f047a109c0428a83072e112a11ececb2bae3b42042c69512be130c0df84271506299c226836d06f20dd42498e4102aa4e345198a9714e208f404244938952526c34a84c3013a321c32e8667094a15b461641738f263a9c754869509263aaa002ce6109561b04a4d81730b0e1a9c2ce8ec10a6213cc00246c180ea1ec20b9c45702e63a7235bcec708ae0a2c22794c71d1a17145d84173837e05cc1cb89e08ac74f345c58b091d2d128e0ac93b4890f121c2b486a70afa3a62243c56909861a8c25186950d6e1086261819501962574035801d0d4e1aac21084872bea0b82251c6950ad2130c35186a709461adc24384218d56257c2ac84c30a1616242108ecb0d823b42210c5890e862afc438887f0ac63aac76484212e95158e3ae87910ac5121e75790bf090e3aca337c58f0cdd128e25184ac8ac742cc75384878b12121a256c6ab1d25121e3ae848689471a542518569013a130c35b935d16c218d425684b90ac63a0c99b84eb16c20254a20456399b61f4c6fb8e60895b2d8404a8e6f096637dca2087d309d6336c6eb44a38d2a158c3d386a7098a1d7424b8559095a128c61886a300961a1c2a684c50e222d840bb97e716f5158e34a84970d6e156425684a30d4e30c429486a30a161b2c7648ecb09721d74280858f0ac65c0443b84d50faa4d3c83b8b6119b51b2e34a86a312be1a9c2c486a305d21b0476887110a021b2c9a7828b152a2eb2365c6a309aa327c36f879d187a568c54a8bcc8d8317d42808c9d09aa31e235bc6a700963914723875d0b1e1a8c2438e408d0351c4bff80c90cff10d40bb92010cf2168c0fb4679886a130c0bb920106560b4c07d83fb230e45f4a69959a8cdf1d74300449392be575a209d733035629bc20980cb09260b82322c35300d218ba2b5d7330e6629ba0d8c1b12c45121e25c85010bea4dfc427884d114a21ec2b1856b090e05fca1f86808c8312ac26181ab2e665eac6ed80ca8c4b12acbd4804704ce4fd230cc00725c5181608385e506d50d9e3b881b106cd180655e84d5153917b60a988392c4d0d5e29596a106ad16a62c484c3097e173a2a7c479094e1a6c4108051098215f428580c90a9e59ccbff8d291a3234542c787110a02135464f454f8d3e0a3a272c01f124a111c147923d07a64e9a245cec1213244549e1911a836b60047a1409bad421492025d14900ea0acc1cb84b10136130c05c848b29fa) (ReplayFast.packedGroup 6 0x68475080b51d5618dc0b1873f0922241c275803124fe15f205ac0851cea5a341a54017810a39d400b869b016a0c7c74b84a70b2e0a0404e8671069615640b182032d1a02ec05487d922ca0e54c0a83c114a608dc1e68abb2e665f9c39e8e611572100ca26850f0ae62aaa1e0c4d5072b0d2c0428e7502c6080c05487d922ca005c34d80b505020c7c74b80bb094e165c5268a01079a5ccc0278e61289e11a2101c0851cea058c00b869b016a0c7c74b84a70b2e0d2c25f81a1000a42cc39f87112fce080c190c04f094e13541b584fb08d10c7e919834a816b0d2c0428e75034202d2140c0170696021473a81a10f265a3421c4017802e02b60d08e92802f3a7c0428e7506963a6c00b863d1cc245a4abd8e970b72129c90d84eb17e9005e00b80851cea058c0d08005031e0ff200bc017010a39d41a5859d0175005e0428e75069600140b195710fb61f4c44d8847002e0c7cb4586290dde02b49b78e6109fe50da00bc0851cea55c43ed882d1136058c1a581a1000a063c76482811d663a5c00b8a0b083e1d1c1e096b51d1e094c19085b900a24a021a5c0051d390ba6152803907e50b4665695a319550ab600389f08553059c2c4857085371cdc1ca425d81320d2a12cc4b50695068612c869f034109662b48cd519a6063c71b816316c209a473a41a1831e38dc0d08e830072001474e8e9f05a25aaa0d0ce9f04b2068473a4259800a3a7431b818f1c6e0254042819f1d323a5c29584b90bba5cbc74d41a1800a3a740c78e3703421774ba241a18b2e3a7c0c78e37000a3a7474d86b31d421cfc38881a1159a5d1474d8ea10e2215a42618005094e18120d0c0051d3a1cfc14982a9253a3a5444c84232c990016355869505d200140d08e75031e1a8c74c8e371d3e3a6c0b182591d2e4cdc275937284b3068473a818f1c6e1a9c75080051d3214ac74981611d2a058c2c9842705d2528462387d91cc24534aaa9644800b09740028e8282c31d0c14d83f6800b063c71b81a11cea0ffc74a816104b23a8421180050d56112c5ae8a4a800b0684156800484b3068473a856907fe063c2ce86b304b22d7473085310ac50ffe1ff8e9719aa138a1ffc1a1279a39d212cc1ab14de2bbc6cf41a18ad206840c78e37010a538435384871d2e2d8412c8ec5169239a21c5c5950c3d096601d82b88343130c2548259032a05a40d095b684b3021412e818f04b238fc2d88e8b19be338424386a7056e434474b832f09e6165430f8e69032a25741c59349125651ca174c25d1d05096634a82e9090e3a5c2b486a304b210840d142598b1614ac12c81a285d31a9c750425d8d461a9c0c78e370ad212b412e80850bda39d414b83ff19b5097617486ab1d2619c4103828b098612a404e8c311d423a6474d875d04ba290a174c4ad0072081c17482970d2a1e9c7648ed10f3610c405587db0fae23bc41f84672c7a39d2233c4871d2e17144bc443182c6119c73a43ff8fb623bc1ff84311d35122675081891d31119e261869502a62d840ca895d0196020c00e9651029109be26181950196020cb288ba4800b1a540028ea11cea09bc76185930b4a119a137c695000a3a840c7826f1c7e1d7425482e30d0e130c6188a8f2ae62842137c0051d261a547508e7509120a4c25485992ae21f648a68e990eba09bc730809f18621802244ce75098613342d8859308cd001675080851cea12a433084b1000a13542cc84888963027c2a54489810a119e5439573140d0ffe2138ea087ef1664053c163014e154a143c72922c1096601d8b61292506ce04e84c30949068e0c78e36834331040d4840f0195063e0c782671d25063e0d0919d031e3a0a0d0d1c31d3a39d43a984ab2ace165c73081a11d2a14c41668e9e83431d4c25595671d3a39d473085310b2e266c34d97dd0aa621c443f8ea12d1e1c440d9418f831e081c312418f8962559c0258e97007a0acc730815f0a624e1ca0d8e74830f3b8c2cb8de4824741044568ef28207098413290248137150c3ce88cd0bf61b8412e8bc8810b026c0d080850e090166019978f0fae1c743e9913302ba099493c89491296048c08f800900b24cb41ff9191020502160d0808500ea1a1ca2388ad00ea1a1c0ae8756810b026c04281a1030e1e642f994470e6a13cc2d0815d0fee056a0c3d447030e06843ab4187813606840df855923861a1c0ae81a3030e484c3e987d70fb244cc41f91650fca509cc138609031e1ab42a1418fa4261f5c41f94270f1e1c7414f826524f223fc92d894b1292048c08f83f7031e01648c841878342470c34381a3053e057404d808504b217dc1438543030e1b84032861d09b61d1c2fe869b0c1223343aa859505231c440c641878136068401c82d119b617f43ed869b1136061c30442878342470c343809b0d321ab422185fd0c121b8431b873f0072241a12cc1a123861a1c0d1829f03e3057467641a38342026c3cf91c30d0e0574279879f238622ac343409b83421684bd681a10136121c0d181f104b21b5431d42598342026c35197ad090e016c0f8934d095e41da0f8c1a1010a026c35187210346193cbd684871b0621243ea80332bd654dc05286f504a6059c2f18b3a83471a5404dc09b0d325eb404281a1288e068c0ae8b610e6a07c439241a38136511c0d1859f0d32129cbd6808503420a1c3c987350d36))) (q (ReplayFast.packedGroup 6 0x33e06785e6827b10943fe80ff823a55a2079c4b50409033e04285ce815b18ec295802d0c6e00143438001012a243203ec4eb024900b605680010c760014343802d00fa17a2056c6ab099501f636a85ee805b1a8c26540178bd647f2002c63b00ea031426540018ad2068c0d0807d19aa029c73a81630502130c00b800501fe05c4056802d0152032c3ec817f229a000476090bb0b1a4812000c07d01fe05c405681a3034233540538e7502c6000407981c0805b0684067833f06820b840c7800500fa03fc0b882c3034633540538e7502c60a0401680170152293c3ec914d01e63b0485d852b0b1a058420f8a531d9e075c28e840881e7068403e8cd5014e39d407f817101d31a6c05d40cf80fa335426180cf0022031c07380e919a62702074c0ff00fa05c426180cf0022031c1a381a119aa029cbc8844501e6063c00282c3034639d40b18a472176000475940cf8342063c002807d01fe05c41618cd5014e39d40d182810986005c09e80e902d201ac034928d06b2299c4f280cf142505a6261809d018e039c94682db028103a666a807d01a6130c04e810b01d2007c08bd7910e56039a074c1a30502068403e8cd5014e0014261810b01fe063c0b880e9027a0b0c069809d002e23b40358359251a299c06587ad081e58c429d811714a2296c5098a470ac242da09ec1a100fa3354053809d005a0c74894966e81ff01f4069802d02d25d3c07f8319027905a60d181a100fa33540538e7502c60a04002818f02d104f603e802d0986335409e81a9034a068c0d080a71cea058c0698281013a00140c7928d00d6039c3958169809a1aa209ec0d3018e032cadb801100d20c6c207974f0315029e261826f2f1206540b4867b2ffd01f666a801729c2068c5b082810342001474c8e931d3a39840538e9500fa39d42c480051d3a005c74c81a3050200b409e8ea10e7e1f2cb1785b924623a5a09ec1770b46281a03ed68d0b1a060ca538c5d0fda546403e87d310ee44cc006813d080214442b340a7800a3a7400b8e9929c2068c1408747047239d42c680a68473068c5b080051d3a0e5c0008e9f0342063c1618cd3002e3a6414094712ffe03248d7834304723a843aa84890f96128474185b92c6508e60028e9d00021a6c74f400183460a0404a80010afa08e405541c183823aca151c1951a01049625384792b71000e29582b88003049404a84a7005a005c0008ead216e12e490d85b9281d000609284a7005a005c90d804f0b7211a418b84791126548c00080030d2e3afa11cc01703421f6c3e9889b2d4a3a94b4590b68383063c722816703423aac14e80171d8614ac6758cef07e616240008cba824b06845ae41078a521af2016c34b020e13ac00b8005031e00b474b81251c8633246638e3f1c8a14ac11c8e750b1a0a8471d82af10c221a499596491c62490c1518e410a020704b8942af824a063c0168e97020e391427580051c860d2c11c8e75002e38fc2c682a11c76331c6648847001a4bd4718924305464dfc720400380065a9211cc18f020e049400b8e3f0a56063c34384c31c8a005c71f80051c860abc718809928460c8c4248e4726fe19d2092c02d1d2e041c00b8005012a049411c816316c2059c73a82af0dce12dc2d886ef0a56490c151854d26fe2124a1187b0855f06841374239869608e4157829f1cea005c275831e855f39d42758281072908e6092802d1d2e0d2c2758017000a08e476092ff10d221cc42387dd19b63a342ee937f1d8d08e61a5829f09d608e405587d922ca4bfc00b8e98847304940838095005a3a5c00b81a1000200e411c85b11d1609bc2ee94e128723afa11cc63709d612e4a204125820e0d2c2758017000a3b34761829f18ba39d409292ff10d221cc42387dd0aca02aa016c107069613ac00b8005031e00b47668ec31c8a00ec14f8c5d1cea04945f780aa824b1e9c0c78e45034209bc5b0402d820e0684002818f005a390c3d88125002e00140168ec1031e390c01d84eb055d00b60d1802d09d6005c1908e98805b041c00b81a1031e00b471f85b1024b058c5b0826f1ce900b625c852b069613ac016818f074e1b9c25b86870d4a025401d829f2a46058c5b0940f0dde39d406985b90b820494afa82390a990e9e0c78e370986054c22b816316c239d45d2895d032a5e240358069019619ec2078b3906b10d2e08384eb002e0684002818f1d4a1e4c66c8e391b6e3aa475584c30c6e12e41e0834b1d2e0e9c1908e8502a6058c0b3804d1cea034c85381952bea04941e6434b83421e4c2618db7031e38e466c834b02a6058c0b38e7501a6013c853895d032a57d403483cd8cf6062a1e0c01703423a9425c80051d5218dc0c78e3916c20d2e0c781a11c72025400b8822864314ac25c8637012a00ec97296a51b9a1f7441d80ab0ca2117a083c1071cea068c275834a820f1a6c34c85690992068c14084eb020e3a5c59c8b372ffe056c0a98b61032a19ea083cea10b2a3a6c38880170ad256ec25395df09920014083949b2bee3b0439f8320820f1c4426a8463193e329c2808017000a3b042e1873f020e3a2a1cac017000a3174760434b8502005c18fcc5d1d310a060d0800516be3a7205ac2930a0e08ea00bc18f1c6e06841a58b5f010a39d400b80b508f2214a101c16319d902d600b86ad002e021473a86990696) (q (ReplayFast.packedGroup 6 0xe41528bde81e701bc282811904e20cfc38d8ca301e61f9c3298dd505d103ce9b982e70fd102b62aa83930d661512048c903009e11ec35883d7127613ec25382770122253c2f8855f095d027e09f85e680e31c146e480178306044c0b480ad002e000408e807118ae17ca00bc0410fee015c095801700e21ed43b4878f08ea17cc370852b0b12060430e8177031605743ac809f01a657d4079948712e24bca0c5c039012a336c63083f281e705dc095804101a65ef4b7e95f5290e064c4da92f2802f015c04287f7002e03cc07fc4bd0d42118430c40f389e604ac02085c9281a3134421815302ce03cc44d978701a65ef48c296fd260a065c0c98b391faa26d497981f7004e168c85f405780ae03fa056c183022605a43fb80ad1ac61a2a056c11302d21fdc056806500024a2c38240ad810a060c08981690fee063c5ee8443031602b40078531092a01c430e858905aa3284591418f8306044c0b487f7000215f40c784f300e215e430e418f831e059c8fe861c831f02ac3eb87d9107e4594a1392ff00e1062e0428bdd088602b400784950eb105a6089879f023b13cc08e91fc8227060c0b48795010a16b40c5800108f624ec481812b012256ec280811d0226088c5fe411382d2062c000847b127604740c187950256024412989030b7213ac04285ad0b121f143e68503022600e45f9858117be42ec6318689136e0bd20c5c18302d21e540c5811d1305062e04295c90b5905a60c58001030600140c785ef010a484c3e987d7108e1c74aea92932b9a096c0b485dd0b95063e00086910d3204dc2a0418b894e060c49d890309d613e427d85b903161de439f8595031e10fc34884830bd64c1435788990ba245942ab87e32c4e26dc4aa86b4831f24ec275890308f6129c04a8085025602440c785df11a60d5c436864f10be1a644b18720831f094c2dc829f260a1abc44b88650c4e4aec2e5418b920616e449d84fb08f6129c0c18095031642cc349829f010a04ac8c590d101224c0cadd801b0a5612cc280940f0c8613040898875169e088cbee8c128317060c027847b1276179c042812b0d5a168c04893032b7618fc5724183a79a1c1408e8183099616e4ab887db113604fc49d84eb2bba2e2a0c1c903027f5444000413d8b2a2f7a08fc7950e7e1a4a08ec7f7099504162c385a909ad03fe23b849f0d1618642e84067a166190c47c84e6802f03fc22b80670b6a08fc27992572fbe005a07fc8ad01e7589c0ae80850e461f843ef8618817f589c456408f811e24ec38240ad8b9612ec23686190a85023e056808f048a019c020808901d609240778353017e16d48ff83412f4a1354171962704e502fe122806724ad023e033918b011d005e34880170d15023e1228067241e1a1c12485b50082589c04740ad88fe02b2047c08f01d602fc07740ad869a0d241aa840680e31a2c04285ae8017360c98a827c800b18ec0028687005a002c0568071119e04f2056c00100161c0431d838f0059002e05685cf010a179c31d8001001601c40028687019f00cca28942d0fa501c606780ad005a00143438071010a03cc0b486910a82177447a40f380020014a88868680e312f42e585df0bba2c642d7400b8c7600b40028687119e002a02bc0850bcd002e0028687005a18ec3d080cf015a00b400080050d0e00cc31d80ff28a21f6c44d807100160c5c2df807101fe00cca2887d922ca1f5c38e81630b2e087c91492530d3a0b549b383f904aa097c02b852f09d901c622986ad08d9002e00080050d0e02b406780ff005a18ec34e86870c6e0a9401980ff28a21f6c44d80711006002c19c833704aa07ec21481c90421002e34380ff02c6002c1fc821e80e31d142e38658801700cca2887d9229a1f5c38e87db1006058c15280f3001601c412f8429106a20cc19d859703a2041408e873d0a5e542208ec09528a21f4c60e8163054a047427a9502823b0a9404a852d0f7207f4104888d0e8a4ea207fc0ff0b561acc2ef40ff810a1a4c35685408017002c07f825f06ba084207fc831085103ce1b1811d2301033e31d802d0c6e001434380010066484c14f891f124e1f6c3eb873f113623bc401871d0caa063c06783112ada1e8412d82f3059e04f40798211001601c409092130fb623bcab6825b0fae1c74019807106c60a7c17982cf0c6e200c188818f124e1cfc48f842b106a047c19d40f380660d7407980ff0f8104f624286ad097503ce1ae83250855033e016863b000a1a1c14f86370002484c3ed889b0caa00cc493873f0df2033c2de85bb01e6139c356907681e712bc38240cf800a02b4343800101e61a7406740f3800a1a1c016800124261f4c31d8637031614b4056829f123e1f6c899870311de063c3eb871d0066249c0c18163083a109407982ef027a1eec07f833b0fe2068400481a31052253409f81908347058c10f41a18a5a00cc04a80710f72073426c950281e70a7c90987db11de18dc44d8655114a00cc493874511fe03cc44185cd09e222aa079d21d01e5063e165825705e5062e31d8005015a1a1c000802d053e18dc90987db0fa61c0c3ec914d0fae1c7445288ef0066249c39e8745105e223446280f3059e0b2c0ff8183006602540b1813d05ee098c3fe811d00ae12740e7413d85de04f20c1c0ad019d05a625e808509ed058685b80850c35) (ReplayFast.packedGroup 6 0x3bec7a68ee70c6e026412c411f800a099c0b4873f098605440d894130d3e1ac4359808100ae06bc000818119f23baca2e8d830bea18dc76d8849259e09ac0e582c9023e553cb444181800a003c39f84c30002060477f924b0b32016c436883f10be45b479f84a70e22048429397e7031a38b4275872922860ecc78841818a620264b35800082d3001434f86b10d66015c0d780011dda3d5498e8f4e82a3001434f86b10d66099c02b81af0002054416f816903023bb47aa80990a6659aa0c0c0050966099c02b81af00020c3c775825d1dfd05a6002869f00ae06bc00081579dca4c747a341519e863d347a78ee7037218dc25c971b238d052e32581b280cb0544032814a828f00cc3f9411f8612001426182fb06063f5492280e6823b00140d7800121a214ac08e8b192a5e3d5208ecf410a92444a08ccd832235015e359805682271624295811280af1a7c358811900ae1dd4355811f023a1ae4361874f0316051c00284c30a161ac40ab8180828f00142d284c305f617fc705814702d1062e00284c3032a032c18187071181047600284c302720bec040811906b2015c285811f0d621dd408e815704d206020c1c7430e7e42ea0c0c1612079055e002858f035e00040df81210b4a055c388805e82af06fc00284c30a1606bc000970304ce055a08ec0050d62130c17d85ff023e015c35581af000204742d28169028e54441338f42828f00142cd81af0002048426182fb0bfe1c4409d95110bea099c7a3413ba7b22be208ec0050986065406582fd12ba007421e86b100ae047c08c87750d56060426a84d3023a04ec0f682d3028e1d5485b820f18ce300c1cd8c5a827700142618119032a257400e84d3023a14f426a80cb05fa0c0400f801102d61ac417d85ff00ae1aac0d7811b23060dc40f3822f0292122c6129625228611ac643813a830300140ca82a303ea1d548c183ac82d3169482f906120ba1cfc2ca87110bea0b4208fc00500ae434435880810d56130c17d85ff0a16060408f8183037e099c0b44183800a142c00290d1030605ac0ca8f531e9e032c16489668307434428085a520ce16244b5411f800a020402b90d103021ac435581af000202540c1811f20ce18c4835411f800a020408f4183998243420c0c005035e000471795cd109209a413387d520da514c7aa41699e9e3c0428085f518f213549ea41618eba14041e5970282af445c7a68cc120c9017e02d805e8277440458c8f428273001403481a5018d047e6ee8268823b003c0a887372741046600284c305ae06a406541138066055a082c5e30bae0a2a04dc0570135040e0818c2281ff0124a5440f380ae023c04d40e989aa03a4aa0850d154903a62878513154103662868ad4818b0a6c1f440ad9de6099477d409f8c82001204ec0050a7206cc0d584c7286e161411e859d0e6658a204dc1ef0009024e87089351e3d0246a098508811f00144e680050a7206ac0888d9d000a023c0d5853902a20b742638c4115de134c537408f800a06ac26380ca80eb54b40024071a076019e48a8ef080cb0f4442b40578d66001401684c70356032c16c86ab00ae134c2b54057800a003c0d58539003a054403484c703661cdc00b85090d1d00e67a78f1327863d52016c1390009005e00786cd0705003e04e8005802e1a8c00b8695000a005c355802d00ea1a1c01d845700ae019c01c81bf00ca2f74007405780ae019e042803880af005c03a8687005a17a435386950d56019c27992e31082219c4b1871101fe24642ef400f801e000c2ef97d502c100e60168457002e01d434393cd00ad00b601680170d2a1a9c01c85fd00e218242fa87110b2a023c04884d52aee322a048c0170d2a023c35585f30d4e320404d8caa811f023c2ff4039802e1a5401c847b000900e600b86a709525f9c0278695269e11aca9f8669002e1a9c355869500ea1a1c01c864f0c8614943888297180100e600b86a70d5601d434385f52276322c38890b3052e139a016c01700ea1a1c254864d0e2611742a186950d561a9c01687210a8a240c23d893b0746165432e80d909d641dc01c829717be1c9425892430b962fcc31940718ce2001200dc29f0569005e03887050996006c0488001002e1a1c8e185e722da21143e88267245617ba048c4cb002e1a1ca9c82932712054c255956706ca01c400d91c3018a1c1404887472fba1a6c3b240918b82196c04888970a6220fc4f887588123196c44b8899107e45944f885530b2e1a2a038c0170d0e01c4305862480e3005c34391c30bce01c400b813b0d0d01c600284cb01d2005c3a986868037132c00b86870bd2031434c863a802f024400b80710126067c38280710256005cb768041010a129c23d893b0ec2462c35995bb0cda2b0400d97e70d8a488a049c01700e202145a184a7009e0244049847b1276240c34f812b05ea1accadd83d70b025f9c5744091802e1a7c002407181221e5409f809100e2013c00b847b12061a7c358858105ea0f5c2fa86b309ba4b5cb94409180e2013c2538017013e11ec49d89030d3e041427d86b107ae024431c85410bea267464086b3099a1a4c08f92d710ea0a42048c071013e240c00b804f08f61a7c35883d70b7224ec27d84f909d6129c082806f0102058c048866d15821b1405680f30d6612c4089839305ce139a089c7e70e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x486c34d8005001e000c5c284650d32023c04284a70986577c27d8059009652a48c6875310ea03d4ab989210172183202cc00f000600144818699170a119427d84f92bbe129c4c980850002130c07280eb08962bd4ba0869510ea016407c8103025a000c08e960b00a903e614980f880b3000c04286950d32023c2ac890300020464859811f1f9a419c6cb8d9500b104660018903010a03ac57a97410896039408c812daae60f4c5bc82c08233000c002800f094e130c4818699170a119427d8875010a03ac22580e509f2577c2758993000203e408c811d2c165df208ecb8917221e1c5c740f9810a000c00284c314ce11341a28233047503ae00780050d3213ecaef84a70986047434a887501d603e41d686830d1a1db43b380ca81f3000c48490b281d70014001811d05261a5407289030d322e1423284f9094e264c042800101d642cc7a78f011a523d4c1328597046603e45e340eb800a003c00184a70986023c34c8b8508ca13ec08e869510ea0394aef808501d60eb4779868d0b2a277208ec00301ca240c0478699170a1194aef84eb010a000408e812d01d63bec77987110b2a09945e540eb8006240c000859b024204ec0dc8f29084e2ddc0758b448277000caef89030e222f2c6538afb00aa181cc0982290b6604ea096c00321663d3c7808eed024209940ac8597161603ac56b411d8006023c0428001023a42cc08f813720cd047e01993a317310476019808f010a0464b138b990fb2453408e83271f990476019813c8233000c019808f010a1bb4bce87d922ca000c007808f010a04642cc93f72a062f7c29492f71ff5046609e8fcc81cb001400780031206023c34c8b8508ca13ec27c95df094e264c04280010986094c145848d110e30bc2c180e502a605f4071869512e221d414d828f067a0dd418386d7016a16dcb65805323e60eb422a81039e0204842ae40e58006001404289030d3212342c18c2f110e0a2c25389932ea60c1c36b85b7048a26d41fd8005049a039a061cf4f2232051c83340bf8006040a052c0030581015e0028003001e224402280632b06240c49d83550116451c10c80ee804b000c82085eb1ded000e3558002801704b401340038006002c34f802500ae001404084c305f60604042811f033e02fc096933080af0014005808109860bec0c08003010a1a7c08f819f004a02fc99881af000200cc0508057014a19fc3589087016202ac35987d9018645940ab8315157e047205fc005023e025402b81af000237ec7018fd11ad9029600280250006047c005819f0302020404284c305f606bc00080330142015c91d80b1089202ac3e98847017e4cc419686b10d660292061c005035e000408f803309de063205fc005035e0004ae68dfa814b013421e8275070245dc45780e112610096002800b0302020426182fb094e1ac435997e7014a4cc49008343087a009413596b8804b00142618057001606042538081010a029417d9201266210f435986b12fce1a7c012801d01aa039c05f921b01ca0c041c040bf800a46c4b95853f0365009600780050986002c04284a705f6015c04080a503024804012829b266210f41a186b30d625f9c027869f1862000c08f80a1004e00bc3aa8283058a24e45f490bf09420ed44fd830d01ea030c93f84d503e90296002800b094e1a7c04280570295002e00280a500ae002c7e686b1023e000c04a81af000205e481c40a5abde002e0058005023e06bc0008033017e015c34f8ff080171ac400281af0002047c019805704fa002c3e487d521fa029205fc1552779000e34f800509860bec0c78003035e000405f80852206446c25386b10d6617fc08c911521a2213c2fa87110f7e1844130909910422b1a05fc005035e000408f8033017e1f4c3eb88470e3a09f40c940bf800a02fc0d78001023e00cc0c8956f0325046608c9114832700140d7800120d2360c3589062832321443e8903b000a06bc000811f006609f20c7c69f000a02fc299811f035e00040c78e271c521ac426195cd0a02330488f82fb10922134834912710ce06043599331224a10f42c7894527fe046c0bf81ed02ee2afc85d418f800a06bc00080bf0a660c2c28085590986142c17d86b30d6217fc8908c790bea13542c48c9c817f001408f8057035e000426180bf0a16404c6608fcd03021a7c3598775203a058480f40bf800a015c3589017035e000408f8033010a1a7c7e6800b2039000e02b811f017e00140c8818f085e10f408f815d010a0204261800305f6383c9984191810a047c02b8d771aea1864809418f800a047c0ae8531010a020422b81af000200cc261818105f6000c707942709e6524ca4a9331240220ec0ad85870cfe44cc0fa90bb02fe0ea496f4003800a06bc000811f0066000a0c6c11f163244120abd1012212471c886411f84ce047c3558f1e82a30564290411f800a063c08f81af010a1a7c13380570002055c002818d035e1a7c1338057000205446548eea831b099c34f82de82a30014359818d031e06bc0a8418f800a047c359818d04ce1a7c358808500ae06bc0008f4d036a3b9a0c6c005023e099c34f84c305f61ac42ff80850a163d547a497311e9d062e0c6878318cd060600284c31be1052e36186c50d8e14fc0a541699df6191c7734151861e000208fc26702d21a7c3588057023e) (ReplayFast.packedGroup 6 0x37bca6d80c2804f001400184a7293611e44818019185e1c24383835506a2130c02c8051004e1de435a862f023e13940c640278006001425383b3293611e44818019185e1c1c386805912be000401390b31bce37bc35385f51bd618dcb0e82c901ce4e9c078820a804f000c00284a7293611e44818019185e1c1c02c895f0002009c13286c881871c340c085f51792144c5e140278006001425383b300a2526c23c8903003230bc26180590002389471086a71c36009c68c92f101ea03e2013c7090e0e1c3404a81552426041c2bd4019800a129ca4d847900b2130c481802700961a9c0c7813d02ae006486b80050006130c02c84a7004e240ca4d847900961a9c0c7813d02ae040c61e805112be000413286c9110e028c06189b509ca51cc33582b7188218320abc00500061a9c4af800105165df40ab81731472290c3648373232a126cad18a2f14620d6c5208451076251820b9cf4f224628e412184170a2a577c8c1850d15a5055e002800300025df414586a712be05cc042819120ee055c8888efa82e7000c00280012efa0a2c353895f02e6064651c8a430d921e143be91952b462e9a0b9c0050986142cbbe86a720ee055c7a681611e85055e0ab8a39048619ac8ca8172827b001400184c3094e0164a4d80270d4e063c23c89032166006409e90f30322142c0b090ea8323001400190b300020214a0990450242166c4f7860123065d0417c418f801e0014618811506cd006600780050006009c253949b08f2016426183b30d4e30f40288903031e03e45eb811f003219ac03583ad14ce139208fc0050006047a0c7c0050006130c02c84a7004e040c353949b08f230f40288903110e028c06189b509ca51cc0c6c66b075904f600284a7004e1a9c025949b08f2016448180cf027906060ce8d82819f003c002800321660004261805504c2421406780bf010a30c428581610bf104f62538181027a486a0c0c0050006129ca4d847912060a2c26180270d4e01644af81810f121b220c0c00500060a2c23780110c5e0d0424d917e82af0a5c515413d800a47fca0995ba81b3036456b41198a3614545dd40d981b22b4a072c00317e1009e02780050006130c02c8103094e526c23c8903004e1ad423791ff01ca0afc8c6809302320cfc6208f0d0006024c15f800106e61b7c3d1867d127d0466bd28f0c81cb003c00280030986016408184a7293611bc8ff8479004e0394073862f048e0d0401797a501c652a408c40c5801e0312072c0050006003c261806b00b2129ca4d8479004e040c8ff80e5067e0b8406586b5086e1d4c19582c1027a1e8c062d615018904f6001811881cb000cbd287530231009e00280590986014401380e5065e03e208bc005001e130c08b40f9800a000c11a93a7040218ba072c0050006009c25383b300a2526c23c80590986257c04080e5020603e4a5482c3023f0aac91e862e81f3001426180f92f2203d49d34103800a000c32240f9800a003c1ac806b236e038c39540e5800a000c013805909860d0419f88db0c5d009e0028003001e129c1d9805100b2526c23c84c30d6a240c246895b23fe028c8d5828f06ea009c07280cb070a000c002800f094e0ecc02c949b08f2130c35a89030002255c3db875b077602142bb84a50c6a03e4090810281f340f44a8903881cb000c0028903094e526c23c88870146016417040c3800600140518059098618ba051c00500d609040734027800a003c0018739091a47fc4ad888704a6130c000834106ea0dbc1bd862f003a014ca398293004e028c209829b01860f9407240c387d6054c22a8bff0205028e0028003098659140db4059801e00140018903094e130c02c80b90d3203e406194710d36032434a87ab01460a2c8c7848d185e46ac1478051076646241ba819503ee038c14d8027001e000c1ba88b305860eb425090be8147000c00280c301021a5407c811f00a2028cbff8157065a4a02051c003094e047c1d984eb0d3602e434c88210d2a01644818001068a04f40aa90b31bce378c02d80a326bd055e002800f023e030c253869b01721a6441080810d2a51c402c84c32ffe0ca421a93a7054645c406380e70536076434283eb03e601fa0aac24304ca386c62b8e0a8297000c6dd413d800a129c05c80c3293603e4481854e823f000c34a80f90476001402c80c3098602e434c84a70d3603e448180050a161a5408f8005001e000c34a947100020dcc8c191952b4607d40ca829b0cfa0b0449f411f80060b04786411d9df63d0c2cb8121158903ae0018341069a1132061c00f000a03e405c869900b2240c25384c30d361a5490d84fb2fce13ac43a813b0186046c0859741075a03ac86840c3801e0014001813b0d2a486c27d887509d65f9c000811d023e094c06183ad0a8e299c226836d0b3601c405f84e92ae62de2061c00321660994061411f800a142c00280030242047c1d6812d14ce11341ba851f0a2a2f1209dc00f000a188417580ca825b001400183ad078e299caae411f800642cc0618f012baa41aa08ec0050a16040a08cc2c104763c32081c9f313de144c4f640f98006001497880b90d364634983957329fa13ac02c912d0f1224844818001046e0eb486880eb024240fa075c0010b122b12072c003051646ac4da94be80b3016405cc4a7009e13542354059894e)) (q (ReplayFast.packedGroup 6 0x45496c85350bc602b42f2869b0d06208478088750b2a04b2010c00500420114000801b012202b426180bf0032015c2f184630a1602dc03380728123000c00284a7098602fc00c80570bca0084231918d25e2024428580c101b22bc438d8341067e559c0db40d9800a000c02284c3302653cc8a481b6818300140018019008a49cc05b8001094e248434d88212ae608dc1d690b304ca419a048c005001e000c00c8045231a49cc02b84a72ac64bc426180bf0102178c2ea85e50042118c0008115012214d400b86830d3620848f19573075a40fa048c00301221b5c05b8d9104ca362205fc4d50041019e0018293231a019c77e40578182015a05bd17f0dd617c406c811901ea2ef2048c0050122142a02bc003008a0a2c00080bf00320084231801b1dde3bec02b84d50d4e1a5478092d71dfe1c445df88a72785015e0018021008a000400d8efb1dde0a2c05f8efd008a000400d945d1dfe016c00c846309aa1a6c78092d70e2238b44538bbe8043013c00180450002006c00c80210a46088c8c68ef0804300140018057003201ac8e7927f0dee129ca4d84c3008a000407685e3020e02dc8c69563045604dc1a88d911b12364c0108d8b188209941cc4137800a003c25384c3003249fc37b808102ae1294bfc80050006130c2538057003201ac8e780ed293649fc37b85e3020e02dc03491ff0d6a1ebc8d281372079055e00284c3094e015c00c806b239e03b4a4d927f0dee178c08380b700d247fc04084df035a14dc8d286490b4a40f43d7813795d240e2076c00500ae006403591cf24fe1bdc253949b09860114000801b017e030477d8bb30bea3bfc34a869b020e3bf4780873f176d0306025862480af001400c927f0dee129ca4d84c3018e05fc02b80ed036614a42b780c100964bc497d81452399030600280450002129ca4d858700364ffc77c4057800a130c253927f00ae006407386150dee526c2f180c1016e041e00787a910e90306007918d25e208746c340b78032178c022800100363bec0568efd176e2ecc2fa8eff0d36030202bc0050006003c261979100321bdc04080450002006c2538c2f0146148c1118225091a0a3c11385d5231a0dd427080e30dae0a1c1f8873709423bd2022c00500c611ec022808d077e015a02fc18b191d006e00780050032129c261805f0036021408384790bb6175c356949b25ae04ec43a85870a1602dc5488a99185a143c56290d0820f01bc00c81070bc65df404e4107800a0214261850b00de006404e82652efa01442f2810708c604dc07485f102ae2a844f58515153d055e0ab850d0a2227ba0abcaab0a3627b2074c0e915562a7c28c8aae826f01bc04e82652efa014426a8107800a0214261850b0032129ca4d927f0b0e168c275806122ee04ec61680b7158a446204ec00500060214261850b0032027451980a30c5646ac05b89e8813b001400180850986142c00c8463013a028c31591ab09aa2bc204eca37146a1434288850f1472278c51f85a3230501ce00180a324e618ac8d5840c803701cc02f80a10032006c2f1977d026e041a039c0190bae006e81d805f003216e400d903d0d3201cc02f92130fae1c74bbe929280e700142ee809d003217542f2805f24261f5c38e87d3108e00cc05084a7026e36446c7805b2b9a01cc82e811b011e264c96e86d701aa0a1204ec0190b72017c00d85eb268e419202fc09d019e000c34d80852166017c2c790aa80bf001400186990032032426180850a16129c34d813b22ee42cca388db702ae526c2318af1113e05cc388805f1bc648020b9c003000a2bc40428db71bce43acbff850106ee234420541578006021485680030e22055c28090aa82af135463d40cf800640c204ec003003216e40679049013a41142fa8d83109e1efc3078003208a360c42481cb014216e405f85e3208e019c9ca413d8e224a7a04ec0050006412401980190b72129c26185dd0bae409482386ad054a18dc8598655112622740e5805b096a211c3ee832308e602ac82184ff013a1bb2067c00301420064042813d02ae033c2eb86ad02e643b2067c0050006055c04280190b72129c26180270a16033c2d186a7293643b487884632b9a14040bcc5f5109e327464987bf0a324a7a067c003010a055c0378019094e42cc0bc90eb21da1c442f180cf030105e60018173a16614ac1854157800a000c042806f0032130c87a90ef0bc604142eb86a7210a43cc285917703ba42ca09ec003010a36dc00c85b9027a37bc87781570bba1ab484290b3054a06243e590a702ba04944db8ffc82af000c09e864d1636000c04290ef2b9a2124893864d0d6a16246bc817f02aa14ac57b415582ee536209ec13d02aa168c00280030c6e021401980952a46429c21d82a31246000c87581791fed0556001864d0d6904f600180190b721ab485980050006021404a9489112622648b298272d4a378c0538ff6815b000c05641078006411477d92930bd64d1207ac511178103c6ae68d831e8d018600780608187140486840b98006112c4d181c480b300141fd80f72d26031a00cc0b90031009e4af800480330014001805912060004253949b08f200643838c2f004e030c078977d048503c60018de71bde3684a2e8dea818700140018027094e526c23c8903003230bc384805912be000402581571bce) (q (ReplayFast.packedGroup 6 0x4091977d017e006c0df8035027e042c099804f06fe090c93f413f803601140008021024602fcbbe976081c7038c0174123808a00040918265003600840df80190b72048493c87cf0f7e165c30981990e1e604c0da813f2ad6090e26a8242827f006c02280010242048c93c87cf0f7e099406880190b72184c388824f008a000400d812124f21f1c423805b25a603447904123804200642f190d3027e129cab180210032006c02280010b72048c85c4165822a005c96c413f8042034478e41238b2e0a740b287472ac236943fa40d18036011409f40a7803a034412e4021808a000401095110035000e00181228127000c0494071800601c2002c0050006029a0dbc6790009050600181b70009003e0018005001e0502152c00307c60012151c00f0e6d0a6e1b3800482db000c0b64297800618bc00241b383660012148c681000903360668004851f003c2088004822b003c08a428b801e0e22144c00f075d0a1e007842c8507142c0024279800609e2140c00305d909f6007887484ef003c1e1407f801e01fa13ac0031db109ce0018e0c84e3000cb54426f801e000c5f2426b80064de2134c00f1861099e001836084c724840024261affe001212fcba5000909763a0800484b3000c8dd42578006271212ac00313c1093600186ec8497000c4b9424980060fd20f5c00303d5091600188e2847f000c46c423d801e198a11dc00f125908e6001823a8467003c4c2422b80062892114ca670009089e0078980844b003c1254083810600120dec0030379088e0018440843f2574002421d801e259210cc6d300090846a6e8004841f000c853420b80064772104c00321650816bed800483ff50dc002410b821600120fed791000907eea09800483df4f1400241eda79600120f3c0032ce10786998800483bb4a3400241d7ac6e00120e8d61b000905ae0b58004839f526c00241cd800655ca077c00f01dd072e00787288193032400241c98006491a0e1c839000907064758004836b000c8d541b1a2fa00120d7c0030d6906b60018ff680d701ac002406980d200120d5c0031e5506a600190ae834b000c82341a3800643b20d0c0032089067e00190ea833b000c821419b80063fe20cbc0031a1906560018dea8327000c6f14191800643ba0c6c00f0949036e00780da8313000c170418580063f9a0bcc0031ff905ce0018ede82c30b74002415785b600120a3c003088904de001844a825b000c22641258006111a08cc0030585043600182bc820b000c15f40f580060b1a078c003215103b600190aa81cf000c85840d9800642b2065c00320dd031e0018db8818b000c6da40c380060a22060c003051d018e0318004817f000c14540b780063c1205ac003210102b60019024805f003c017409d81960012048c0c7000901f6073800480ef06ac0024073832a0012036c19b0009019e0018f2680c3000c796405780063bca02ac0031e5100e62638004806b130c0024021808a0004010803504b611e42388018806b0f542ee8f028043000c7ec800307aa00642eb801b008a000401095111e5500862ee80190b72006c1ea80210d32000c8428f2d054a058c03640218ef2006400d8045000216e42cc8021006651443ed889b291201f400280030032175c00d8045000200cca2887d922ca058c0a38557289a43b4706952d1ff50086001800500360f5400c85d70b723caca44889922ca492c76f812509d60e4c469815310723c9a00dc021260e0014001800f0986129c0108085006a526c2d1813b00ce1a6400c80c90a1651c401c92d7008a000400d807300c2015402b85e510ea30b2039c003000a003c145822524e646ac14785e5030a0dd443a8093018a02d416980cb0e6e5662030c085176a2ee45d6850f0a2e2eac568806103c22edc5bf877b0ac24342033c003001e001401c84c3094e008404280352936168c09d801925ae0114000801b0d6a17742ed862710ea142c033800300e6096c79390b302c23cb2039cf111e1605847894067976a2ee45db8bad0ef6030a01cc003000a130c2538021010a00d4a4d85a30276006496b80450002006c32685e3020a175c34a866700ce142c0008bb517722edc5d6877b0a2e00e201ac003000a00640228001003611e401a806700420214261850b08c601cc03b8f4a80e7000c0028019008a000400d8479006a019c01080850986142c231807300ef041426a80b680e700640228001003611e401a8067004202142dc8f452b9a213c3df81c31ea61a6c6318f5080cf000c00080550bc65974795403589aa001423c8035004200648bb80850986142c23180e8806b0014001801900421a6c30b85a3008a000423c801b010a130c28584630b7200d479494bb1e5a05e40784035800a00842d1869b0032011423c8001003600d404284c30a16118c2dc82651e9a3d0c28095cd1092072c9ca82f101d204345424057800642cc1328f4e806b008423c80450139008601080190bae17743128003004211e400c86230bba011429186990002006c7778ef31dfe00d412d805b176a015c4498897108e1c74941851700ed015e00180450002006c01085dd1dde3bcc00c85d71dfa0a6434c95db1dfd00860228001003600642dc80911df602b40108eff28be0cd2010c005001e008402b8019094e130c05f8081008a000400d809119fe) (ReplayFast.packedGroup 6 0x1c43ee947f1ba600147f741e5806a018c0cc829704825be20dec017049606d40de90cd010a4f3403841bd836a005c125852b037a500c03841bd802e092c0da81bd1ba20a4404941bd8dfa331430c41b583563c7a0d8c063025e045a0acc0350a6250040ac817f283a018c04841ab9a0a34246858d07002e092c01a81ab0182060478e89f1000e210478d9165036106ae0498239002e092c01b829303563ac4420916503625b0c78d41b1802e092c049808500ea01c4a588edc8357005c125809302a605dc0b8807117f23b720d4c2a30199043e1bf89f482130d0c0878109044e022410a826e833f06cc0188685035d054626a9702828f028c14b40f9827203241ac4087802e3c6201cc0f3010e021412480f9033e04dc01c8229028e0dd41b6808502fa49f400b86a701cb054402680e482a303ec07b8ab50dee0ccc072c11901ca27ea07cc0850072018c02081fd0416051c1ba8088810f021c042803901f2018c00b809102a205fc7988ef528023b820a8c08502fa49f40d4801702a106a60428eeb02e63f3420f869503c905460318039012205fc0428f1928023bc207cc0851de2000c00b808502fa49f40a8859701f22d1420f8f30833f0ddc4fa4087810a021c77840f9837650742988ee0810f165c042927d02fa021c07c8a0702a3167405c40f9810a015c0d586a70d46082412b8137115e01543888b46810f021493e8637010e012c02b815102e5021e00b808501f23bd47e68ef70a6213cc04340f98c6e005c07c8f311dc2054625a815081f3165c16682a10a6213cc771401b809a006c08f821b01f1066e1a0833f0311062e021818b030202320ccc03500c606c20c9d7c7023d03060318041012206c405fc08d082a0002037c06f0181022e03780be8003022c000408d811a0002044c089000104c60988000824f049c000412f825e00020c8c27b0001063e1368000831709fc000418188fe0002095c12b000100fe01f800080830104000404380860002031c063000102e60df80b881d31354074417989320a22083c6f3020d05b6065818082cb42246f6414da65e000a09fc2ff0005029e06980a681e303c4134413d8b1235e2099c0390535048e59e804a822b0a5402540e793f2012a070c28d03790366065914e8117018c045408d80c60232044c0630111034604280771f99032e1328002813706fc12a405f9dc6056477b405b814222ac189402b86ea04b200dc04d023e08d419781188007000c023912f0526026c015805b233a006a02dc02b01b2016c04d80e700964c7c065402b8136000c25597a9238600ac2c38003238612acbd4809b0056559c070805f0b3a14ac29881ac80bf000c25597a92ace011c89791c3013600ac070852903665a541078035026e169446f80f101a2082426a827300bd03c6145829a805712ac01a81cf0d5a00ac3168209026e063c1d640e1800612ac8d18153009600dc070409b8d32026a070d493009503469aa83a48137000c255804723465ea48e1806f0096115c34a862509021a6c0e7820904e61d5409b82630b0e017c028c3732bbe460c96b95af01c203f2001c00300960144b61806680a3000c04280570096026c04780508137000c04280570096026c028c0452d3a05ca001c003010a01440c98005035a057406880850346064c00281ad02ba012c22b808109e628340ad819105220962068c085032600140d68531009600dc3539697041101860398c9680a35b0c0254003aa22028402580510096115c00181530386589a028d6c30339013e5f1959f0139012e00b80f0808b06fc126815902e500c601a8219052d00861f683eb065e029200dc0d9002e006c0d4919b01e1006e0f381a880332a74632818a802f00c402586250062129c01a804b2ac609dc018801b037e129c00c80170c9200848c692f1009e135434d8263029a08240e683ac8033005c01a8283009e008400d80450002018406880450002016c018918d0526012c00b804f003216e408a80510345045600d80450002048401080192a7e00c49788153009e16442808ac5276a13ac0bc94ff0bea5c9a068c19b194a067a030d1490061014634b81908063005c02780d10042006c02280010032129c01a805500ce04842c88ac509d600c4a9f80610bea4f0c05b80510bc611a40d586372c3a0f24164809c80630344027801700ce006c022800100b6008402a935f109a21ec4c6817310a21f442c88121158a13ac0cb80810032129c01a9253272600c405b8469276206641288286802f011400080d1009e005c0108055024601846c1884f0f7e065c040801b003216e42538035024204f49e18209016e16742f18164802f048c02780810042006c0df80450032129c01a804b231a4bc40fd827908c604fc3a98017020a142413b81330b3a04541dc8707069e2bc2099c1bf029a08240e68257026504fe0228001009e008402d92f102a6027c02581230ea605b2091c04f0042036402784a702461a6c1048021029a006c0df918d25e2073402580350ea6189412b8277026709cc5a541238032013c04080d1032e08ec34d801901a2013c00d8045000204840d5802100aa016c1048e2d016e17942cd871122ee129c01a822306d5013e01080450002048c05f977d0266013c51a41338042011400081232efa02fc00c84631465013e2758021008a)))) (q (q (ReplayFast.packedGroup 6 0x4dc567878b157904de3bf8785157501460d580350ef207341148137013600ac11583db06f20ddc0e881c303ca1de42d2801700ba000c2ad854704b6166c02841e5806a029ca5f41d9857600620e1c7790356073401a802b026e0f6c04d837906ee074449781c3045208ac07580170ea60fec07d805d0006156c12d81e5156a03dc37b833303b107963bc81ab039a070c01a802b026e0f6c04d837906ee0744497875300ba000c2ad825b045208ac1fd80eb009a07660ec85472c4e166477741d9806a02442b780310149074601a809b06ee08a411581cd002e0fec07d807d230e5f120afc0350ef21a3402740b181623b8c0af8f30837b04ec078c03501e21db4119868d0aee02720d6c03509521a5407841ab8356165452941ab89aa29320d4c07316e607440398497012105b61ee813682d7005c81a416580323bc20adc1a907dd054634c899e829b460cad78088828b0a5c152812d848e23b2095c5eb1de104163518105033104261bc809a820b066c24d406f80d6018ca39923d06de01ba007c03500fa024401f94a9225e003c0848219028a0972059c007017617ac0d5409b845204b2015c229005501b6020809a80bb01040444007810a00d400384a90d4e04ec02e80630d46024410f817f05061a5403680b3020a04ac7a18f4f02a20002095c4f3293243441c59010820b445ca4c8f4c8167021400386a700ba018c01a809102fe1a5403680b30b2a005c020812b0112028c0188529020a00eca4981531a862e0436186bb040a2ad2082c12b00820224051808500c600d4048817f016613cc01a8063012205fc0fe80850102038c0338d151e8e078447c80491e15038e5c6857f12c502ce86894991eaa2e3498d937e80bb001c35381bf238605b405d860309e622b40a6815302ba014c457821f00ba1c447f9405d802e267c54c4007803201740df8085010200d405980bb1a3e3d1468d8d2100c607f4020812b000202240c080a31e960784003804926423c3a059c0b3020a06f4031821f011e07c40718164820b13cc0df808f035502ce279808f042d01b601a8063012207f40cc803f020a52a202ec4f300da000c059805d02b60764437940d041e21048b288d32bca08240a985a3087604ac0fb415b810a470c033405d816601b40018063043e13cc042815b035a017405a415b806a01b40018063012205fca4c40b38c9a006403880b300da000c071c0430092056a059c06d0006012432680190102065c13080b280db05ac01a81bf09e61934071801903ca018c048806d03fa010c024812b0112028cb90416b837e13cc32680e3003207940218049053e056e01d8063043e00d40fe84f3010a020409580890146116c0ad81e102ba1bf46b88cc3000d038e27981bf01c605ac0da81d903cb02ec14f81aa83b300d4031809102fe06f483b89f1107621645c641bd830200020dac64d003105ae326801901c613cca06883b10b20a640df80350356018c5c9809081c713cc0428081006a05ac2e48299281a210c44d930521a2168c0da80630332010409580010112060412980a3018609acb3e8283068a0df45ac81f901c62bc20dac2990c9a06fc8fe81a6835747f405d416b89e602140d58fdd02d6530c78541ab89e602148e18f0b053e0b920d3c01901750006020812b000105be17989490592014c03e416d82621a8c0b686952d86445a0b6c6a3006a12a4353813b219619bc86b40bb8262000c778816f1e3a02ec01b816d011e301478f416d81761a9c791871102d905d6b618f4481775b0ca1384f30176210c4208695113645940ba869b21a1064601b81858b2a26ea0b7c69902dd05d67a281ab034d05be05d96c30d463d1401a9427141a210c772889b043e01ccb45801d00d6027485b95f5031104c604281311de1052e129811b2ccd050603a80388263021407fc6730005038625486650365031e051806e816700d400c808f0166031c0318199008607f4be3809a818f358c16f919b1e3902ce042818b0032023c3568d63016602eeb618f46816700dc27983bd0e7e5b0c868409b82560222024c0430262024a00cc0190d320122028d0292d8640aa024c01900a202cc02480030ea61ab405d40518ea6470c00c8049000602cc0288099206640f429884b52d31014625591c30df5012601a8063033200fc0c081fd0d32009ebe3808c803318948e184ab002e012407f8739018e009c34d899f039e098c2c38051002e267c3aa81370136005c4cf8019207d009e063801701c2267c0d784ab039e1ebc0138035020603fc8d487390092470c0b780a704ba01ac0a0833f13ea01bc0a58c872a1a40e20a5d3fd2f9203f2070c0c7002e12ac4cf8278818f03fc024803500c606640fe80c723861a6c06491a9009200d403180910212066400b80e10e7203fc25581370eaa052c12e80c503da126c0ba856f033d05d63848017075a366470381591af9052e01a8063012206642558145033d0416be381d9011102ce3a980b3095604140ba903a820b005c862816f02b23fba059c4ab016603fc08240ed806e524a063c2972f8e091c06d8088818b04bc049c1910111023e1498b6f00e306d40de829f002e092c11c809303ce0a4c0f280c7018a052c04082910c3201c40768159011e06120f3c29f000506f60da80170496024c11c8293037a0794a1393cd108a) (q (ReplayFast.packedGroup 6 0xa4c04787790952174c2ec85e100d60d541a0820100fa00bc38b822f0046009400387790002023c254802100160a4c34a91a9002e0cbc00a80b10502048c13a8a8a804b08441aa84a9010200d46ef8aa30cba0632005c001052600d401e808f00a201ac1aa80c90146002c1008055023d002e022877900a20d048e4800b01d6000404784a900420094149803d2352010c001878d09aa49d47784055806a12a40e58081009a54941b4823c80a3011401a8001011e12a40e58779052600f48a1869500de0a5a022c0010d46023a012c001052600f48d4800b0e7600d401280030bd6109c02280550b32058c04b8c59244205fc3ec85290236024404e9165003a155c27580650509011600080250006002c2f5873b002e00d42cc816328a631643ec85290a6245345ce817f0122027400e80651fd500960008293007a46a4005873b002e00d4031809102fe011402580250b32058c5ce87f5224e154c294803500c607f402181990526023c11e82190325011601d803500c60244000800b0e7601142f584f30b2a187c55680d10339011639d807e807b002c0008017006a0144027806100c602440bf8075007a011402ac163025251f2022c00100a2002c03a803500c2018c048817f011e1a8c00b804f008a41dc279940101c63b6c0a08f0a808b00f4000808f0d46014400b804f08b23c7201ec00b0002014403a808f0d46005c027873b00fe02dc02a803d0b8a16645618185008a14ac0a0806680ff166401d816309e6527c97040758256033a030c0510002005c027808f09521cec01a865f031a14a40c84051806a000404784a90396002c1498779225e583c159801102da0e1c1cb807d10ae0e82005c001002e001c8e1800b009f039c839400b8002023c33380010526023c005807d006a07f434a801f809a064a005c7790002470c027808f0526018c00f8011003a3224ad9800b0bb2031a027c0070526005c01a8755056212a40e5883723c61a541189473028d011e0ae9008804300d40de4005819628ca000c00103561de401a82290456008400380172386009c023864d2a3a013c00283c504be014438387091a2635b40ae814e80a310d48e180350452020400b81e1014608440ef80a501f6235c02686f7156900168e1822b024a099c1828377000a02c4072404fa3860f6408c40478ef200d40038017008e0f640ed823f013a02f413840478ef200d4114822b004e020402381df06ee042c0488083039200741ac83db078a052409a4047800e021400b803501f601848c3928f218a12a4330818c804f08a40f481e303d60fec0484001804e134c0d580210002009c25584a9010a020400b80350ef204dc384804f05220462013c0010042021401a8779027623040108001004e1aec35f8779010a00d409d804715362a743bf8a82808f021400b862d03ae126c03e821f068214fc0cf40278ef206ac38a80270d4600c600c8118804f1de438c833f06821c5438380210102005c35181b6800300840d5877900021ba401a82370cd656a4269827c80031de401a8021010a06ac11b91e5079e06a401381990062134400040318cd607cc03f868502f1009e0108779035608dc8f283cf0352005c0ec866b000e43140f98035010a070c39d804b004e01fc31a86571126227442387dd2426573479c402789a61e32010c1ab0ef2014401081d923ca01d43bc84ab01e200c402381fb03b2009c460810f01722302013c0350ef2018c0cc814d012206bc01340b989aa1de496b95af00062a6c05c86a3030502e63bc93552bbe2a74a75877f2efa2e82018c1d90ef200c203ac4ab03b200d43bc85a5027600c68f28136804301440d58779004200c42d2859523ca02e40018075150d02e63bc85a502be05341d64075802e1de4122825709e602ca018c03501e600c40cc80410172035403a803500c607f40cc8081023204340c497c709520a3c1aa80892a4a037205cc16100eb1a5408c4031802e1de400181c5017204c4122402180a206ac010807501c200c406b8003084e0e4206bc01702623bc44728fcd28d6589c06b40318356014408380210ef206b409b88c100621a8c24d4133802e04c482c4031856e00d41a0837f026606cc048856f006106ce00e801114fd04ce35195de820f005c3bc83e507c2041c0e3879701f60fec1a09187044200c424941078ef2008409983e107ca03840fd80350f1a19ac2698107039603ec8a189f506f611f4052413387c20f940fd80810e1206b439381330e9e03243b686f30de20d6405280fb06f611f2070c081006a1de4070870901e2134406040e18ef2053401a8063012206640fd808101c206bc34a804103a2029406281ec835f0eb42b784d30d0a06ca070c779029a01040708027075905360208081006a1c1c0a681810181009e01a806303fa066426a802681c300d403180910ef206bc2b780e1010200d40e880c1099e05e40d941d18d721b0c3a741af810200d43bc866b035e060406081cd92fe073a010c0210ef2169400b80350f1a04dc37481c726aa1e5c1f283cf068603ec1fd825d181e13f20b0c063008200bc1238296804300d40538779002e04ec02787730386123c2549725004202941ef804d02c20e348c380fd287a1a3404e41618832058404e415f82be06620e1d58f1492027209bc137151e2a343be8a86826f) (ReplayFast.packedGroup 6 0x140e94067802e370a032c0171e7901860008f0080b7005c8804059802e000482d4055800a0752028c0171dc5007600b801c809f00047f9404d800241f2025c0170002425201fc035012100e600b8f3e805f005c0008f408053000469440278002001c81f4023802e000435391c320b500860008017000a00d40068021010a1a9c0038e0721a20a0c2c4813d0a0205fc5558a85004e0244108806900450086a88801701fe40d2006c08f001a358c009c0172189003600c800d002e05d479e400d802e006479e80bb028200260ac8ee8800b00843538019001206fc0108005001a004c20f86a7006a012c0208063007e00a401780a7007201c4101403f809606540cb82a72db100a6014800d0082001401e805d009a00fc07b404d801a00a401e805d0332091c00481bf0042001400986a7006a018c04881fd0082020400b817d028604e40ee89b5012603f407a918712ae30aa023c02900b200fe9ba9370807b010409381b0802700843538005041e0084006803500c602440208199001206fc34d8019006205140df803900ee058c6b29284801b00240028003083e00840df8003002e1ab435398230032004c90987d7107e00f46b280cb001900f6a1390f68027005c7988bff027e3cca006c00324261f6c3eb88ef0e3a05ba002c021002e00243a98005001a000c009808b2efa1a9c2278a3b0756514c0b187db0fae23bc38e816f07560c4c279805a80271ab4010400d80421ab401a8063008206640028021007e00340098089007a036a009c035002500fe195803f00ba028c061403f806a018c0cc821d007b091c01f400d801a00d403181fd0082066400287530042020400b841b156a04bc01e86a7014a0f9a01ec04100c623b43f58044801b010401a86b9066200340698171027206c407b400d866200843a586bb006a018c0028753083603341f486a701490016000832f040e1d4c1cb8035001206fc01e800d17fe011c53889e90216043c4fa8a9906f6001445a404780421ab400b899f001b0084197804d006a018c0cc818b001a07f402397c702c20224590811101be564c07440478d360082022c06303fa013a01ec021009a020401a8009007a018c0cc80c503fa0114023804f81f2007a023c163006a018c04881fd009a03140cc8081008e16740fd869b03de045cbe382470222022406d80df140e280c2868a04808f018c0df869b0549011601a806306aa00fe34d8296801b00d403181fd03320134006808c807b54440044033a9aa1f5c41f871d0066535c080845b02961ef2015c0011e450086000800904ae1d4c00b80211e4500960008f4128023bb2010c001279a432200fc063025a0a5a00ec0012191002e00080852b9a4342004c00b0012000400b8007219100260058009002b00d4036801380c607f40cc800d8d365f1a004c00b0b46004c003801708360074004800d002a032c3568046802b168c0fb811b00661a9c03c808f1109003600585a3083600240fb811b00264b1400a807a8013106c0058035002e001c00986a70b46007c0bf801d009602140a98177258a35943e991332182002480590bb25be0e7c08940098016021400b80070836168c00e801302ee4304019852b00120aa47ff40098016021400b80070d4e106c2d180350026007c0bf815302ee012c6b292c50fa643043ec91650fae1c7401995190012003434d8baf21f5007e00e8033009602840aa81f501223594058811b00a62174055401d80e6203200ac0130016001c02580330d4e025400b808501960bc4055869b0d5a43143e9910b2d4a4402009c00b2386002c00380868017004c1cb801500163bc200ac16b0ce6004c001801500ae12ac01f80ae802b00540d28003009613cc57980ad031606840479232802b000435382088027033c0099033002a05ac2c3801f003a167481b401f8a5600dc07683b71375007601b85870b4a04c404f84f30fde15d47e640158002005c009801520b6007427980b3095605440e7401d80260054819800120da005c82d84f3284e02cc42184ab1136073cb45906b0d46267a00ac0130d4e1a6c819820d002a083400b905720b25a2c44e87dd1306059200ad6d9034d004e20d90330022004c0508063006a07f404881990232005414b97c7048e018c020805d043a23b406d87a50739005600b9035206600440098167041a000434d869920ce125483540138026006477e40138032020400b803519fe33ec67e8ef70182060401c8efb055a3be2008c0010ea1002e159801880031de4000808f0d2a002c08280010022005400580130331002e3bc8001011e12a4010800b0022005401a8003003a000c000800b002200541498b6f00ea109c3bc808f095200849168136803b00ac08482130ab5005600b8007011e013cbbf811520e500460008293006a004404786950d4601bc03e81fd003d004e0058001006a1de404784a90d2a00840cd809b118100460008293001600d43bc808f09521a542f085d9004200540098011045a01f4048829703360074075823f03b6087c0ad401d8ef21c5c01240158ef2000404784a90042002c34a80350146485414b8063018e0dd44604013806a0004149808f0d2a040c2ec84a90ef2005414b801d248a474401e822906da004c0928b4f013500f63bc8021004b002c460402384523f5200ac0350002))) (q (ReplayFast.packedGroup 5 0xec05587d922ca13ccaf296eb016a17240d1401980ee001a00ac0f3000f003c35680068017000400a800e800f00040078015004a004400480072c4e002c00bc07f02d6004e00480230b2e005c054400b800e019c0068005004a000c00880010012010c0059627018a004c1a9818f02ae091c03880890036044406d80ef2b2653c2009c003001e1a6c03a400b8002002c024806b031e01b2003c0250012004c00c8007003a06e4676401da466002200cc011011d004e008808f0022004c0088009000e10cc6764009802200640008041000600040088021003a00b4013802b0302002403d80650072014425a809910a900260018011003a00ac013802d010a00c401480091df900c6001801d005a021402b815902e500ae00780050002002c2ce81cd00f900a60018001004600740168085030201e4778840502b23baa013c69b001d0076012801d1e3500960088018803b021c0118b8d10ee21e441e884b0aca4b8200bd1d900d10046353800f803a001c013800f00c2004400c400f804e00c40008003002e009400e80070d46003c016804d17ee013a012c0270055005e00280010046009c02180c5006646740148025002d00ce0138031803200aa013c01d279a009c00e402f8b2e01a2011c17f001500861648004801b000c037400b800600fa002c0010331000e0318001801a000c002800b0042484c3eb871d00025ddc0254001800a0084000800c8017000c0068021053e0014326800b2fba1d540188a588017000c006802124261f4c4238005065e014c011800b00b1008e001800d00420a7c0194021801a193400c80050046218c0174005804200dc00288630261001601b859d010a008434d804509fe001201bc6ad0006003401b80472baa484cae4805a808f011c01bc6ad284e21143e884f3006e036402a8007001a193400c811c80ab000c4d2800c80a7218ca888047801a193400c8086800b07fc0028003001a484c3e98095010a5444099891b1f9900160068ef110c6014402f8039013214c425a80050c6e1f0a022c045001a54440a0803900e64a0c25a86371b8d01160428003001a04cc2518ef0804702ec0174021836a003600680210046011402386a70039011e15981bb0005011601181210b2e021ca138841108a45343e880552c2205fc029803e8047008c05d86a7005d008e01186a7004d00d601a8046804b020401a8044802f005c012401f806a007a03fc017062501f604080be803700d400d405f802e017a03dc01706bd01e600b816880ef00d409c4075806a0a5a000c00102f501ce00b818680e30204112406f806a07f2002c005252101ae04081c080d3) (q (ReplayFast.packedGroup 2 0x7a001c00902a600040038003008223b43f580070032000c000800b001a005402088ed01a600f408b805d290a00d2004c009004a004400580168013006c0048011002a002ca3e87d922ca004c27995e52dd6417c2e4902a8037002c01280090046006ca3e87d9229a00bc095401b8022023c0048011002a) (ReplayFast.packedGroup 0 0x380050002003c00180430d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37787 : (runProg 6 (evenMask 217) (s37787,get4 s37787 0) p37787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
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
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h46 h72 h74 h85 h99 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s37787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7349,(R u1 Z3 1)⟩,⟨(R u65 Z859 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R Z5470 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u99 99),Z6562,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z177,Z3757,Z7507,Z177⟩,⟨Z1032,(R (R Z4847 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5769 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2832,Z6792,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4044 u8 8) u72 72),Z7759,(R u74 Z511 74)⟩,⟨(R u120 Z1234 120),Z5072,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6046,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6945,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,Z4524,Z726,Z726⟩,⟨Z1446,Z5214,Z1446,Z1446⟩,⟨Z2432,Z6296,Z2432,Z2432⟩,⟨Z3270,Z7083,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,Z7397,(R u65 Z27 65)⟩,⟨Z921,(R (R Z4776 u8 8) u72 72),Z921,Z921⟩,⟨Z1621,Z5496,Z1621,Z1621⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3820,Z7563,Z247⟩,⟨Z1112,(R (R Z4869 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z5822,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2896 120),(R (R Z6817 u21 21) u85 85),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4112,Z7850,(R u44 Z583 44)⟩,⟨Z1307,Z5095,Z1307,Z1307⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6092,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3112 57),(R (R Z6969 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z759,(R Z4578 u36 36),Z759,Z759⟩,⟨Z1505,(R Z5363 u36 36),Z1505,Z1505⟩,⟨Z2471,Z6356,Z2471,Z2471⟩,⟨(R u120 Z3299 120),Z7113,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3637,Z7424,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z967 91),(R (R Z4797 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R Z5549 u36 36),Z1651,Z1651⟩,⟨(R u101 Z2729 101),Z6727,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z326,Z3881,(R (R Z7592 u21 21) u85 85),Z326⟩,⟨(R Z1144 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5868,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2934 121),Z6875,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,Z4182,Z645,Z645⟩,⟨(R u91 Z1380 91),Z5132,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2335 46),(R (R Z6119 u21 21) u85 85),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3173,Z7000,Z3173,Z3173⟩⟩,⟨⟨Z778,Z4646,Z778,Z778⟩,⟨Z1526,Z5390,Z1526,Z1526⟩,⟨Z2553,(R (R Z6410 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3331,Z7167,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3725,Z7481,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1005,(R (R Z4817 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1750,Z5696,Z1750,Z1750⟩,⟨(R u120 Z2783 120),(R (R Z6766 u21 21) u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4002 u8 8) u72 72),Z7640,(R u74 Z491 74)⟩,⟨(R Z1196 u85 85),Z4964,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6012,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),Z6921,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨(R u27 Z1398 27),Z5165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3233,Z7063,Z3233,Z3233⟩⟩,⟨⟨Z810,Z4732,Z810,Z810⟩,⟨Z1544,Z5431,Z1544,Z1544⟩,⟨Z2585,Z6454,Z2585,Z2585⟩,⟨Z3384,Z7317,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3512,Z7358,(R u1 Z9 1)⟩,⟨Z887,(R (R Z4762 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1584 91),Z5475,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,Z6674,Z2656,Z2656⟩⟩,⟨⟨(R Z188 u72 72),Z3786,Z7518,(R Z188 u72 72)⟩,⟨Z1037,(R (R Z4853 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5776 u36 36),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u120 Z2839 120),Z6796,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4060,Z7763,(R u91 Z544 91)⟩,⟨(R u120 Z1242 120),Z5079,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6051 u21 21) u85 85),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6949,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨Z1476,Z5320,Z1476,Z1476⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6304,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3277,Z7092,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7401,(R u65 Z31 65)⟩,⟨Z926,(R (R Z4783 u8 8) u72 72),Z926,Z926⟩,⟨Z1628,Z5506,Z1628,Z1628⟩,⟨Z2687,Z6704,Z2687,Z2687⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3835,(R (R Z7568 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,(R (R Z4875 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5841,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2900 120),Z6826,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨Z2276,Z6100,Z2276,Z2276⟩,⟨(R u121 Z3136 121),Z6978,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨Z1509,Z5372,Z1509,Z1509⟩,⟨(R u57 Z2499 57),Z6364,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3304 120),Z7118,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7432,(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R (R Z4801 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5574,Z1655,Z1655⟩,⟨(R u101 Z2740 101),Z6732,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3888,(R (R Z7596 u21 21) u85 85),(R Z349 u72 72)⟩,⟨Z1148,(R (R Z4896 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z2000 101),Z5956,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2938 121),Z6879,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z665,Z4242,Z665,Z665⟩,⟨(R u91 Z1384 91),Z5146,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2342 46),Z6131,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3193,Z7030,Z3193,Z3193⟩⟩,⟨⟨Z787,Z4664,Z787,Z787⟩,⟨Z1531,Z5398,Z1531,Z1531⟩,⟨Z2560,(R (R Z6433 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3352,Z7171,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,Z7486,(R u65 Z125 65)⟩,⟨Z1013,(R (R Z4823 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1760,Z5718,Z1760,Z1760⟩,⟨(R u120 Z2792 120),Z6774,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u74 Z497 74),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7650,(R u74 Z497 74)⟩,⟨Z1201,(R Z5016 u36 36),Z1201,Z1201⟩,⟨Z2112,Z6020,Z2112,Z2112⟩,⟨(R u121 Z2973 121),Z6929,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4402,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1403 27),Z5173,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,Z6249,Z2406,Z2406⟩,⟨Z3245,Z7067,Z3245,Z3245⟩⟩,⟨⟨Z819,(R (R (R Z4741 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1548,Z5441,Z1548,Z1548⟩,⟨Z2589,Z6482,Z2589,Z2589⟩,⟨Z3390,(R (R Z7321 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7388,(R u65 Z19 65)⟩,⟨Z904,(R (R Z4767 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1591 91),Z5485,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6684,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3800,Z7528,(R Z192 u72 72)⟩,⟨Z1041,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1892 101),Z5789,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2858,Z6805,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),Z4088,Z7767,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),Z6060,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u44 Z3069 44),Z6957,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z750,Z4552,Z750,Z750⟩,⟨Z1496,Z5325,Z1496,Z1496⟩,⟨(R u44 Z2442 44),Z6336,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3288 u56 56),(R (R Z7096 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7411 u21 21) u85 85),Z35⟩,⟨Z931,(R (R Z4788 u8 8) u72 72),Z931,Z931⟩,⟨Z1641,(R Z5532 u36 36),Z1641,Z1641⟩,⟨(R u120 Z2692 120),Z6715,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R (R Z7576 u21 21) u85 85),(R Z296 u72 72)⟩,⟨Z1136,(R (R Z4881 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1941 101),Z5851,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6836,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z608,Z4156,Z608,Z608⟩,⟨(R u74 Z1352 74),Z5108,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6110,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3143 121),Z6982,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z770,Z4610,Z770,Z770⟩,⟨Z1513,(R Z5376 u36 36),Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z6394,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3308 120),Z7133,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,Z7442,(R u65 Z71 65)⟩,⟨Z985,(R (R Z4805 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5606,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2771,Z6737,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3976 u8 8) u72 72),(R (R Z7626 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1158,(R Z4942 u36 36),Z1158,Z1158⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5976,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2942 121),Z6883,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,Z4278,Z670,Z670⟩,⟨(R u91 Z1389 91),(R Z5151 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6155,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3206,Z7034,Z3206,Z3206⟩⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,Z5407,Z1536,Z1536⟩,⟨Z2573,(R (R Z6438 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3359,Z7303,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R (R Z7490 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1021,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5741,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨Z2806,Z6778,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4020 u8 8) u72 72),Z7682,(R u74 Z501 74)⟩,⟨Z1212,Z5022,Z1212,Z1212⟩,⟨(R u46 Z2122 46),Z6024,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2977 121),(R (R Z6933 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4432 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1423 91),Z5178,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2415,Z6276,Z2415,Z2415⟩,⟨Z3259,Z7071,Z3259,Z3259⟩⟩,⟨⟨Z826,(R (R Z4746 u8 8) u72 72),Z826,Z826⟩,⟨Z1552,Z5452,Z1552,Z1552⟩,⟨Z2593,Z6496,Z2593,Z2593⟩,⟨Z3463,(R (R Z7330 u21 21) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7393,(R u65 Z23 65)⟩,⟨Z913,(R (R Z4772 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1598 91),Z5491,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2677,Z6691,Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,Z7558,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1896 101),Z5799,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6813 u21 21) u85 85),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z560,Z4096,Z7845,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),Z6088,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3101 u108 108),(R (R Z6961 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z754,(R Z4564 u36 36),Z754,Z754⟩,⟨Z1501,Z5334,Z1501,Z1501⟩,⟨(R u46 Z2451 46),Z6348,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3294,(R (R Z7104 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7419 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z935,(R (R Z4792 u8 8) u72 72),Z935,Z935⟩,⟨Z1646,(R Z5544 u36 36),Z1646,Z1646⟩,⟨(R u37 Z2706 37),Z6719,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3866,(R (R Z7584 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1140,(R (R Z4886 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z5860,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z6845,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z639,Z4164,Z639,Z639⟩,⟨(R u27 Z1371 27),Z5127,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),Z6114,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z6996,Z3155,Z3155⟩⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨Z1517,(R Z5381 u36 36),Z1517,Z1517⟩,⟨Z2541,(R (R Z6403 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,Z7451,(R u1 Z91 1)⟩,⟨Z999,(R (R Z4811 u8 8) u72 72),Z999,Z999⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z5667 u36 36),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6745,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3992 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1184,(R Z4956 u36 36),Z1184,Z1184⟩,⟨(R u57 Z2074 57),Z5984,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,Z6917,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z675 46),Z4288,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1393 91),Z5159,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩,⟨(R Z3210 u110 110),(R (R Z7055 u21 21) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z804,Z4704,Z804,Z804⟩,⟨Z1540,Z5416,Z1540,Z1540⟩,⟨Z2580,(R (R Z6444 u21 21) u85 85),Z2580,Z2580⟩,⟨Z3376,Z7309,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3753,(R (R Z7498 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1028,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1028,Z1028⟩,⟨(R u104 Z1856 104),(R Z5763 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2827 u56 56),Z6782,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4032 u8 8) u72 72),Z7694,(R u74 Z507 74)⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨(R u74 Z2152 74),Z6040,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2981 121),Z6941,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4464,Z711,Z711⟩,⟨(R u91 Z1427 91),Z5190,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z6285,Z2427,Z2427⟩,⟨Z3264,Z7079,Z3264,Z3264⟩⟩,⟨⟨Z830,(R (R Z4752 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1559 27),Z5463,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2641 u99 99),Z6526,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3473,Z7339,Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7350,(R u1 Z4 1)⟩,⟨(R u65 Z866 65),(R (R Z4759 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),(R Z5471 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,Z6564,Z2647,Z2647⟩⟩,⟨⟨Z181,Z3775,Z7509,Z181⟩,⟨Z1034,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1879 37),(R Z5771 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2834 120),(R (R Z6793 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4046 u8 8) u72 72),Z7760,(R u27 Z518 27)⟩,⟨(R u120 Z1236 120),Z5073,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6048,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6946 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,Z4526,Z728,Z728⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2433,(R (R Z6297 u21 21) u85 85),Z2433,Z2433⟩,⟨Z3271,Z7084,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7398 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z922,(R (R Z4777 u8 8) u72 72),Z922,Z922⟩,⟨Z1622,Z5497,Z1622,Z1622⟩,⟨(R u120 Z2684 120),Z6698,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z264,Z3823,Z7565,Z264⟩,⟨Z1113,(R (R Z4871 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1902 101),Z5829,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6819,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4114,Z7851,(R u44 Z585 44)⟩,⟨Z1329,Z5096,Z1329,Z1329⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6094,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3117 57),(R (R Z6970 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z760,(R Z4580 u36 36),Z760,Z760⟩,⟨Z1506,Z5366,Z1506,Z1506⟩,⟨(R u104 Z2481 104),Z6358,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3301 120),Z7114,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7429,(R u65 Z64 65)⟩,⟨(R u91 Z970 91),(R (R Z4798 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,(R Z5550 u36 36),Z1652,Z1652⟩,⟨(R u101 Z2732 101),Z6728,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z343,Z3882,(R (R Z7593 u21 21) u85 85),Z343⟩,⟨(R Z1145 u85 85),(R (R Z4892 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5890,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2935 121),Z6876,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4210,Z647,Z647⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2336 46),Z6126,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u46 Z3174 46),Z7027,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z780,Z4652,Z780,Z780⟩,⟨Z1527,Z5392,Z1527,Z1527⟩,⟨Z2554,(R (R Z6412 u21 21) u85 85),Z2554,Z2554⟩,⟨Z3339,Z7168,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,Z7483,(R u65 Z115 65)⟩,⟨Z1006,(R (R Z4819 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨Z2784,Z6767,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4006 u8 8) u72 72),Z7647,(R u74 Z492 74)⟩,⟨(R Z1197 u85 85),Z5005,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z6014,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z6922,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4362,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1400 27),Z5169,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,(R (R Z6241 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3234,Z7064,Z3234,Z3234⟩⟩,⟨⟨Z813,(R (R Z4735 u8 8) u72 72),Z813,Z813⟩,⟨Z1545,Z5432,Z1545,Z1545⟩,⟨Z2586,Z6476,Z2586,Z2586⟩,⟨Z3385,Z7318,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,Z7359,(R u1 Z10 1)⟩,⟨Z896,(R (R Z4763 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1585 91),Z5476,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,Z6676,Z2662,Z2662⟩⟩,⟨⟨(R Z189 u72 72),Z3792,Z7519,(R Z189 u72 72)⟩,⟨Z1038,(R (R Z4856 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u101 Z1889 101),(R Z5780 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2840 120),Z6801,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4072,Z7764,(R u91 Z546 91)⟩,⟨(R u120 Z1245 120),Z5081,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R Z6052 u21 21) u85 85),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6954,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z744,Z4546,Z744,Z744⟩,⟨Z1483,Z5321,Z1483,Z1483⟩,⟨(R u46 Z2438 46),Z6308,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3280,Z7093,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7406,(R u65 Z32 65)⟩,⟨Z927,(R (R Z4784 u8 8) u72 72),Z927,Z927⟩,⟨Z1629,Z5507,Z1629,Z1629⟩,⟨Z2688,Z6706,Z2688,Z2688⟩⟩,⟨⟨(R Z272 u38 38),Z3837,(R (R Z7573 u21 21) u85 85),(R Z272 u38 38)⟩,⟨Z1133,(R (R Z4876 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5844,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6827,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4150 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1345 74),Z5101,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6105,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z3137 121),Z6979,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z765,Z4596,Z765,Z765⟩,⟨Z1510,(R Z5373 u36 36),Z1510,Z1510⟩,⟨(R u57 Z2503 57),Z6382,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R u120 Z3305 120),Z7124,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7434,(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R (R Z4802 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z5576,Z1656,Z1656⟩,⟨(R Z2748 u85 85),Z6734,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z350 u72 72),Z3890,(R (R Z7623 u21 21) u85 85),(R Z350 u72 72)⟩,⟨Z1155,(R (R Z4901 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5958,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2939 121),Z6880,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,Z4246,Z666,Z666⟩,⟨(R u91 Z1385 91),Z5147,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2345 46),Z6132,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3197,Z7031,Z3197,Z3197⟩⟩,⟨⟨Z793,Z4666,Z793,Z793⟩,⟨Z1533,Z5400,Z1533,Z1533⟩,⟨Z2563,(R (R Z6434 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3353,Z7172,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,Z7487,(R u65 Z126 65)⟩,⟨Z1016,(R (R Z4824 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨(R u120 Z2794 120),Z6775,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4014 u8 8) u72 72),Z7678,(R u74 Z498 74)⟩,⟨Z1202,(R Z5018 u36 36),Z1202,Z1202⟩,⟨Z2117,Z6021,Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z6930,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z699,Z4404,Z699,Z699⟩,⟨(R u27 Z1404 27),Z5175,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3247,Z7068,Z3247,Z3247⟩⟩,⟨⟨Z822,(R (R Z4742 u8 8) u72 72),Z822,Z822⟩,⟨Z1549,Z5442,Z1549,Z1549⟩,⟨Z2590,Z6484,Z2590,Z2590⟩,⟨Z3441,(R (R Z7322 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7389,(R u65 Z20 65)⟩,⟨Z906,(R (R Z4769 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1592 91),Z5486,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6688,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3810,Z7529,(R Z193 u72 72)⟩,⟨Z1095,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1893 101),Z5791,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2887 120),(R (R Z6806 u21 21) u85 85),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,Z7768,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),Z6064,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3074,Z6958,Z3074,Z3074⟩⟩,⟨⟨Z751,(R Z4556 u36 36),Z751,Z751⟩,⟨(R Z1498 u85 85),Z5326,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2445,Z6340,Z2445,Z2445⟩,⟨(R Z3289 u56 56),(R (R Z7097 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z7412 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z932,(R (R (R Z4789 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨Z1642,Z5535,Z1642,Z1642⟩,⟨Z2693,Z6716,Z2693,Z2693⟩⟩,⟨⟨(R Z297 u72 72),Z3858,(R (R Z7577 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1137,(R (R Z4882 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5854,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6837,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4158,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1353 74),Z5112,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2291 37),Z6111,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z6988,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z771,Z4612,Z771,Z771⟩,⟨Z1514,(R Z5377 u36 36),Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6398,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,Z7134,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7448,Z88⟩,⟨Z989,(R (R Z4806 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5641,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6738,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3978 u8 8) u72 72),(R (R Z7627 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1167,Z4943,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z5978 u21 21) u85 85),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2943 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R u91 Z1390 91),(R Z5152 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6156,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3207 u110 110),Z7035,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z801 u8 8),Z4684,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5410,Z1537,Z1537⟩,⟨Z2574,(R (R Z6440 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3372,Z7304,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z7491 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨Z1025,(R (R Z4831 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5744,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2819,Z6779,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4022 u8 8) u72 72),Z7683,(R u74 Z502 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5026,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u46 (R u44 Z2128 44) 46),Z6026,(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨(R u121 Z2978 121),Z6934,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z705,Z4436,Z705,Z705⟩,⟨(R u91 Z1424 91),Z5180,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,Z6280,Z2420,Z2420⟩,⟨Z3260,Z7072,Z3260,Z3260⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4748 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨Z2594,Z6513,Z2594,Z2594⟩,⟨Z3469,(R (R Z7331 u21 21) u85 85),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7394,(R u65 Z24 65)⟩,⟨Z914,(R (R Z4773 u8 8) u72 72),Z914,Z914⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R u120 Z2678 120),Z6692,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,Z7559,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1109,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1897 101),Z5809,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6814 u21 21) u85 85),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z565,Z4100,Z7846,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5091,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),Z6089,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3102 u108 108),(R (R Z6966 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z755,(R Z4568 u36 36),Z755,Z755⟩,⟨Z1502,Z5350,Z1502,Z1502⟩,⟨(R u44 Z2454 44),(R (R Z6350 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u120 Z3295 120),(R (R Z7105 u21 21) u85 85),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7420 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),(R (R Z4793 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,(R Z5545 u36 36),Z1648,Z1648⟩,⟨(R u37 Z2708 37),Z6720,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3868,(R (R Z7585 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1141,(R (R Z4887 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z5861,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z6846,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z640,Z4170,Z640,Z640⟩,⟨(R u27 Z1377 27),(R Z5128 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6115,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,Z6997,Z3158,Z3158⟩⟩,⟨⟨Z775,Z4638,Z775,Z775⟩,⟨Z1518,Z5382,Z1518,Z1518⟩,⟨Z2542,(R (R Z6404 u21 21) u85 85),Z2542,Z2542⟩,⟨Z3321,Z7164,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3668,Z7452,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1001,(R (R Z4812 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z5670 u36 36),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6746,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z3994 u8 8) u72 72),(R (R Z7631 u21 21) u85 85),(R u74 Z486 74)⟩,⟨Z1193,Z4957,Z1193,Z1193⟩,⟨(R Z2086 u33 33),Z5986,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4302,Z679,Z679⟩,⟨Z1394,Z5160,Z1394,Z1394⟩,⟨Z2388,Z6165,Z2388,Z2388⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩,⟨⟨Z806,Z4722,Z806,Z806⟩,⟨Z1541,Z5417,Z1541,Z1541⟩,⟨Z2581,(R (R Z6446 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3378,Z7310,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,(R (R Z7499 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨Z1029,(R (R Z4842 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u104 Z1857 104),(R Z5765 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2829 u56 56),Z6788,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4038 u8 8) u72 72),Z7695,(R u74 Z508 74)⟩,⟨Z1229,Z5039,Z1229,Z1229⟩,⟨(R u74 Z2163 74),Z6041,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2982 121),Z6942,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4506,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1428 91),Z5191,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,Z6289,Z2429,Z2429⟩,⟨Z3265,Z7080,Z3265,Z3265⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4753 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1560 27),(R Z5464 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2642,Z6552,Z2642,Z2642⟩,⟨Z3475,Z7340,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7351,(R u1 Z5 1)⟩,⟨(R Z878 u85 85),(R (R Z4760 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),(R Z5472 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,Z6566,Z2649,Z2649⟩⟩,⟨⟨Z182,Z3776,Z7510,Z182⟩,⟨Z1035,(R (R Z4851 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1880 37),(R Z5772 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2836 120),Z6794,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4048 u8 8) u72 72),Z7761,(R u27 Z524 27)⟩,⟨Z1238,Z5076,Z1238,Z1238⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6049 u21 21) u85 85),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6947,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z733,Z4528,Z733,Z733⟩,⟨(R Z1469 u21 21),Z5221,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2434,(R (R Z6298 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3274,Z7085,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7399,(R u65 Z29 65)⟩,⟨Z924,(R (R Z4781 u8 8) u72 72),Z924,Z924⟩,⟨Z1623,Z5498,Z1623,Z1623⟩,⟨(R u120 Z2685 120),Z6700,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3824,Z7566,(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,(R (R Z4873 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1904 101),Z5830,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2898 120),Z6824,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u74 Z592 74),Z4126,Z7852,(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),Z5097,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6096,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z6972,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,(R Z4582 u36 36),Z761,Z761⟩,⟨Z1507,Z5370,Z1507,Z1507⟩,⟨(R (R Z2484 u108 108) u110 110),Z6360,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3302,Z7115,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7430,(R u65 Z65 65)⟩,⟨(R u91 Z971 91),(R (R Z4799 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5569,Z1653,Z1653⟩,⟨(R u101 Z2734 101),Z6729,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3883,(R (R Z7594 u21 21) u85 85),(R Z347 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4893 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1998 101),Z5942,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),Z6877,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z648,Z4222,Z648,Z648⟩,⟨(R u91 Z1382 91),Z5141,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2339 46),Z6129,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u46 Z3175 46),Z7028,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z783,Z4656,Z783,Z783⟩,⟨Z1528,Z5394,Z1528,Z1528⟩,⟨Z2557,(R (R Z6430 u21 21) u85 85),Z2557,Z2557⟩,⟨Z3341,Z7169,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,Z7484,(R u65 Z116 65)⟩,⟨Z1008,(R (R Z4820 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1753,(R Z5714 u36 36),Z1753,Z1753⟩,⟨Z2788,Z6768,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4008 u8 8) u72 72),Z7648,(R u74 Z495 74)⟩,⟨(R Z1198 u85 85),(R Z5013 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),Z6016,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),Z6927,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4392,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1401 27),Z5171,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,(R (R Z6242 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3237,Z7065,Z3237,Z3237⟩⟩,⟨⟨Z815,(R (R Z4736 u8 8) u72 72),Z815,Z815⟩,⟨Z1546,Z5436,Z1546,Z1546⟩,⟨Z2587,Z6478,Z2587,Z2587⟩,⟨Z3386,Z7319,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7360,(R u1 Z12 1)⟩,⟨Z898,(R (R Z4765 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1586 91),Z5478,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6678,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3795,Z7520,(R Z190 u72 72)⟩,⟨Z1039,(R (R Z4857 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u101 Z1890 101),(R Z5786 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2841 120),Z6803,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4078,Z7765,(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),Z5082,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2224 44),Z6056,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6955,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4548,Z747,Z747⟩,⟨(R Z1494 u85 85),Z5322,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 Z2439 46),Z6310,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3283,Z7094,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,Z7408,(R u65 Z33 65)⟩,⟨Z929,(R (R Z4785 u8 8) u72 72),Z929,Z929⟩,⟨Z1635,Z5508,Z1635,Z1635⟩,⟨(R u120 Z2690 120),Z6710,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3839,(R (R Z7574 u21 21) u85 85),(R Z294 u72 72)⟩,⟨Z1134,(R (R Z4878 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1937 101),Z5845,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6834,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4152 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1347 74),(R Z5105 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6107,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z3138 121),Z6980,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z766,Z4600,Z766,Z766⟩,⟨Z1511,(R Z5374 u36 36),Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6390,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,Z7126,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3647,Z7440,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z980 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5587,Z1657,Z1657⟩,⟨Z2753,(R (R Z6735 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z352,Z3891,(R (R Z7624 u21 21) u85 85),Z352⟩,⟨Z1156,(R (R Z4902 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5960,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2940 121),Z6881,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z668,Z4250,Z668,Z668⟩,⟨(R u91 Z1387 91),(R Z5149 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2348 46),Z6153,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3202,Z7032,Z3202,Z3202⟩⟩,⟨⟨Z796,Z4668,Z796,Z796⟩,⟨Z1534,Z5401,Z1534,Z1534⟩,⟨Z2565,(R (R Z6435 u21 21) u85 85),Z2565,Z2565⟩,⟨Z3355,(R (R Z7294 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3745,Z7488,(R Z139 u99 99)⟩,⟨Z1018,(R (R Z4826 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1762,Z5732,Z1762,Z1762⟩,⟨Z2796,Z6776,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4016 u8 8) u72 72),Z7679,(R u74 Z499 74)⟩,⟨Z1203,(R Z5019 u36 36),Z1203,Z1203⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6022,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2975 121),Z6931,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z700,Z4410,Z700,Z700⟩,⟨(R u91 Z1421 91),Z5176,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,Z6256,Z2411,Z2411⟩,⟨Z3257,(R (R Z7069 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4743 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1550,Z5443,Z1550,Z1550⟩,⟨Z2591,Z6486,Z2591,Z2591⟩,⟨Z3443,(R (R Z7328 u21 21) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7390,(R u65 Z21 65)⟩,⟨Z910,(R (R Z4770 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1596 91),Z5487,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2674 120),Z6689,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,Z7530,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1894 101),Z5793,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6807 u21 21) u85 85),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4092,Z7843,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5088,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2230 44),Z6084,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3099 u108 108),(R (R Z6959 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z752,(R Z4560 u36 36),Z752,Z752⟩,⟨(R Z1499 u85 85),Z5327,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6345,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨(R Z3290 u56 56),(R (R Z7102 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7413 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z933,(R (R Z4790 u8 8) u72 72),Z933,Z933⟩,⟨Z1644,Z5536,Z1644,Z1644⟩,⟨Z2700,Z6717,Z2700,Z2700⟩⟩,⟨⟨Z298,Z3859,(R (R Z7578 u21 21) u85 85),Z298⟩,⟨Z1138,(R (R Z4883 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5855,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u120 Z2907 120),Z6843,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨(R u101 Z2313 101),Z6112,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z6989,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z772,Z4622,Z772,Z772⟩,⟨Z1515,(R Z5379 u36 36),Z1515,Z1515⟩,⟨(R u121 Z2532 121),(R (R Z6401 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3310 120),Z7135,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,Z7449,(R u1 Z89 1)⟩,⟨Z992,(R (R Z4807 u8 8) u72 72),Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6743,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3980 u8 8) u72 72),(R (R Z7628 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1180,Z4944,Z1180,Z1180⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z5980 u21 21) u85 85),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2944 121),Z6891,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z673,Z4284,Z673,Z673⟩,⟨(R u91 Z1391 91),(R Z5154 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6158,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3208 u110 110),Z7036,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z802 u8 8),Z4688,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,Z5411,Z1538,Z1538⟩,⟨Z2577,(R (R Z6441 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3373,(R (R Z7307 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z7496 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨Z1026,(R (R Z4836 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5750,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨Z2821,(R (R Z6780 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4024 u8 8) u72 72),Z7685,(R u74 Z504 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5029,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u46 (R u44 Z2129 44) 46),Z6028,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2979 121),Z6935,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4440,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1425 91),Z5181,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,Z6281,Z2421,Z2421⟩,⟨Z3262,Z7077,Z3262,Z3262⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4749 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1554 27),Z5461,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u35 Z2600 35),Z6518,(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3470,Z7333,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,Z7395,(R u65 Z25 65)⟩,⟨Z916,(R (R (R Z4774 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨Z1614,Z5493,Z1614,Z1614⟩,⟨(R u120 Z2679 120),Z6694,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,Z7560,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1110,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z5818,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2894 120),(R (R Z6815 u21 21) u85 85),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z570,Z4104,Z7847,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2239 44),Z6090,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3103 u108 108),(R (R Z6967 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z757,(R Z4570 u36 36),Z757,Z757⟩,⟨Z1503,(R Z5353 u36 36),Z1503,Z1503⟩,⟨(R u104 Z2469 104),(R (R Z6352 u21 21) u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3297,(R (R Z7106 u21 21) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7421 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),(R (R Z4794 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,(R Z5546 u36 36),Z1649,Z1649⟩,⟨(R u37 Z2712 37),Z6721,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3875,(R (R Z7586 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R Z1142 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1974 37),Z5862,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z6847,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z642,Z4178,Z642,Z642⟩,⟨(R u91 Z1378 91),Z5129,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R (R Z6117 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u46 Z3166 46),Z6998,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨Z1520,Z5383,Z1520,Z1520⟩,⟨Z2547,(R (R Z6405 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3322,Z7165,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3670,Z7479,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1002,(R (R Z4815 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5688,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u120 Z2780 120),Z6747,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z3996 u8 8) u72 72),(R (R Z7632 u21 21) u85 85),(R u74 Z488 74)⟩,⟨Z1194,Z4958,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z5990,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4308,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1395 27),Z5162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6166,Z2389,Z2389⟩,⟨Z3219,Z7057,Z3219,Z3219⟩⟩,⟨⟨Z807,Z4724,Z807,Z807⟩,⟨Z1542,(R Z5421 u36 36),Z1542,Z1542⟩,⟨Z2583,(R (R Z6448 u21 21) u85 85),Z2583,Z2583⟩,⟨Z3380,Z7315,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z175,Z3755,(R (R Z7500 u21 21) u85 85),Z175⟩,⟨Z1030,(R (R Z4843 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1860,(R Z5767 u36 36),Z1860,Z1860⟩,⟨(R Z2830 u56 56),Z6789,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4040 u8 8) u72 72),Z7723,(R u74 Z509 74)⟩,⟨(R u120 Z1231 120),Z5065,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6043,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨Z2999,Z6943,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u110 110),(R Z4516 u36 36),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1429 91),Z5192,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z6292,Z2430,Z2430⟩,⟨Z3267,Z7081,Z3267,Z3267⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4754 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1564 27),(R Z5465 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u99 99),Z6554,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3479,Z7341,Z3479,Z3479⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,Z7357,(R u1 Z8 1)⟩,⟨Z883,(R (R Z4761 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1580 91),Z5473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,Z6568,Z2651,Z2651⟩⟩,⟨⟨Z187,Z3780,Z7512,Z187⟩,⟨Z1036,(R (R Z4852 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1885 37),(R Z5774 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2837 120),Z6795,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4054,Z7762,(R u91 Z541 91)⟩,⟨(R u120 Z1240 120),(R Z5078 u36 36),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2219 u108 108),(R (R Z6050 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6948,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R Z1473 u21 21),(R Z5317 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2435,(R (R Z6300 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3276,Z7090,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7400,(R u65 Z30 65)⟩,⟨Z925,(R (R Z4782 u8 8) u72 72),Z925,Z925⟩,⟨Z1626,Z5500,Z1626,Z1626⟩,⟨(R u120 Z2686 120),Z6702,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z7567 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,(R (R Z4874 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5840,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6825,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u74 Z593 74),Z4130,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1331 u10 10),Z5099,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6098,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z6977,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z763,(R Z4584 u36 36),Z763,Z763⟩,⟨Z1508,Z5371,Z1508,Z1508⟩,⟨(R u57 Z2490 57),Z6362,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,Z7116,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3642,Z7431,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z973 91),(R (R Z4800 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5572,Z1654,Z1654⟩,⟨(R u101 Z2738 101),Z6730,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3886,(R (R Z7595 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1147,(R (R Z4895 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1999 101),Z5954,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z6878,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z654,Z4226,Z654,Z654⟩,⟨(R u91 Z1383 91),Z5145,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2341 46),Z6130,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u46 Z3178 46),Z7029,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z784,Z4662,Z784,Z784⟩,⟨Z1529,Z5397,Z1529,Z1529⟩,⟨Z2559,(R (R Z6432 u21 21) u85 85),Z2559,Z2559⟩,⟨Z3351,Z7170,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,Z7485,(R u65 Z117 65)⟩,⟨Z1011,(R (R Z4821 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1759,(R Z5715 u36 36),Z1759,Z1759⟩,⟨(R u120 Z2790 120),Z6769,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u74 Z496 74),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7649,(R u74 Z496 74)⟩,⟨Z1199,(R Z5014 u36 36),Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z6018,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),Z6928,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4396,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1402 27),Z5172,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2405,Z6248,Z2405,Z2405⟩,⟨Z3240,Z7066,Z3240,Z3240⟩⟩,⟨⟨Z816,(R (R Z4737 u8 8) u72 72),Z816,Z816⟩,⟨Z1547,Z5440,Z1547,Z1547⟩,⟨Z2588,Z6480,Z2588,Z2588⟩,⟨Z3388,(R (R Z7320 u21 21) u85 85),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3547,Z7361,(R (R u1 Z18 1) u33 33)⟩,⟨Z901,(R (R Z4766 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1590 91),Z5481,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6680,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z191,Z3799,Z7526,Z191⟩,⟨Z1040,(R (R Z4858 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1891 101),(R Z5788 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2847,Z6804,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),(R Z4084 u36 36),Z7766,(R u91 Z550 91)⟩,⟨Z1254,Z5083,Z1254,Z1254⟩,⟨(R u44 Z2226 44),Z6058,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3052,Z6956,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4550,Z749,Z749⟩,⟨(R Z1495 u85 85),Z5324,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2441 44),Z6334,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3285 u56 56),(R (R Z7095 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7410,(R u65 Z34 65)⟩,⟨Z930,(R (R Z4786 u8 8) u72 72),Z930,Z930⟩,⟨Z1640,(R Z5511 u36 36),Z1640,Z1640⟩,⟨(R u120 Z2691 120),Z6712,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3841,(R (R Z7575 u21 21) u85 85),(R Z295 u72 72)⟩,⟨Z1135,(R (R Z4880 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1938 101),Z5850,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2903 120),Z6835,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 Z605 74),Z4154,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1350 74),Z5106,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6109,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z3142 121),Z6981,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z768,Z4604,Z768,Z768⟩,⟨Z1512,(R Z5375 u36 36),Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z6392,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3307 120),Z7132,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3649,Z7441,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z982 91),(R (R Z4804 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5596,Z1658,Z1658⟩,⟨Z2762,Z6736,Z2762,Z2762⟩⟩,⟨⟨Z406,(R (R Z3974 u8 8) u72 72),(R (R Z7625 u21 21) u85 85),Z406⟩,⟨Z1157,(R (R Z4903 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u104 Z2048 104),Z5974,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2941 121),Z6882,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,(R Z4276 u36 36),Z669,Z669⟩,⟨(R u91 Z1388 91),(R Z5150 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6154,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3205 u110 110),Z7033,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z798 u8 8),Z4670,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,Z5402,Z1535,Z1535⟩,⟨Z2570,(R (R Z6436 u21 21) u85 85),Z2570,Z2570⟩,⟨Z3357,Z7296,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3746,(R (R Z7489 u21 21) u85 85),Z141⟩,⟨Z1019,(R (R Z4827 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1763,Z5735,Z1763,Z1763⟩,⟨Z2804,Z6777,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4018 u8 8) u72 72),Z7680,(R u74 Z500 74)⟩,⟨Z1206,Z5021,Z1206,Z1206⟩,⟨(R u44 Z2119 44),Z6023,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2976 121),Z6932,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4412,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1422 91),Z5177,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z6273,Z2412,Z2412⟩,⟨Z3258,Z7070,Z3258,Z3258⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4744 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1551,Z5451,Z1551,Z1551⟩,⟨Z2592,Z6488,Z2592,Z2592⟩,⟨Z3446,(R (R Z7329 u21 21) u85 85),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7392,(R u65 Z22 65)⟩,⟨Z911,(R (R Z4771 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1597 91),Z5488,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2676,Z6690,Z2676,Z2676⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,Z7557,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1895 101),Z5797,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2889 120),(R (R Z6808 u21 21) u85 85),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4094,Z7844,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5089,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2233 44),Z6086,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3100,(R (R Z6960 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z753,(R Z4562 u36 36),Z753,Z753⟩,⟨Z1500,Z5333,Z1500,Z1500⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6347,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨(R u120 Z3292 120),(R (R Z7103 u21 21) u85 85),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7418 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4791 u8 8) u72 72),Z934,Z934⟩,⟨Z1645,Z5540,Z1645,Z1645⟩,⟨(R u37 Z2703 37),(R (R Z6718 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3861,(R (R Z7583 u21 21) u85 85),Z300⟩,⟨Z1139,(R (R Z4884 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5856,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2929 57),Z6844,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,⟨(R u27 Z1364 27),Z5116,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6113,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z6990,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨Z1516,(R Z5380 u36 36),Z1516,Z1516⟩,⟨Z2537,(R (R Z6402 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3313,Z7136,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,Z7450,(R u1 Z90 1)⟩,⟨Z995,(R (R Z4810 u8 8) u72 72),Z995,Z995⟩,⟨Z1712,(R Z5664 u36 36),Z1712,Z1712⟩,⟨(R (R Z2777 u38 38) u56 56),Z6744,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3982 u8 8) u72 72),(R (R Z7629 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1182,Z4945,Z1182,Z1182⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5982,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2945 121),Z6900,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,Z4286,Z674,Z674⟩,⟨(R u91 Z1392 91),(R Z5155 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6160,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3209 u110 110),Z7054,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z803 u8 8),Z4700,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5415,Z1539,Z1539⟩,⟨Z2579,(R (R Z6442 u21 21) u85 85),Z2579,Z2579⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3752,(R (R Z7497 u21 21) u85 85),(R Z165 u36 36)⟩,⟨Z1027,(R (R Z4838 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5761 u36 36),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2824,Z6781,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4026 u8 8) u72 72),Z7693,(R u74 Z506 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5033,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2131 44),Z6038,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2980 121),Z6936,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4444,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1426 91),Z5184,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z6283,Z2424,Z2424⟩,⟨Z3263,Z7078,Z3263,Z3263⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4751 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z5462,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z6525,Z2616,Z2616⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7396,(R u65 Z26 65)⟩,⟨Z918,(R (R Z4775 u8 8) u72 72),Z918,Z918⟩,⟨Z1620,Z5494,Z1620,Z1620⟩,⟨(R u120 Z2680 120),Z6695,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3818,Z7562,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1111,(R (R Z4868 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1899 101),Z5820,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z6816 u21 21) u85 85),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4110,Z7849,(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5093,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2242 44),Z6091,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3106 57),(R (R Z6968 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z758,(R Z4572 u36 36),Z758,Z758⟩,⟨Z1504,Z5361,Z1504,Z1504⟩,⟨(R u104 Z2470 104),Z6354,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R u120 Z3298 120),Z7108,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R (R Z7422 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),(R (R Z4796 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R Z5548 u36 36),Z1650,Z1650⟩,⟨(R u37 Z2714 37),Z6726,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3880,(R (R Z7587 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R Z1143 u85 85),(R (R Z4889 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5866,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2933 121),Z6874,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,Z4180,Z643,Z643⟩,⟨(R u91 Z1379 91),Z5131,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2325 u110 110),(R (R Z6118 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u46 Z3172 46),Z6999,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z777,Z4644,Z777,Z777⟩,⟨Z1524,Z5387,Z1524,Z1524⟩,⟨Z2548,(R (R Z6406 u21 21) u85 85),Z2548,Z2548⟩,⟨Z3326,Z7166,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3697,Z7480,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1003,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1003,Z1003⟩,⟨(R (R Z1737 u33 33) u38 38),Z5693,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u120 Z2781 120),Z6765,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z3998 u8 8) u72 72),Z7633,(R u74 Z489 74)⟩,⟨(R Z1195 u85 85),Z4963,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),Z6010,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z6920,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4322,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1396 27),Z5163,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6167,Z2392,Z2392⟩,⟨Z3232,Z7058,Z3232,Z3232⟩⟩,⟨⟨Z809,Z4726,Z809,Z809⟩,⟨Z1543,Z5425,Z1543,Z1543⟩,⟨Z2584,Z6450,Z2584,Z2584⟩,⟨Z3382,Z7316,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z7502,Z176⟩,⟨Z1031,(R (R Z4846 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u104 Z1863 104),(R Z5768 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2831 u56 56),Z6790,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4042 u8 8) u72 72),Z7724,(R u74 Z510 74)⟩,⟨Z1232,Z5066,Z1232,Z1232⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6944,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4522,Z724,Z724⟩,⟨(R u91 Z1430 91),(R Z5198 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z6294,Z2431,Z2431⟩,⟨Z3268,(R (R Z7082 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4757 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1565 27),(R Z5468 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u99 99),Z6558,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3483,Z7343,Z3483,Z3483⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37787 ok37787)
