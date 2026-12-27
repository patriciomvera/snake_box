import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 999887084515360800) (lf 57349)) (node (lf 105014032031887) (lf 1117015862219309152) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091037) (lf 10335182874) (lf 16980091037) (lf 16980091037)) (node (lf 140752589652128) (lf 8191147079233580695564) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1188972292462395396) (lf 3375401) (lf 108864268189756) (lf 1188972292462395396)) (node (lf 6912548903) (lf 138550948364346) (lf 6912548903) (lf 6912548903)) (node (lf 7822338331541218279556) (lf 135805525344326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 87970459942926) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136316053) (lf 3375461) (lf 8781695123058330501190) (lf 117110136316053)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698586323) (lf 1062926487000285192) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7231916391796985692180) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 666607515064238088) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 15838806024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 103364428267546) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1204359) (lf 1157564759124213952) (lf 9445777888822361391136) (lf 1204359)) (node (lf 35736342732825) (lf 98966515908636) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 1112510064977739808) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681093) (lf 891789697402585100) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1155211) (lf 3424567) (lf 8117459212916736180292) (lf 1155211)) (node (lf 10920940896786848227366) (lf 123159530176596) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035945575395639430) (lf 15838666832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007723) (lf 8560136005003482988558) (lf 1007723) (lf 1007723))) (node (node (lf 10671546515) (lf 3252619) (lf 1044957166320730192) (lf 10671546515)) (node (lf 4362477615) (lf 8412724189696705167388) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 8117233999950018412552) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566565) (lf 107762072190996) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384602653) (lf 954848892238331932) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 999897532694511624) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 7305550241306580729868) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 990876586591518746) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 108863462883376) (lf 9463472261)) (node (lf 123705863938201) (lf 117658348077086) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421857) (lf 990888681219186736) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 140746884644876) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95667109314694) (lf 3195205) (lf 8560280149878373056580) (lf 95667109314694)) (node (lf 15637749897) (lf 8264843990133075312664) (lf 15637749897) (lf 15637749897)) (node (lf 1486246157188972610) (lf 16577839214) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449960495) (lf 999877188910710798) (lf 7449960495) (lf 7449960495))) (node (node (lf 88520954929301) (lf 3383707) (lf 140752387571806) (lf 88520954929301)) (node (lf 1482805) (lf 1035937876733116456) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 1062937482116726792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 130851816718356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506840682645) (lf 1026907585788018718) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 990890333708189708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 8781316788803793485836) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711701987074490430) (lf 9445723842328297963546) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 140749300564016) (lf 4764852231)) (node (lf 15369314467) (lf 102266258800686) (lf 15369314467) (lf 15369314467)) (node (lf 9445602264933327044768) (lf 1044938479656304700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 7231790287708884205582) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074131) (lf 3473749) (lf 1044943972181082182) (lf 46730922074131)) (node (lf 1941681) (lf 8264925057125391384604) (lf 1941681) (lf 1941681)) (node (lf 15906480269) (lf 1112519965414375528) (lf 15906480269) (lf 15906480269)) (node (lf 8657952817) (lf 8781695092272004923406) (lf 8657952817) (lf 8657952817))) (node (node (lf 10404224882845128286226) (lf 13087703092) (lf 8781695136252470034526) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 9298167921729048674362) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 8117450172732132589576) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 720660608143589402) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52229017165851) (lf 1135009370007896122) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 1112496870032703508) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332689952801) (lf 6936696424625011425292) (lf 53332689952801) (lf 53332689952801)) (node (lf 2105473) (lf 103364830920736) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286727) (lf 141304359002361) (lf 122056528871456) (lf 286727)) (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 1112510064575086618) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 7231970430594467725324) (lf 7181492323) (lf 7181492323))) (node (node (lf 110511187370119) (lf 3506473) (lf 120958896275516) (lf 110511187370119)) (node (lf 11342766215) (lf 125357211287616) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 1153057307581481030) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 7231916388498450808846) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822230220957885309074) (lf 3539301) (lf 9445804931310846591046) (lf 7822230220957885309074)) (node (lf 131404458762415) (lf 1008916278163537948) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 6936615357632695353352) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 8191147083631627206676) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 16913031292) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 720650710592782344) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 1062970467466051592) (lf 139103322218715) (lf 139103322218715)) (node (lf 9372081034554964132026) (lf 8781496940485470027802) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335435) (lf 3195139) (lf 103365904662576) (lf 1335435)) (node (lf 10625612834976808796184) (lf 116558702215196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 1153057305031344160) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 9395896332) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 147336437276676) (lf 3522875) (lf 13153992772) (lf 147336437276676)) (node (lf 10920940896786848227336) (lf 125359358771296) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128106595131529) (lf 14765416540) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943843) (lf 8117450176030667472910) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642887) (lf 3449251) (lf 1071984262045827152) (lf 14429642887)) (node (lf 12953460911) (lf 8486529180390187106332) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 6493947543058389352456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 9445615752638705991700) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569869) (lf 1008913529384468508) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 806229005090111500) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 8559928838321111941132) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 1071941381092147226) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 1062958375522320432) (lf 10000375941)) (node (lf 1008894837821505688) (lf 139648580960286) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 1112516663121346608) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777123) (lf 9445723834631716569100) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812111379) (lf 3162439) (lf 1062971571004227652) (lf 1812111379)) (node (lf 128105521160329) (lf 8264852999531353325596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679499) (lf 1044956066809086003) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 1152999578523009038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349909) (lf 1138755) (lf 15973843054) (lf 101715631349909)) (node (lf 103916265447573) (lf 9150620980841263448104) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 8191147077034557440008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 1062970468271357972) (lf 974935) (lf 974935))) (node (node (lf 103914386137229) (lf 1026927928699289640) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 1044933529236733964) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 6936669403027247153164) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985919) (lf 9445777885523826507802) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 8781641067768174051376) (lf 10134560903)) (node (lf 1482921) (lf 138550143057966) (lf 1482921) (lf 1482921)) (node (lf 1614019) (lf 13154803780) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 1062930885449515022) (lf 8121032807) (lf 8121032807))) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 122059079008326) (lf 83417800140907063963435012)) (node (lf 1548429) (lf 900818891990007836) (lf 1548429) (lf 1548429)) (node (lf 5436465167) (lf 1153057310265835630) (lf 5436465167) (lf 5436465167)) (node (lf 7047094321) (lf 6936669407425293664276) (lf 7047094321) (lf 7047094321))) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 9445804944504986124382) (lf 10404369013426501148690)) (node (lf 1515671) (lf 9298167925027583557696) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 108860778528776) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 8560009910810986151962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 12013699092) (lf 12685107357) (lf 12685107357)) (node (lf 70925010313249) (lf 8117288045344570212364) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 1062952876890357792) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548899) (lf 141304358969537) (lf 140748226822176) (lf 548899)) (node (lf 8191210140627843104910) (lf 1144050654123114616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 846764694902824992) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 8560136003903971360780) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110512261111941) (lf 3326251) (lf 130854501072956) (lf 110512261111941)) (node (lf 11745419399) (lf 14228717652) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 2023504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150634525732254580904) (lf 8117360104038119899150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677910035) (lf 3457383) (lf 1933392) (lf 1677910035)) (node (lf 855780697969049742) (lf 1135017067730141212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 46734814781461) (lf 1062927586511929352) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 7231970434992514236436) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 711652313336627224) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 74772159815688) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928845) (lf 8781650052977196253192) (lf 123709890928845) (lf 123709890928845)) (node (lf 14020102025499227619388) (lf 8117450182627737239578) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1597603) (lf 3514795) (lf 882802289357127728) (lf 1597603)) (node (lf 10625756967207516209176) (lf 126454307012636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 891809487940640816) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638241477) (lf 129751767973900) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3309885) (lf 129755526070340) (lf 918820095354028164)) (node (lf 97318121824393) (lf 126459138850916) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044945627757707400) (lf 16577790056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484331) (lf 8781532962685419290638) (lf 16980484331) (lf 16980484331))) (node (node (lf 18143619768329) (lf 3187075) (lf 1153052355081388112) (lf 18143619768329)) (node (lf 434227) (lf 9150620974244193681436) (lf 434227) (lf 434227)) (node (lf 9003002017000365523092) (lf 8117261021547782684680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 990873288056635412) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682651) (lf 1135014318951071772) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094124059) (lf 1112485874379390988) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 5682263784414951669772) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 127553684439066) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 999895880608383024) (lf 13221666949)) (node (lf 1008911880453062808) (lf 105564391079976) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 1112496872717058108) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 1062977064804352012) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3195211) (lf 8781695121958818873412) (lf 10403094675)) (node (lf 7181131811) (lf 6862945485923151052828) (lf 7181131811) (lf 7181131811)) (node (lf 1794187) (lf 135805525524572) (lf 1794187) (lf 1794187)) (node (lf 131407344877742) (lf 15838855182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 720660063086346376) (lf 13087506460) (lf 1062971572614840412) (lf 720660063086346376)) (node (lf 12685058197) (lf 1135017069340753972) (lf 12685058197) (lf 12685058197)) (node (lf 8255152219) (lf 7305757404690416893960) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 9445732846229017837588) (lf 2023639) (lf 2023639))) (node (node (lf 6936696433977169445004) (lf 837768496066019380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 891811142040076302) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479582) (lf 84671790792716) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 140204578824415) (lf 6936768493214165762080) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11208351879) (lf 3244315) (lf 1062977067220271152) (lf 11208351879)) (node (lf 15369412777) (lf 123157382692916) (lf 15369412777) (lf 15369412777)) (node (lf 1613893) (lf 135805525327940) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 7305604285601620901902) (lf 7047258153) (lf 7047258153))) (node (node (lf 86321931657363) (lf 3342685) (lf 140750776959046) (lf 86321931657363)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 6936606350433440595976) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 1062934184387100692) (lf 958547) (lf 958547))) (node (node (lf 120407060603027) (lf 14228676692) (lf 1153052362329292910) (lf 120407060603027)) (node (lf 1466519) (lf 1135030264822464608) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 9445624753240890982408) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 792718202181648410) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282395) (lf 126457260564582) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 129752305164308) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 8781370831999322030092) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658083937) (lf 8560172043696106668064) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 9445723845626832846880) (lf 1204357)) (node (lf 35736342749213) (lf 13423018008) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 12013797408) (lf 12953575599) (lf 12953575599)) (node (lf 1603345245998456900) (lf 107761535320076) (lf 1603345245998456900) (lf 1603345245998456900))) (node (node (lf 900812293645844612) (lf 3473717) (lf 8781641074365243818044) (lf 900812293645844612)) (node (lf 1384489) (lf 15436677222) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 127555362160720) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449960547) (lf 8781442890692871716878) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893331) (lf 3482023) (lf 1044956066809086032) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 9150539909450900865052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879316) (lf 6493920521460625080328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 8560136008302017871892) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 878297595318222876) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622761) (lf 16577003528) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 1153051256106778632) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768189) (lf 8781532969282489057306) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8560172052492199690288) (lf 4630585349)) (node (lf 106113677910169) (lf 92369580261406) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 11811577904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 122055186694156) (lf 16443547845) (lf 16443547845))) (node (node (lf 1216014783430647814) (lf 3440961) (lf 127556503011396) (lf 1216014783430647814)) (node (lf 11879653513) (lf 138555109113976) (lf 11879653513) (lf 11879653513)) (node (lf 876623) (lf 2023660) (lf 876623) (lf 876623)) (node (lf 1135037413930598604) (lf 8191246159524894654478) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 31338296188937) (lf 3416479) (lf 130856648556636) (lf 31338296188937)) (node (lf 1482931) (lf 7822176178857304195102) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 9445426594857286320136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 120956211920916) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230797) (lf 810734803673841694) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001528610971) (lf 9395658764) (lf 138001528610971) (lf 138001528610971)) (node (lf 105784551419033653416149022) (lf 666609716033650700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 8191345245313766752282) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 122057602613296) (lf 2617319431)) (node (lf 1368227) (lf 126455112319016) (lf 1368227) (lf 1368227)) (node (lf 7121298999747529801888) (lf 12617441340) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 1153051256375214092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 3244369) (lf 9445804930211334963268) (lf 14161240211)) (node (lf 163834346553378) (lf 8412471988117571960860) (lf 163834346553378) (lf 163834346553378)) (node (lf 15906480325) (lf 129757942186035) (lf 15906480325) (lf 15906480325)) (node (lf 8657952873) (lf 1062970467868704782) (lf 8657952873) (lf 8657952873))) (node (node (lf 828750302635262088) (lf 13087604776) (lf 9445777921807710224476) (lf 828750302635262088)) (node (lf 516153) (lf 1135017069743407162) (lf 516153) (lf 516153)) (node (lf 6107586587) (lf 8781496930589865377800) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 1153051256912085012) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414155484147122316) (lf 109964250529850) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 9530433550) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 1062934183850229772) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 8191147090228696973344) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7305658333200028598407) (lf 3178785) (lf 107764756545596) (lf 7305658333200028598407)) (node (lf 15369412741) (lf 116560715481146) (lf 15369412741) (lf 15369412741)) (node (lf 117111747322053) (lf 1044943972181000243) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608659657) (lf 8559982882616152113166) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136283283) (lf 3342687) (lf 8560289158177139441734) (lf 117110136283283)) (node (lf 3154436111) (lf 9150422815860589019164) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 76974940848136) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8117288049742616723476) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 15033983072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1368215) (lf 9298276029010826690656) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1152996279988125704) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8560081968405024210970) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 1008922877850550356) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472861) (lf 1112496870435356698) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668572) (lf 7305703363693911605260) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590849) (lf 108862389141536) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 129753110151200) (lf 155653)) (node (lf 122606218076303) (lf 1135030260728823904) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 10335739930) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 8560081960708442816524) (lf 6913040483) (lf 6913040483))) (node (node (lf 1188972293469052934) (lf 3408169) (lf 8117459208518689669180) (lf 1188972293469052934)) (node (lf 6912598055) (lf 139650460008506) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 1112519963132674118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 8781370833098833657870) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136348821) (lf 3391845) (lf 9445777909713082318918) (lf 117110136348821)) (node (lf 97318524477583) (lf 9150449837458353291292) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 8781280757807751200776) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 792714903646765076) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 16644137080) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 1112470480947937288) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 130851011411976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 8117414153830718210074) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335431) (lf 1157564758855778496) (lf 1071986464424575008) (lf 1335431)) (node (lf 53328528777241) (lf 102265050841116) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 129754385874976) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 8191246158425383026700) (lf 15906676963) (lf 15906676963))) (node (node (lf 1171595) (lf 3522871) (lf 8191246189211708604484) (lf 1171595)) (node (lf 10920940892388331929608) (lf 138552693194836) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 128106595147973) (lf 16577822800) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 7305793436785970806798) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642899) (lf 3375481) (lf 129757271015504) (lf 14429642899)) (node (lf 4362477609) (lf 9150593952646429409308) (lf 4362477609) (lf 4362477609)) (node (lf 121510330671253) (lf 1062930885046861832) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 8117450179329202356244) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 129754385678344) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 639588118269378572) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719037) (lf 999883785980477466) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 8117459201921619902512) (lf 10000343173)) (node (lf 123708011454621) (lf 123155906297886) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 990888683031461936) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 8191345237617185357836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95668115988618) (lf 3227973) (lf 1062970471492583492) (lf 95668115988618)) (node (lf 101716705222793) (lf 6862900449926877265948) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679555) (lf 17180917811) (lf 1679555) (lf 1679555)) (node (lf 8523735143) (lf 1044913185855504398) (lf 8523735143) (lf 8523735143))) (node (node (lf 84122774184073) (lf 3408255) (lf 15839592552) (lf 84122774184073)) (node (lf 11363716799950966136882) (lf 1117002670025932840) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 8781370829800298774536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 140747421515796) (lf 991351) (lf 991351))) (node (node (lf 103914654638221) (lf 1116979578335592478) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 1112510063635562508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 9445399575458545303564) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457101795695841518534718) (lf 1062971568185655322) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 8191345257408394657840) (lf 4764917767)) (node (lf 1482915) (lf 105564793733166) (lf 1482915) (lf 1482915)) (node (lf 9445602263833815416992) (lf 129754989035571) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274597) (lf 81373390077966) (lf 7047274597) (lf 7047274597))) (node (node (lf 29139004497941) (lf 3490133) (lf 1071965570347958342) (lf 29139004497941)) (node (lf 12685025421) (lf 9297942725255005323292) (lf 12685025421) (lf 12685025421)) (node (lf 5436465223) (lf 1153057309863182440) (lf 5436465223) (lf 5436465223)) (node (lf 7449747505) (lf 9445777878926756741134) (lf 7449747505) (lf 7449747505))) (node (node (lf 10404368998033204142098) (lf 12483387450) (lf 9445777922907221852254) (lf 10404368998033204142098)) (node (lf 1515699) (lf 9150611983537613340730) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 8560172030501967134728) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 87971265249306) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022421519) (lf 1144021520219095098) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 81369229582356) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 7231844329804901122060) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 8117414157129253093408) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548871) (lf 141304359002337) (lf 127554087092256) (lf 548871)) (node (lf 7010483411371519295630) (lf 1117019164512288870) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 129754385825818) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 7305757406889440149516) (lf 15504023779) (lf 15504023779))) (node (node (lf 110512261111943) (lf 3162411) (lf 122058407919676) (lf 110512261111943)) (node (lf 15503532199) (lf 136352327729216) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504854511682) (lf 655411) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425608) (lf 7305703364793423233038) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 14764703824) (lf 7822230218758660702340)) (node (lf 131403519221903) (lf 1026930676673052700) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 7231763262812585050120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8560081965106489327636) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 17046790270) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 1112485874110955528) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 8781641045777941495816) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 7305793443383040573466) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3227907) (lf 8117414165925346115632) (lf 1597579)) (node (lf 10625756950164884652056) (lf 117658213859356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9371810785588751483038) (lf 846775148047990832) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906709733) (lf 990868890010124300) (lf 15906709733) (lf 15906709733))) (node (node (lf 17985282052) (lf 3178813) (lf 990899676335702084) (lf 17985282052)) (node (lf 11879653543) (lf 136354475212896) (lf 11879653543) (lf 11879653543)) (node (lf 127556839325892) (lf 16577691740) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846282987) (lf 8191237152325639897102) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 1153049056546455632) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9150611967044938924060) (lf 106114751783081) (lf 106114751783081)) (node (lf 990909030104334484) (lf 6936669400828223897608) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 891794095449096212) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397525) (lf 1116978478823964700) (lf 88521223397525) (lf 88521223397525)) (node (lf 9150449853405299277976) (lf 1112473779751305228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690034775) (lf 1062927586780364812) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664527069) (lf 1153006175592775706) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155205) (lf 3326221) (lf 8781541988576371720240) (lf 1155205)) (node (lf 8265006124671624773784) (lf 95668786282536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 129754386006064) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608643271) (lf 8560289126291302236172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 3211591) (lf 8781650085962545086532) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 8412426952121298173980) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 129757136781363) (lf 1794243) (lf 1794243)) (node (lf 131407411994799) (lf 120955809267726) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715094446217) (lf 10201686040) (lf 17181802624) (lf 101715094446217)) (node (lf 12416622741) (lf 900822192135553076) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 8560081958509419560968) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 8781641052375011262484) (lf 2040055) (lf 2040055))) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 135805524869132) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 7231817308207136849932) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 1071986464021921818) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 8560289146082511536176) (lf 11208302727)) (node (lf 1384581) (lf 102266661453876) (lf 1384581) (lf 1384581)) (node (lf 1630403) (lf 1112510067393658948) (lf 1630403) (lf 1630403)) (node (lf 7047274537) (lf 5903651735997144842254) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 127556637229126) (lf 83418980732527781374738436)) (node (lf 1941693) (lf 8264952078723155656732) (lf 1941693) (lf 1941693)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 693635711844433940) (lf 8657707057) (lf 8657707057))) (node (node (lf 102815008792731) (lf 1638539) (lf 1071986469256413288) (lf 102815008792731)) (node (lf 2023609) (lf 9371954901322555981888) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 8560181037701221892104) (lf 14698569883) (lf 14698569883)) (node (lf 1121531563521933496) (lf 1062937483324686362) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882882575) (lf 1135012668542779456) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091067) (lf 1044933529773604884) (lf 16980091067) (lf 16980091067)) (node (lf 70925010214945) (lf 8191075021639542636556) (lf 70925010214945) (lf 70925010214945)) (node (lf 8658083961) (lf 882793493264105504) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358772929) (lf 8191345248612301635616) (lf 9518817198302440767492)) (node (lf 8191210140627843072142) (lf 1144050657881211000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 1112492472791433248) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8781496932788888633356) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3309873) (lf 140750105870396) (lf 110512261243017)) (node (lf 15503581351) (lf 14362935382) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 120952453726259) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 8191147080333092323342) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2080579607) (lf 3539303) (lf 15972810832) (lf 2080579607)) (node (lf 1071961176731410598) (lf 1144024266984898588) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672045637) (lf 9445372551661757775880) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 7305757411287486660628) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 98415418146824) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 1062977064535916552) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 8191237158922709663770) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 107763951239216) (lf 7158066364012550996100)) (node (lf 88521357631641) (lf 136349911810076) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 891811144321777712) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081079493) (lf 1071933684510752780) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1171471) (lf 3350935) (lf 1071964470836330564) (lf 1171471)) (node (lf 128104984289447) (lf 136354743648356) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839325832) (lf 1933363) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484325) (lf 9445615749340171108366) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143619751945) (lf 3219847) (lf 122060555403356) (lf 18143619751945)) (node (lf 483379) (lf 9298275991627431346204) (lf 483379) (lf 483379)) (node (lf 1098999269653250196) (lf 8191047997842755108872) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114357) (lf 999880487445594132) (lf 16712114357) (lf 16712114357))) (node (node (lf 86322065875085) (lf 1144021518205829148) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 1112492471449255948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345000124) (lf 15838953498) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1613957) (lf 3260687) (lf 1044931877553176624) (lf 1613957)) (node (lf 1335331) (lf 13423149096) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 103359462211635) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 8781695091172493295628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3342667) (lf 9445777908613570691140) (lf 14161191059)) (node (lf 163831125229602) (lf 900812294920142876) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925259) (lf 1112519964609069148) (lf 1925259) (lf 1925259)) (node (lf 139654017663150) (lf 130851414065166) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 828750302635278484) (lf 10604339230) (lf 9445732885811436437596) (lf 828750302635278484)) (node (lf 134702859460757) (lf 9298167918430513791028) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 103363220307976) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 1062977065341222932) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 109964250480692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 98415820800014) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465621446814) (lf 8117261023746805940236) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140204578824383) (lf 792721500716531744) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355835527) (lf 3277083) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 1482885) (lf 138550545711156) (lf 1482885) (lf 1482885)) (node (lf 1459212463387459588) (lf 108863664291910) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 693632413309550606) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516071190675) (lf 3162463) (lf 8560280150977884684358) (lf 99516071190675)) (node (lf 3288719375) (lf 900822190524940316) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 7231754255613330292744) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 6936696429023057936404) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 14362435670) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 1035953272043389028) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 9127460872) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 96767358402586) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326811) (lf 136352864755832) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 135805524934676) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212065) (lf 9445453618654073847820) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658083905) (lf 8781532972581023940640) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1335429) (lf 141303956119745) (lf 9445732852826087604256) (lf 1335429)) (node (lf 35736342749209) (lf 86871887822876) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 10738393120) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 8560172032700990390284) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 7379454317793297612932) (lf 3522869) (lf 8781695117560772362300) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 16644636792) (lf 26940786663433) (lf 26940786663433)) (node (lf 963880284776317062) (lf 135805256138832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8255299691) (lf 7305757407988951777294) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 3391859) (lf 129757136781392) (lf 10671562903)) (node (lf 1450033) (lf 9371900838335818137628) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 6936642379230459625480) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131109) (lf 1062952876085051412) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521685) (lf 878304192388087836) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 990866690986631176) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 9445804897225986129928) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 891797393983979546) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1062957276010676272) (lf 1409392645)) (node (lf 123705863954585) (lf 95668115193886) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288176160) (lf 12013928496) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9003074085041039229124) (lf 127552744914956) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1216014783430770703) (lf 3522881) (lf 15839297604) (lf 1216014783430770703)) (node (lf 15637815465) (lf 139654620758136) (lf 15637815465) (lf 15637815465)) (node (lf 745539) (lf 15972810803) (lf 745539) (lf 745539)) (node (lf 1957999) (lf 8560181040999756775438) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598996) (lf 3441021) (lf 140752253354076) (lf 10330428900450345598996)) (node (lf 1532083) (lf 9150539910550412492830) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 6936696422425988169736) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 122055723565076) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730843) (lf 837756401438113822) (lf 121508719730843) (lf 121508719730843)) (node (lf 855787295844221082) (lf 12013633548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 81373255860236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8560280126788628873242) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 127555160834096) (lf 4764803079)) (node (lf 1859747) (lf 136350717116456) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595545776) (lf 16577429564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076843046387410583718) (lf 9445804899425009385484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 13288210502) (lf 7748434236364146507923)) (node (lf 1342130966965370914) (lf 8486258964412544385052) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13758931085) (lf 129757942308968) (lf 13758931085) (lf 13758931085)) (node (lf 7449944145) (lf 8560289127390813863950) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269787) (lf 11678081070) (lf 1071986468451106908) (lf 1269787)) (node (lf 466983) (lf 8412670162993851039802) (lf 466983) (lf 466983)) (node (lf 8255135771) (lf 7305793433487435923464) (lf 8255135771) (lf 8255135771)) (node (lf 13872496543863466164280) (lf 9445804903823055896596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117414157133615890572) (lf 954865384912748602) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658630518499585720348) (lf 1044933529370951694) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010329693) (lf 8781343810401557757964) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 8560081971703559094304) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3211553) (lf 8117450201319434911804) (lf 1122313)) (node (lf 1026919682362589316) (lf 123157785346106) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 112713432342661) (lf 1044943977214443590) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608659625) (lf 1062934183984447502) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339658901) (lf 3440993) (lf 1062971571138445382) (lf 99516339658901)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 5704933395) (lf 8117197971152999383048) (lf 5704933395) (lf 5704933395)) (node (lf 2056437) (lf 8560009907512451268628) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 15301959780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023591) (lf 9372063005305799114848) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 120955406614536) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 1062946279417839642) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326799) (lf 1117009268907638868) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685058205) (lf 891811142845382682) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095008) (lf 792710505600253964) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 9445624766435030515744) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 286725) (lf 70926620958785) (lf 1153009474127659040) (lf 286725)) (node (lf 122608365592731) (lf 1144037459983581280) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 16577151002) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1062946278478315532) (lf 7181475939) (lf 7181475939))) (node (node (lf 1188972293469052932) (lf 3424553) (lf 8560181066288524214332) (lf 1188972293469052932)) (node (lf 11342766243) (lf 13423345728) (lf 11342766243) (lf 11342766243)) (node (lf 8412670170696942895236) (lf 1153030364848504883) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 9445453619753585475598) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6641530511650192507012) (lf 3424613) (lf 1071986466974711878) (lf 6641530511650192507012)) (node (lf 131403519221927) (lf 9298023790048298139676) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 5460875831733246869512) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 96766955749396) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 16644595832) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 693629112828510216) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 140746616209416) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 8560136011600552755226) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597575) (lf 1157563659344150720) (lf 1153051257717391392) (lf 1597575)) (node (lf 53330676293661) (lf 105563585773596) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 135805525032992) (lf 12819226783) (lf 12819226783)) (node (lf 15369789637) (lf 8560181039900245147660) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 3359035) (lf 8560181070686570725444) (lf 1269899)) (node (lf 10920940896786378440712) (lf 123159664394326) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 140754065293392) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 882783597659455502) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546503) (lf 3408249) (lf 1071978764487606352) (lf 10671546503)) (node (lf 1369129474381430824) (lf 9298167905236374257692) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134705007206549) (lf 8781316786604770230280) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 1062957274131628052) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 135805524836360) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 78074720927756) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 1044919782925271066) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122437) (lf 3244301) (lf 8191246178216592326704) (lf 1122437)) (node (lf 123708011454617) (lf 136350046027806) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 1112510066051481648) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798886) (lf 8560280119092047478796) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783713206178758790) (lf 3260741) (lf 8781641078763290329156) (lf 783713206178758790)) (node (lf 128105521225897) (lf 7822131141761518780444) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794253) (lf 17181335680) (lf 1794253) (lf 1794253)) (node (lf 7449927727) (lf 129751902191630) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520954929289) (lf 3441023) (lf 130857453863016) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 8486529186987256873000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 96766150443016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 8191345242015231868948) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682637) (lf 1134993976845107230) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 999897532962947084) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 5903651734897633214476) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 1062977065743876122) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 8560280138883256778800) (lf 4765048839)) (node (lf 1876131) (lf 13423198254) (lf 1876131) (lf 1876131)) (node (lf 565315) (lf 129754989518908) (lf 565315) (lf 565315)) (node (lf 66527500755045) (lf 8117234003248553295886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 3359063) (lf 1153030364848586822) (lf 46731190542357)) (node (lf 15906349233) (lf 6862999529118679597084) (lf 15906349233) (lf 15906349233)) (node (lf 6376005711) (lf 140753327513728) (lf 6376005711) (lf 6376005711)) (node (lf 8657903697) (lf 1071986463216615438) (lf 8657903697) (lf 8657903697))) (node (node (lf 10404369013426501156891) (lf 13087752250) (lf 1071986468585324638) (lf 10404369013426501156891)) (node (lf 1564857) (lf 1008916280579457088) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1062957273326321672) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8117288053041151606810) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165839) (lf 109964250579008) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107381) (lf 98416223453204) (lf 12685107381) (lf 12685107381)) (node (lf 70925010313297) (lf 720652911562194956) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658083965) (lf 8191201133424225517600) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 15839002656) (lf 286739)) (node (lf 8191075032088930599054) (lf 1135043454868357240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 135805524983834) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 103363488743436) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001325701) (lf 3195179) (lf 127555966140476) (lf 92919001325701)) (node (lf 11745419427) (lf 138551351017536) (lf 11745419427) (lf 11745419427)) (node (lf 12027664488512300269574) (lf 1466448) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425576) (lf 792711605111881742) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 14898937936) (lf 7822230220957683957892)) (node (lf 131403384938639) (lf 1035937875927810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 1062946279015186452) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 17047249022) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 1112492471180820488) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 9445723832432693313544) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889361469) (lf 882790194729222170) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8191201142220318539824) (lf 1335443)) (node (lf 10625756967207516225564) (lf 123155772080156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 1112492473865175088) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 999876089399083020) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 17985404941) (lf 3195197) (lf 999906875724660804) (lf 17985404941)) (node (lf 11342766217) (lf 138553498501216) (lf 11342766217) (lf 11342766217)) (node (lf 110514207752328) (lf 14898937907) (lf 110514207752328) (lf 110514207752328)) (node (lf 1126030764565946594) (lf 8560172033800502018062) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1253401) (lf 3506553) (lf 130857722298448) (lf 1253401)) (node (lf 12953460905) (lf 9298185919634883772444) (lf 12953460905) (lf 12953460905)) (node (lf 1098999269653364884) (lf 7231817306008113594376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 108861583835156) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 1116999920441557020) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1112477078286237708) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8781289767206029213708) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664395965) (lf 120956614574106) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 11811815472) (lf 13221601413)) (node (lf 1008911880453079196) (lf 98967321215016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 135805525164080) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777095) (lf 1062971567246131212) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 82814444134824463330082835) (lf 3227975) (lf 9445732872617296904260) (lf 82814444134824463330082835)) (node (lf 3959808035) (lf 9297870667660967264284) (lf 3959808035) (lf 3959808035)) (node (lf 1925315) (lf 129757137494108) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 122055320911886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 13087473688) (lf 140753461313646) (lf 101715631349897)) (node (lf 16443187381) (lf 8264979113515059462196) (lf 16443187381) (lf 16443187381)) (node (lf 6376104027) (lf 1062946278209880072) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 9445723839029763080212) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730837) (lf 1135014319756378152) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 1112519959240359948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621479638) (lf 7305604284502109274124) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358887615) (lf 1153051257314738202) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355786375) (lf 3162395) (lf 1062971569662050352) (lf 13355786375)) (node (lf 1876137) (lf 105565196386356) (lf 1876137) (lf 1876137)) (node (lf 1728707) (lf 1112511166905303108) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 6493947546356924235790) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 3195229) (lf 15839313990) (lf 83418980840616371454885892)) (node (lf 1941645) (lf 9150395794262824747036) (lf 1941645) (lf 1941645)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 1657395038999347248) (lf 84672327663636) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 120407194837147) (lf 1638595) (lf 1153051262549229672) (lf 120407194837147)) (node (lf 1564851) (lf 9298276011418640646208) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1062958372837965832) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315186360) (lf 6936768489915630878746) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357615255) (lf 1144019867797536832) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 129752304607252) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 8560009903114404757516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023808609) (lf 107762877497376) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1106053) (lf 141304224751841) (lf 8560280130087163756576) (lf 1106053)) (node (lf 8191210140077751713934) (lf 1144052853146370172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 87966299349024) (lf 8523341871) (lf 8523341871)) (node (lf 1603345245998456930) (lf 7305793435686459179020) (lf 1603345245998456930) (lf 1603345245998456930))) (node (node (lf 756688309476966532) (lf 3391797) (lf 8560280145480326545468) (lf 756688309476966532)) (node (lf 15503515783) (lf 15034024032) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 120958292295760) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020815994978472) (lf 8560081961807954444302) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5838675991) (lf 3285391) (lf 17180917840) (lf 5838675991)) (node (lf 1071953480082833550) (lf 8265096193911231774748) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995510293) (lf 5682263782215928414216) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 103364025614356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 756690508633669660) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 9127223304) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 9445777875628221857800) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 8560172040397571784730) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8117450194722365145136) (lf 872488965)) (node (lf 106113677910173) (lf 138548935098396) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 891809491229130800) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443613413) (lf 1152998479011381260) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 3375425) (lf 1153029265336959044) (lf 25840603750407)) (node (lf 128104447402121) (lf 138553766936676) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839309448) (lf 1933491) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 891790796914212878) (lf 15906676941) (lf 15906676941))) (node (node (lf 31338296188949) (lf 3375485) (lf 127558113624156) (lf 31338296188949)) (node (lf 417827) (lf 9372062967922403770396) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1062934183581794312) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 129752304844820) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186389) (lf 756691608145297438) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 891811141905858572) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 6493920523659648335884) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 130852219371546) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1071953475720052784) (lf 1105927)) (node (lf 319523) (lf 123156577386536) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 12616958003) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 9445777877827245113356) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3178833) (lf 1071986466840494148) (lf 10403111059)) (node (lf 163834346455074) (lf 7822176177757792567324) (lf 163834346455074) (lf 163834346455074)) (node (lf 1053962173263921290) (lf 135805525540958) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 139654017630382) (lf 140747018862606) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 828746454143238280) (lf 13087522846) (lf 1062977070173061212) (lf 828746454143238280)) (node (lf 16443154581) (lf 8265006138411358617658) (lf 16443154581) (lf 16443154581)) (node (lf 8255168603) (lf 8117414143935113560072) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515496) (lf 9445777882225291624468) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8117414157133615939732) (lf 1116999922052169780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 9529876494) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530088606) (lf 8191048000041778364428) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140203773386943) (lf 96767761055776) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355901063) (lf 3293467) (lf 1071986465498316848) (lf 13355901063)) (node (lf 1876149) (lf 105565599039546) (lf 1876149) (lf 1876149)) (node (lf 1459221259480481796) (lf 990900775847247923) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 84671925010446) (lf 8121032745) (lf 8121032745))) (node (node (lf 99516339626131) (lf 3211615) (lf 1062970471626801222) (lf 99516339626131)) (node (lf 7449485359) (lf 8264979100320919928860) (lf 7449485359) (lf 7449485359)) (node (lf 7449731087) (lf 7305541231908302716936) (lf 7449731087) (lf 7449731087)) (node (lf 811091) (lf 720657309608706068) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 14362894422) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 1117018065336205412) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 999873890375827464) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 8117360110635189665818) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357582479) (lf 138551888470140) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559197) (lf 792718200235491354) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 6936768482219049484300) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658067577) (lf 9445615759235775758368) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 1157564759124410592) (lf 1062977066146529312) (lf 1597573)) (node (lf 53328528793625) (lf 92369446043676) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 16577200160) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425541) (lf 1062957273594757132) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 900812294652502150) (lf 3359031) (lf 891820483728162884) (lf 900812294652502150)) (node (lf 31339370061833) (lf 16913072252) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035937878814244998) (lf 15838347315) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909419) (lf 103363622961166) (lf 909419) (lf 909419))) (node (node (lf 10268893319) (lf 3473779) (lf 1071977664975962192) (lf 10268893319)) (node (lf 35737416622121) (lf 8265105201110486532124) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 666607517010395144) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 8781496937186935144468) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 109961632899100) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 1112510063367127048) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 5903597691702104670220) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067049149) (lf 1062958374045925402) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 8781532981377116962864) (lf 4630618117)) (node (lf 123708011454623) (lf 13423067166) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 11812134960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 15838838796) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3547567) (lf 130855037943876) (lf 783713206178758790)) (node (lf 12416524425) (lf 139654889193596) (lf 12416524425) (lf 12416524425)) (node (lf 876611) (lf 15973376110) (lf 876611) (lf 876611)) (node (lf 7449960551) (lf 9445624756539425865742) (lf 7449960551) (lf 7449960551))) (node (node (lf 10330428896601853558792) (lf 3539325) (lf 15839510622) (lf 10330428896601853558792)) (node (lf 1466531) (lf 7822257249148155150376) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 87970057289736) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223348365) (lf 864777999202385950) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004373065261234) (lf 9396215820) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195735) (lf 8117234002149041668108) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634747966) (lf 1062970468674011162) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 15839133744) (lf 1543626759)) (node (lf 1384611) (lf 138549740404776) (lf 1384611) (lf 1384611)) (node (lf 9445602264933595545760) (lf 990895284127760444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 5682263785514463297550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3342673) (lf 990900775847329862) (lf 1220629)) (node (lf 1548465) (lf 9150341751067296202780) (lf 1548465) (lf 1548465)) (node (lf 15906611405) (lf 135805525622888) (lf 15906611405) (lf 15906611405)) (node (lf 7449944113) (lf 8781650056275731136526) (lf 7449944113) (lf 7449944113))) (node (node (lf 32437673631771) (lf 13087653934) (lf 9445804943405474496604) (lf 32437673631771)) (node (lf 516135) (lf 8486457139288823463994) (lf 516135) (lf 516135)) (node (lf 14967087323) (lf 882780299124572168) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259417144) (lf 6936696432321592819738) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767516) (lf 1071955127135223822) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332690051105) (lf 9445426597056309575692) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 8781442900588476366880) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666164741) (lf 3277089) (lf 8560172059089269456956) (lf 22541666164741)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1044943973187911750) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 6493974567954688507918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108525703317) (lf 3490145) (lf 8781650087062056714310) (lf 117108525703317)) (node (lf 7449600047) (lf 9371783744745506291740) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 8190984947447971807240) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1062937482922033172) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 15302418532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023575) (lf 9150621013826612281444) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 122054918258696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 7231970438291049119770) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365609119) (lf 1135023663659057236) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980091061) (lf 84667764465690) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564941984) (lf 96766418878476) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 10738073632) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155655) (lf 8657838145) (lf 120957017227296) (lf 155655)) (node (lf 122606218043535) (lf 1035953271707844708) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 990876586591281178) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 8781442889593360089100) (lf 6778806307) (lf 6778806307))) (node (node (lf 92919001325703) (lf 3457321) (lf 12617121852) (lf 92919001325703)) (node (lf 11745435815) (lf 123158187999296) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172895966150788) (lf 1153030364848906310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 6936768483318561112078) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 1153051260267528262) (lf 7822122132367603810436)) (node (lf 105015240155279) (lf 954873082634993692) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 6493893499862860808200) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8117360107336654782484) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 16912572540) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 806229004821676040) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 8560280116893024223240) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 1062952876487704602) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204363) (lf 3162371) (lf 9445804910420125663264) (lf 1204363)) (node (lf 53330676293657) (lf 13423050780) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 1112519960582537248) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 9445624755439914237964) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1155085) (lf 3391803) (lf 9445624786226239815748) (lf 1155085)) (node (lf 89464347826477860678582280) (lf 139652339056726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 14764703795) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 107761669537806) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3424633) (lf 1153043558988234832) (lf 14429708439)) (node (lf 11879702697) (lf 9371954881531346681884) (lf 11879702697) (lf 11879702697)) (node (lf 134704470204565) (lf 9445399573259522048008) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 8781532965983954173972) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569877) (lf 1008892087766876188) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 1153057303420731400) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 8117206980551277395980) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653501) (lf 129752707498010) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 8560181059691454447664) (lf 13221568645)) (node (lf 864779649745649816) (lf 138549069316126) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 1044933531652653104) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118569510) (lf 1062970467734487052) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1204243) (lf 3342661) (lf 8560289157077627813956) (lf 1204243)) (node (lf 128104984289417) (lf 7895918118056491204636) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925325) (lf 17181892736) (lf 1925325) (lf 1925325)) (node (lf 8523735087) (lf 1071934784022380558) (lf 8523735087) (lf 8523735087))) (node (node (lf 88520954912905) (lf 3539327) (lf 140753058660456) (lf 88520954912905)) (node (lf 11363716797751741530132) (lf 9150611973642008690728) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553853078) (lf 8117360100739585015816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 8560280123490093989908) (lf 974951) (lf 974951))) (node (node (lf 121508719763613) (lf 1144001176099864606) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 1112511163147206668) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 6493947545257412608012) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985951) (lf 8781695098869074690074) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 1062970470150406192) (lf 9597689991)) (node (lf 15369412771) (lf 123156980039726) (lf 15369412771) (lf 15369412771)) (node (lf 581699) (lf 107764152664132) (lf 581699) (lf 581699)) (node (lf 57731273498665) (lf 8559955861018387841038) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3408215) (lf 120959567364166) (lf 46732801155093)) (node (lf 15906250893) (lf 7084360458003596869660) (lf 15906250893) (lf 15906250893)) (node (lf 7449747535) (lf 140754066178176) (lf 7449747535) (lf 7449747535)) (node (lf 8657903665) (lf 9445804900524521013262) (lf 8657903665) (lf 8657903665))) (node (node (lf 10404369013426366930962) (lf 12886040640) (lf 1153051261878141022) (lf 10404369013426366930962)) (node (lf 1515687) (lf 9150593972437638709312) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 9445615746041636225032) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 8191075029336124031002) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636696870927) (lf 1008911878976176192) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 9932529684) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 87970325725196) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841377) (lf 8560136014899087638560) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548883) (lf 141304358969569) (lf 130852622024736) (lf 548883)) (node (lf 8191210140627843104918) (lf 1135043458626453624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 1112485875721568288) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8117414146134136815628) (lf 15504007331) (lf 15504007331))) (node (node (lf 110511187370117) (lf 3309867) (lf 15839232060) (lf 110511187370117)) (node (lf 15503515811) (lf 139650862661696) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 974928) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1049465172316979368) (lf 96766553096206) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230220957885309060) (lf 3424615) (lf 15570108496) (lf 7822230220957885309060)) (node (lf 131404458745999) (lf 1117002669220626460) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 8117206978352254140424) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 8781442893991406600212) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069845) (lf 878287699444989976) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 1112496869227397128) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 1062971566977695752) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 107762474844186) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7305793455477668479024) (lf 1597587)) (node (lf 10625756967207516225560) (lf 125354795368476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221944865) (lf 1112496871911751728) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443580645) (lf 1044912086343876620) (lf 16443580645) (lf 16443580645))) (node (node (lf 147336437276676) (lf 3277117) (lf 1044942872669454404) (lf 147336437276676)) (node (lf 15637749927) (lf 139653010145376) (lf 15637749927) (lf 15637749927)) (node (lf 1044945627757707400) (lf 16577708126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726117) (lf 1062957273728974862) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619768341) (lf 3539321) (lf 140753327095888) (lf 18143619768341)) (node (lf 105564995961000) (lf 9371972895929856196636) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098995421161226388) (lf 84671522357256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 9932767252) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 1134992877333479452) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228358203) (lf 806241099718197260) (lf 4228358203) (lf 4228358203)) (node (lf 53332690001951) (lf 9445372553860781031436) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104127525053) (lf 122056126218266) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3211535) (lf 990888681219424304) (lf 1220741)) (node (lf 1008911880453079192) (lf 102265856147496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 1112519961656279088) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777063) (lf 9445732841830971326476) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3162443) (lf 1062977068562448452) (lf 10134659219)) (node (lf 7181033507) (lf 9371657643955939688476) (lf 7181033507) (lf 7181033507)) (node (lf 1925339) (lf 129757137002588) (lf 1925339) (lf 1925339)) (node (lf 139654017663206) (lf 127552879132686) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6789122479188201341064) (lf 10470121500) (lf 8560289170271767347292) (lf 6789122479188201341064)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869907) (lf 8781442887394336833544) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 1062971567783002132) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730829) (lf 1116999921649516590) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 1153019920293822476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008928926708973726) (lf 693631313797922828) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358756543) (lf 9445804907121590779930) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134610055) (lf 3195163) (lf 8781650074967428808752) (lf 10134610055)) (node (lf 12148088965) (lf 13423247412) (lf 12148088965) (lf 12148088965)) (node (lf 1859779) (lf 1112516664463523908) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 6936669404126758780942) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840616371656237060) (lf 3277149) (lf 130855172161606) (lf 83418980840616371656237060)) (node (lf 129754989985932) (lf 9297969746852769595420) (lf 129754989985932) (lf 129754989985932)) (node (lf 5302181903) (lf 6493884492663606050824) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 8117261028144852451348) (lf 958563) (lf 958563))) (node (node (lf 102814874558611) (lf 14228217940) (lf 9445804950002544263272) (lf 102814874558611)) (node (lf 1466535) (lf 9372062987713613070400) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 8781541966586139164680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 7231916395095520575514) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 125357748936804) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953559221) (lf 129754385776660) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976316379168) (lf 1062937482385162252) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023808577) (lf 8117450185926272122912) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1138821) (lf 141304224751809) (lf 1062970469076664352) (lf 1138821)) (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 10737836064) (lf 12953575611) (lf 12953575611)) (node (lf 1603338648727339076) (lf 882782498147827724) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 900803497552822404) (lf 3424565) (lf 1062970470955712572) (lf 900803497552822404)) (node (lf 8486285992611741450374) (lf 15302459492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 122057803939920) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1062946278612533262) (lf 1925227) (lf 1925227))) (node (node (lf 5838725143) (lf 3441009) (lf 999920069864292432) (lf 5838725143)) (node (lf 1071961176731410574) (lf 8412670146501176623132) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 5903624711100845686792) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8117414150532183326740) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 878294296783290396) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 12013600776) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218701) (lf 1071986462813962248) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768221) (lf 1062957274534281242) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 8191237171017337569328) (lf 1409359877)) (node (lf 123705863954589) (lf 139648446742556) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 1112497971423395888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 120955675049996) (lf 15906676933) (lf 15906676933))) (node (node (lf 1216014782356905990) (lf 3408193) (lf 120959433146436) (lf 1216014782356905990)) (node (lf 12416589993) (lf 136354877866086) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 1933431) (lf 745551) (lf 745551)) (node (lf 16980484301) (lf 108861181181966) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759285257) (lf 3391869) (lf 15839494236) (lf 31337759285257)) (node (lf 417811) (lf 9372080982320913285148) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 8781343808202534502408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 1153002877057892372) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230805) (lf 783713205909569566) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 98415686582284) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 6936642381429482881036) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9335178535360133824700) (lf 140747824168986) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3473683) (lf 120958090969136) (lf 1006706695)) (node (lf 811043) (lf 125355600674856) (lf 811043) (lf 811043)) (node (lf 141300197630113) (lf 12617932860) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 1071986463082397708) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3211601) (lf 1153051260133310532) (lf 14161207443)) (node (lf 163834346553390) (lf 8264898035527627112476) (lf 163834346553390) (lf 163834346553390)) (node (lf 14832738501) (lf 1112519964743286878) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696983726) (lf 8560280120191559106574) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278472) (lf 11275427880) (lf 8781695135152958406748) (lf 828750302635278472)) (node (lf 9002857885867424759956) (lf 1008916280176803898) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 1062952875279745032) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 1071986463619268628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939724) (lf 864793392365174842) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 12013649934) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 8559982881516640485388) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8117360113933724549152) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3326235) (lf 7305793462074738245692) (lf 13356032135)) (node (lf 1876101) (lf 13423296570) (lf 1876101) (lf 1876101)) (node (lf 11953940565910645915652) (lf 999907980940656710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835916005) (lf 8117261024846317568014) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108525670547) (lf 3318163) (lf 9445723866517553774662) (lf 117108525670547)) (node (lf 61026184060943) (lf 8412553052910864777244) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580942) (lf 630578719991365640) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 87970862596116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 15033524320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023615) (lf 1117019164847833190) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 129751499538440) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 8191147086930162090010) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606352326807) (lf 1008922874092453972) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123837) (lf 1112492472388780058) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474209) (lf 7231916387398939181068) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590881) (lf 891800692518862880) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138823) (lf 1157564759124410560) (lf 8781695102167609573408) (lf 1138823)) (node (lf 53330676293663) (lf 95667980976156) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 990879885126164512) (lf 12819325103) (lf 12819325103)) (node (lf 15638241507) (lf 8781532961585907662860) (lf 15638241507) (lf 15638241507))) (node (node (lf 900812294652502148) (lf 3408183) (lf 108864805060676) (lf 900812294652502148)) (node (lf 57727649128457) (lf 17047289982) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 15839158352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876643) (lf 8117414147233648443406) (lf 876643) (lf 876643))) (node (node (lf 14429659287) (lf 3506547) (lf 1153042459476590672) (lf 14429659287)) (node (lf 3288719401) (lf 9371909845535072895004) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 81372987424776) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131061) (lf 882786896194338836) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 109964250284060) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 999873890375589896) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 6493893502061884063756) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719085) (lf 10335420442) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 891809488611885104) (lf 4630683653)) (node (lf 106113677893785) (lf 116558836432926) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228420168508112928) (lf 16577331248) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029942616135) (lf 130851279847436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86871016292486) (lf 3178821) (lf 140750642741316) (lf 86871016292486)) (node (lf 15637881001) (lf 900805697581842456) (lf 15637881001) (lf 15637881001)) (node (lf 876635) (lf 15972884590) (lf 876635) (lf 876635)) (node (lf 8523735147) (lf 9530114062) (lf 8523735147) (lf 8523735147))) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 130856782774366) (lf 10330428900450345598984)) (node (lf 1466515) (lf 1026930677478359080) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 8191075019440519381000) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 15838904340) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638229) (lf 1008893187278503966) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 16577036300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 8559955859918876213260) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634616894) (lf 8781641055673546145818) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3326229) (lf 130853695766576) (lf 2617368583)) (node (lf 12148088995) (lf 139649252048936) (lf 12148088995) (lf 12148088995)) (node (lf 9445602264933595480224) (lf 1112510066856788028) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 6493920524759159963662) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29138736029715) (lf 3391829) (lf 999907975236288582) (lf 29138736029715)) (node (lf 1450125) (lf 7822203199355556839452) (lf 1450125) (lf 1450125)) (node (lf 14832738445) (lf 1071984266676387944) (lf 14832738445) (lf 14832738445)) (node (lf 8657952849) (lf 1062977064938569742) (lf 8657952849) (lf 8657952849))) (node (node (lf 32437673615379) (lf 12080734260) (lf 1062977070307278942) (lf 32437673615379)) (node (lf 319511) (lf 9150539925943575281722) (lf 319511) (lf 319511)) (node (lf 14832853203) (lf 107761266884616) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283625) (lf 7231844337501482516506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18144022454287) (lf 1116994971498381370) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126696718364) (lf 806241100255068180) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010329681) (lf 6493974566855176880140) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 7231970441589584003104) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188963496369373188) (lf 3326241) (lf 8781532987974186729532) (lf 1188963496369373188)) (node (lf 3154452519) (lf 136351925076026) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 1112516664597741638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 6936696425724523053070) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190661) (lf 3514795) (lf 9445732873716808532038) (lf 99516071190661)) (node (lf 7449468943) (lf 900825489059872796) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 8559919828922833928200) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 15436177510) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 9298276031209849946212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 127552476479496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 7305757414586021543962) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 98416626106394) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668512) (lf 8117360102938608271372) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889394241) (lf 990879885126402080) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p37999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253c08d928702a51cae3959293814a028c74781df1ee528463f28a108e571cac4a95283814a02849498dc7033e3dd21d9c33302ba0eca4e0c33307651cae395821709a60294051924d1316259c20d820b06f20c444ad86d30d8e417a4ddc0a5014626d61b483650415250e05280a325051cae10b894320c21fa4395924d13151cae3958952924f4a343f0889b101e26ec4e183cb0e860e3c38c8437117224a449387570cea19bc4da826d13814a36203840d1376226c4e349438fc21cac9468217014a02840518953249a08342d4898b0e8a1dc44a1840d0f7e252c49f8221071a25044a788b503ae0f1421b494393161dc43a280a5042e028c10685a90142046c1058365080a10840a98963250e1efc19983cb129e250c49c88a707664a4e0c281891bfd4a1e05280a30236082c202820d0b52262c94387450ee21efc45a9291928224fa395d28d085a085c05280a103ba102c94887e124e208640eb81d3078a037407d80fd12be25bc1c1872b068a48ac21b5291a51a085c300528da51a17c43fe9060a51b4a34947c9531d270294051928f1eee077c749528f814a028c0f081e51cd94a3610b80a50146493410685f120c21fa44c5528b8aae07a40b152898192058a943c0a50146046c07d820b12be108420d896322ee259a942c84f118324cc4605283883611841b4820aa503058c93fd197108149f693e80a8a3d31a248f4527d88e649ee42588b3118d49e600b802704a20fcc0825277884a0c441bc820aa4eb23344908850917722ec45e893ca4e7085c052802b0052005c00f80a3043e08342e58429041647744bb82271295087e4a9821f12ed49c64a9821b1295225e4948896a4df039c1a248a592822292936c425062137ae2cc8219929e08644a94d9d814a028c0508deb1b8a07a46ce526b814a0f9c906526992ce260c3f7898aa4cf0a2c32d52638832498a932c211068948963a583a72449498e143832b062149863a59224940328443f88a00a4bf1c2c3d949e9884e1b424f3c9e9100620044f34a059002281292ec1010b3d496e3a1871d231e1d6c472d25111c946ae15083612356220292cc1a91e31492e0d38dd29137108c92548339066226a1a2c3310689495e3a687770fad086610c896691bf24e446f5255814a028412183f103a126e6922813c81c7038c4dc525386720fcc1cb873906ad49464a08922a4870e4c3a19242a49f261c3fc8966910f2464443524d814a028c2e2820ca497029419d87830785492645c92479252249a502c7eb140904fe09f9245906224b2919c0a5067648ca921c2a70eb649064438919125548fe19c839706ad084644a8924841b08341ba8210a47b08ac421893310f53ba677481931e2d3d9e1d88f66a4771ce43d95239906622ea91bcfbb1c8a061480a52358c1618ea432c92910c948ce20b83ba922323ac48c8910a4631d2c399839d0ecd48be90d886090c72254431522d8c16196a915c8b7112b24e444a489d8f061f6a41ac835113a0d82914c8b9110b24a4442490b9282242a913c13b06c246ac43052258e5a1d9a911c70d06fd48863bb871493d327a44038a00906320c4434521f86761d343c18714941b283450887e913d1487648589411101486e4a088e4862f1ddc3ec4315862a0dcc18b52198382094290bc11902a9485608f8154a427096414b485d922a2172908c56302f1483e0f881ed02fa1ee619d83bd0e060dfa3dac7b90df61ed2906c33b0efa0f02905c751023e13fc2a152098e961cbc8ef520786760eea901c74b24054816204843d06c246ac45a51d98e964762231c74f051e183c32c41598df61c2c296415182b20da40a8445f88c60d9422f5203874e1cc43b552018382148c2cf51ff838a013405851fd902610743ed51fb874a0b2a8fcc1bd23ef028402480b0a3eb0e8411c815688a7114c222837e9187248446151f3873e0b2c8f8c37308b547be26f8049039602c28f6c3a30ed9461e0269186893b11ac24e51eb8e9647a61d3876c8a670e7c1d2824e8a5714ac37f8532a3cf1bec3858528a3cb047c0ab51e3867e04848c551e1874a0cfc08c918aa3bf0e9c3b551dd823604642e784d10065476e1d4876ca3b30ea43b551d7814603028eac2930c1619628e9c72f0ec9474609385cb0852150c38587daa39f028c05f80c10132025c0938425074a462a445c9311115473642391cb922a23ba8e4c1df238f018427780b6911f140438a482f905e223a8e2c6a309a9470e23a882d905a230a8e0c5650e2946fe3d58714911b24cc44651bd80c246ee17b80b8a327464c44651b98ad213528dbc05b010146d634e82f505a946ce3968768a3630b1c04c51af8a6e1bdc4738939123520b641688450155232649888c8a35b008c00d8098a357250444e51a9857202628d3c88b126221028d2c0610171468e1608098a34300f4055518d88521ddc8c6519f89720b528cec841233724c44265199828a0dfa8cbc93110d9465643791939266213a8c8c2ff05a923f647f88fca31f13e429b518d8e9a171440587daa3171d3c145837ea313108c3c183bea30f136c2415185874208fc0a951838816087c21e51818e9a1b348bfc2930cbd2d263318671169145f61458658a2f7198c3018614a2f3047c2a142b3858a0acc1bf517787060f1c21b51758c0619128b9c25d04d600ca3aac7430ea9) (ReplayFast.packedGroup 6 0x438c27890dea1fb139c27290fca5ab07042cf52d3825a041a804c5f520114b463ea85d0a59f1bf438487b6a59b1f2c36952cb8e5a1eda900c4d724014b2639b8714a58f1df41de52c588de1c52961c041016122b649988aca5830e8422c52bf8bb6160295ec14b06fd4aee25b9288a573051c04b4cf5853e33d295bc04b01614ad603391d6a5670eb416b48af922a22ba425c8b310954ac63e5855d09be072c2f8859f2562173243ec91510f923b649988eca56314742a252af8ba2174c2b292ad8ea21512955c55d0ba14aa62ae87cb0be2174294fc0a1253d4a9e23484db009a18c424152a5814a4a8e0689210a543028c94fc067017d4a66068856902f14a5e26f80a325270714058528f806a02aa946c4c5250f1d443a685cca5070dbc3888658a4fb193436847618ec21c5293bc035010149460c2894101924a02439c91510e540ae2f39138a0131f2c2e84e87808e026a3ccc7990f461c5273ec06d094a12726f5c051020d377e223845506fd303e26184c9142b0cfc19e8032941b44cc2f3900893db053404b49eb8c9a128c24e489391ee224a4e3c1fb0b9d271646e88f109ee12dc2bf49c3807a49f24dfc2c90296026a4ddc05109ae148c24049418076065c054493f8132025c1d28152924f07d40fc837e916b0a048ba489d80a612123f7c4cf0b9d1f6e09185428ed31d34211889c88071d343ed43d7874e0b2a1ddc7710e8a1f9436387bc86a70ce407d839b06ad087e052821986760eea071c21f0432134426480a1002e009c0c083d71d0e038c1a983490806041444d81490752377c4dd87690b4641843f7895286a70f5c1e2821f0432028c60783530fc2270c4de89c5251a10ec45a8941127e26fc49389c70e8a1dc43de86bb0d8e37aa4dfcc0f138627140c084d10992168c81589be93870d4c6078e870302087c10c84d1099202843f785a3049a377a3f7c2190142028c3f78e7d1bbe07a42f88fd88fdf028c2fa85f70fde064c74881e920c51fbe05080a31b3e07a47004353981e3a1c10f906106a6270c0ae87691136275c4f087f913bd1da650687ef13d61f8c4f6435381c60f5c0c08017004e1d2c3b483530e6204323f7c7ef0ff22852927c2f92409303e7438c0f0142415c0c98dfca05715e482b4eff80fe21364268931106d377e6ef81931fad303e0718181043e086426884c90b461694292902b0be617c42e28c0f1dfe4182815c4c909a206042d280e30a4a168c10f80a5014608342fb9061205608541bb84291dfd40ae830821f06fa1da481640e39d0e060410f821909a2132405080a32056377c5d88d9f1b6a063c6ff85a30b4a17cc2fb8e0120c207a4071902ca457029405191e986d20d9410a40e3814a028c398876906d20d941ce82150752038a816d24f1305270e4de89c50ff2270a815ce8703163c127e8c5f30b453bfe3b4926891a7234c2604e87814a3dca6fac8c111ad0f5e05283d71ee530b601e8943815621a627b8449909622cc46e43d7843202841eb8ddf03223f421ebc4c909a2060405084490b4a168c8f4821f002e009c05185f30bee41841eb8e87185a40b477f81e90a4a493c4a9898304761da41ce810487af087c05280a1014606445d78d9f1c020ec40f4886907ae27141dd89e090d302944de89d7077710841dd4449889206540c98df4889337fc0c8902a8883107422d43c38e961da210fc21f014a21a483089872456090c11e8943129e254c224844124a2258c19d889b0786262c38186fb0fc61da44c15251814a05747b9522b930e21a483087fb12ed47a60c5818d1be9038e0718990a3671d2c8f44f6d81562114040883b924220ea749c1e912a537ae18a89b68edb1d2c3b64869843e113c91984d3099202844c38963128637ac11a8869079e257c17782750d7121a64a9844f1286134405280a31eda3a1c43481e9130640b440885d09bd725dc4c384d10992168c4a7857907a240aa434c7190e86113c91989630ee61f8410c80a5014205744a7823f1296044c1ca8759124a24b449c88ff126e21a409d80dd03b215c41d88792928748cc4b180a5048608f44a7895307a205747b643f986220a4c367421f9faa086610f89871286086410b83f91bd6117a4a1d2930432085c74989431bd737ac10c8217101a1cac9474e93a50637ae10f89872526086410b88191287250c4a9472b89a2174494385cc868b494449f42198432085c1a2872b09a61b4c94b895a88171d2c8d94345814a028c93b42198e5608644b39061043e13441a28e930baa262c3f7875124e2260c94e8986868b271c4e287ef13861d2c94e927084331cac268929912ce49c43f0821f042e0294050928f12a608644c385f10816074c0eb83ed102a037407e80fb078a258c4c1896f12be0e3c38e917724560d12395c21f042e1cac92689871016085c6f58600a53b0ea48d9529781464a5a94cc5d1251d4a5e74782ff20bd4a1e05280a3083649ce093820a8e5749cc4b3421f8e5625dc10f9297250e4a744a55287a51e4a5c10f872b042e4a64943528f842e0294051820d251d4a7610b821d12a626ec94dc41b07ea116294cc3a1252a03f40a952978e561e2c941c4d10992253c2d19282a52b00ac0148017003e047c8ee52878e5625dc3c584d1099216744b7857520ad087e395821712ee259c3ff9273043e089c11289bb1296)) (q (ReplayFast.packedGroup 6 0x4a0231cc6250c721c529b8c56920114dbe28a8476a6db1f2c410536b828a0ac29a8c04f26a14da6023806d094a02629b3d1970aa6059c0078856a5d3154c974463f8c7e123a9b2c045057202529b1c0d102f14d8601a80a8a627051c989535f89ae01442918486a6bb0c2c8eb535b8aae247a9acc057016d4d5e0a0814906fd4b9e30f86490c214b5e18580c2a58f015c05c52a380e60312940c0d1020d49e63278296a41f02ac00080b8a3bb0bcc16b51cf8ba2470e3c18423077946ae0f4928b231f001c05b51778c9a1272158c2b105860dfa8bac073017d43f605c800905a9284626b929c937f00d48d54939814a483a49bc067239d24ce08e91dc9263060c9734929837e49e2490c03d2385247e01d9280923b010c4df491b8fea284245ac747116924663a391748c8f1d1c32346458e8e1912239c46508e511de232847688eb119423a45378e9214da483c749231d1d663a187588ebb1d0c3ae47578e861d5a3adc7430eb514e63a485388f7f1d143df47c18e8a1f023e1c7450f851ef63a287bc8917119c245449188ce1242247c467091d0d0e1988342868f0cc41a3448d88ce1232482c40722ed240e0d592a291ff0cec96348bda5ae138c87e48a9917a22a2435c8bd10d50d864948360916724a448248919166224243bc8b310ed217e459885e90ab22cc42a44c192661302009c9330025238e47f88e291ef246448348f39272246a468c939126d233e49c8902914f24e445348b191ee22c2415c9211055233649088cc90af24c442b48279262209a450c93111e51bde48f86f6913f247437b44c191a2130242bc8cf09810d8645083609053227c1b040cd90ae0332009c829002520ae4158012904f209c0095355814a028c106534d835a02c42628178a34b13bc8d2529d808e120a941c74b25390eee20a83baa4cf1d3c93347db8a0e1f6a18bc74d062d2276234889ca45b1d3c91651fd8e9a47f2908c0a5242147463a691d0a3b71d2c8ed51d38e96474a8f6c74b23d9477e3a591dea3ab1d3c8ea417b814a05ea0bbc0a502ed05f6052817c82ff02940bf44a188d6128224cc46b0931031605180c48faf1d343eb43c186760f023efc74d0fbd1f663a687d882f302940bc450b88da142a3b5c74b0ed51d9e3a587668ecb1d2c3b2448188d212023eec74d0fb9036e19f80da86af0ce41ab465b8e9e196a8bfc74f22fd197e3a7865e8caf1d3c32b517d8e9e45f232cc74f0cb119763a7865c893f11ac24f449b88d6126a308c46f0c2111fe234847e890f11a4243448588d21212241c469090502fe05180be8163028405851798ea245e22a0c7510a8115263a885488a871d442a145478ea2151a904c46926991c1e3839282937711a44dd46858d0a48228f7c0a123dd461e2349186a6a714342cf52818316032494080aea6a30dfc0a4834b02094d3e4608838a69b014c26b85210c72121a996c56126594a8e05192a2a6970c0c90940bd814607bc908824d004203542218451017a18b6181837e8c3b18743168714a693135c9a3c4690966120a9a2c55d0be6271a9a1c30b0da14cde0a39336a68301842338839109e232c03f8081016e02e42468115082609fc8d5533f9072213c03f80b7025a0774124533b80d24cea99ec44306120cba99dc06b06fd4cde99b8106a527028426f9292a35749dc03f839123554ce63c5854b0b394cde0108094a43b487415052c38142137c0e292c2907f22cc41f51ff89ae02848ff533591ae210c054409f858e027604e8015013d4cce02d9276a6630afc1bf40c1814601c418680c0a65f07fc1bf532d8abe1c5296bd2d709d613b4892532ba5be1b3a993cf61264e436a97ec2c906fd3d8627190ec9bcb37940ce92fc9bcb37940c88f60a65320bc43a48a386c222f445152cb90424b2c411486f926621ba993c4e322214c96992819503423d82992cfff030e3e82991c39f08b14c86256868ea63f4c7c6f08dc90312383a98fd31f030a067c7c1531f9fc6064c7ae531d9072210e499884298bb317462f837ea63711b426a530388d2014c2415299806a4c0a8c4c435212539768c48195034e39728c4ce65031a39da7dcc0a52531245619d918891df23bc48a88c49bab3ee472181951ba93ee60c881a91f714a8e0f792a2a6331e0420153178c2609ea98ac0672627010c04a53118f9a0c3c369530d88364c3410952b787423d9697a814e877f0cec21083be9ba7028495b4dc59b8a06740c381a11ba537167b281a9032a37127b2cde903223d922a2c7510dfe1512987c33b077d4c361b48458a4e71094939490f9252243a985c24d04920e8422d511b8352446a984c167001a0b62983c2bd02960252982c763103d4c0e14f91b69237246c37b5301809206cc068810ca5ff0ec47d552fd830e373a97dc2f103ba030a97cc11b127d4bde47688d6a5df135c9774859907202164998858810702140008082a5eb0dd422c52ef88d24bbc2ce52f38a42146c96f51f5823647d2978c3ad07b54bbe290851b25c14bb6410881d07461162975c0ed10b7248442d52e98192059a47dd24711f521b64368931117d23a649488e8877b0cec1de52e782664aec11492e590da24c443c52e387520dfa7e8c55d1fa121fe459887ea5c3135496fc6ab0d521c5296ec1fb2011030e05180c2a5b710bc11652d984f60d2c1bf52d7a1fa) (q (ReplayFast.packedGroup 6 0x54bc2249508aa5f00d4a96c19f0151541ea8384f6a73b4e7441b552b835607cc9b155298e961a32a93c63126bd50b6a1688d6aa4b18a49af482b90562112a91c1fb017d5486a899028aa3f07ec126551d8f4a17dc2d184cf0d71546e38786acaa330bc406155178d4e1a9429095158a361c52a89c2e1211d54462f381df2a1f13a4a8584f6aa1b215446e550b91aa466c9ac55098bce13daa83c83f11b954163e585d2a9e753cc24754fd89c653f2a81c05b265f00d499755018f4a16729a4c637269153ee2718035285a53eaa7fc8cd11b153ee02d8839119653ea2c2d2f70b0953f602d80a910822114464883b29f7123c3359332a9f3154c26054f783f64b5aa7ac03b015553ce33391b6a9e317c42d154ef88d64b82a76c65106fd53ae1cd8152a9d3008404d54e78ad2084aa72c8c108e5538e35186d2a9c321544695285807213bc9ac928508e93ee61018fb8a9bf0af4156917329bb033c1bf54db877a1e1426a530f8efa4c3aa6cc12d02155076276941ca9af18b4a6ac207017d534e2b385652959534601c847329a201faa67c5510a9e00e4246807f022a533aa68c50d25a5533e2398475091a123c2898603235d510e2549442a99b1a8ca65c7cb0d9d532625989baa98f082494f54c58b7214d424d54c382fa51640bc54c1858209ea49bc06d093a24dc24d51bb89ea46eaa5fc4df037202c2a5ec3890ead52ee17f91a4a9730de418954b5a96a03aaa5bc5a30b3e1cdc3bc8714a96b001c03f54b381924fe2211c78308461f62a58c42102f94f6601f93d8a95f13fc29654ad8c4218cc38a53e990de4fa297cd2f9012d52ae0ef9358a95318c413d54a580ce18b415894a4a94f0dfca52c14b26294bf60938546856b0ad497e54a38aae52862788856a92b019ca4a94988c5b02fc31691d6a93f0e6c1ab549d8ada107c1de549b8a3a50aaa4cc06726c9525e103820906fd525605f91d70296050c316c4250c59524e02280672351524628392aca77317749dc548f85e2475aa46c1b7291703440be548989aa05f43c283bca90f20e44219360a90b0774062548381a6520629d850aa8ff099c01953f983c2155c0b1532f832e4fe4a2748e3891e124427585368def01bc038837e8c7f014c262856d0ad618e4243455b89da18fa100c201265d15662ac855b0a32238c37b547da8561352a3dc4f90c061464473c61511ee238246fc4f90a6e146446f88e6a8f3470c2ea547782964ceaa3ac02304f551ce2ea85cf28e31f2c300546f88d64712a36c87d10a551ae0228096a8d3050c1bf546780ee0dfaa31c4f328c5519606480eaa8c7079405b546180c213bc0ef818528bf02dc8ce80a8a8bb1a8c8dcc0a52371516e2d2817d28b3108447f54578c6e4d7aa2ac39b02ad514e02b807ea8a350c4054544f826601faa26c04101614dbe93d936ea89702a4a24c85d108d511e3d2840aa8271ccca09544583d2247aa21c4d90c524a72a20d42f23494eae02293aaa87f13cc0f480baa87b0294068810504be00caa1dc1050e7e041a1dfc77d077d50e60fd92a0a86f030449392a0a86b17dc2d15433815650c693d8474a85f213ca16c843015550ae35386a50e2950a63c5854b0b05509e064818b2515509624782f10c7a1b42a11c69d251e212c46951bf89ba13542d186a7237d508699687150d4e1352a0fc0a3281b1a8c315940ca83b1a74260541b88d2136426a54198cb21c3c2a1540f89b2503aa0bc6a324f9505612d864b0c21504e1ce83c2a823034c285540f8c6e4c0a087c48f24ea4692084c10f00320422a06d2e727f94c76947931d24ed502e3cd8714a81307bc06254078ad61c52a02d2d7061603040fc81f5124e0acc228832ea807016c01a8841108a232441d88c3091e4ccc23a84732803180c14086450e4e4ffe48688cf0c294ff626e86b926371eac3cd932d26361c529fdc1ef116d4fde20f88fea5334fdc94c528983164a22964c50125914fe698e80a8a7ef4c7494753f5834a14544e153f390d624229f8c845107601fa9f7c84127db466c9e353eb8d721e6c9738714a7d323d42dc53e7a33a46929f2c2b101294f8e3cf8714a7c313749efc7a50d7143f64248841105e466c87e53dd89b2129431b929ca7b7469c8da53d98a2a11ca9ebd3c727ab213c9e9c84301594b263bd92c8a7a31e2c35c53cf908202ba9e6c0530c6e121a3efc82510461ddc3ef53cb88461e0c3ef53c98c16196244fc61511ee227a9e3c2f32349467e8cf92c6a78b20243d953c389ea0bfc96353c1924e02fc061806f060e0dfa9dfc0bf00de0dfa9dec4ff0a854e2627a9388a777154c0b353b98a9a15fa8ccc14d23314ede29f812aa76b231c9d9c84b01514ec605a8160a75f1cdc3d953ad919220da9d5c2c101294ea680487cb270d4e9e3e585cca74b03240c78162a7471e1c1df53a186fe4e7e090812500654e768cd80b6a73707c40be83bd11fe1c2c9ccc6fb0a5e16929cbc021012d4e563268498a72701b40195391899e40229c7d20b09354d3e9a78474a71b4cec04a538b89b60134058538980ae46ea9c3c4cf0d9d4b9e12d92e6a70b0084011933b069609ec23e810aa70719c404048b783564d8a453c439114e22da9c0c84101594dfe18383bca6fb0964019537b8aa605929bcc51f0e294dde22b832ea6eb069401d80aea6e7014424352818356) (ReplayFast.packedGroup 6 0x15dc2bc89fc934326842ba89aead4f11ac2369616ad4b25e44bb8032ad47202420556a1874620442204f65874208fc7b2569f83de4d3497cc021017d049621280970132049497c814b050e0dfab4ec5350b995a6e39891d8ad331f3c0fe85d0ad2f49d42ad53ada75a16e2b4ac85511f14ca62a983b12cde4ca40755693874a0dfab48c3f508bd5a3e9e3903aad1b07bc94f568b833e02b2b44c2af0ca2484a3d6c7ad0e29032e065811302c558060398032926306340ef842f026624c2ab9c4f32c0151b638a92df08de556a498c931045251b49ac53398aa60ec4b37800d25f512f62f58b0087bb10c425e40eb8d3a55ca042c0c9010a21bc45680eb02ce0f742869338ad0f1e5c38a568580da0262b41c0610ab54d9e1d8869d26cd5a0697b8580acff1334019567d8616559a0f1c05d03c602dab3dc0d1116e15ac9089679a87614a408356778046118c24e567580da1272b39c60b0cad4eb647c8855016d46de02d91b7275a156a25ec78d07b912ee25d800f097a59bc1d888752ce320bc16c566f876206540b3566d81aa07b40bc566b83424b6ab34c1b51f71599e0678143021559960c98162acc70bcc05c56618c6a188c38a565f846e45d2111c4e3044559760238484acb70ccc20788a2a9e700e446b88d511b22304464883b29e611d2acdc4ef2b35596631a86232659595e34d889ea84b01848cd88c9284a02e2b2ac5530312058ab29c19d015d4bee8cb888b02ca4bec1695651807211caad9c03d08e553162a688a123361774a3181e500aa5312acdc8c923360184acd80b70a6a56cab27c05b091d59363108633265a16729a9c18126a5592e0938542a7671604478d3b311e1592606c850aac8f1cdc296564583f645d2a80c55d0be25402ad6d5ad01594c0e2519302ac87045c483564187121d62a33c07528cd58fe26d8480aa8706e4aa1563d874a053ab1dd1ab108158e6968865eac6f068c0cb8fe8ac6b015c2748841108a466c41d80b9016e0204af48113082609fc1c8922695d72bd458083c715d558ce0268486ac63015c2749507aa0e01fab17c4e32b1558b61d88fb2ac5700b400d810aac5349043ad562789f21462aa4d549068d58961de817cac47236c27b486990d202a2b10c46b09a9587e02b84e926b22134af4561d830a561ab0dc073093558661d0845cac2f047c956561586ea0d940ab5613802a51d2b08c211068d583e26b8486ac1b013c085960b805a09eab04c5e109ed581e277959aac0b285c51080e71451580e27484f6ac0307a49ac55ff834602a2afec7ab0f42452aafdc1cd021157e638e875896ef18e45a1c053090d2d065bb8b430cd22d029cec057273a0202afbc64d0da20c4403995f58a861282af9c5af11bd57c608d8214abdf00e49a795e8abdb047408c8032abd707042918051021957a601c807eabcf13a405c4eff89d2015c77f80b8abcb19d452b55e3838e1ea42d051aba32e466c27991aaabc321cc46d55df8c364cb2a28c03d28a157760918032abb709ec37e8356abb321cc42380aea4530484019431d88120c7413f9228a40b0c7413f9204abaf13a405d4b5987b20f345ac55d5807e11caae9c4cf2ba3131435c54bd8e3e52f2ae7c833127957369238916ab97229449a4b778cea19ac5bb55c9807a20b423955c7899e57163a7874d0d9d570e02b8080ab8301d424e55bf809e0412adec4650346270aaddc18d210d4a2ea1f9195251553760278109020e0ce4a6e55b9a676026a59fcb3f0ce219d45ba4b3f968619bc59f55b7a1fa02b2adac203254156ce0ee85ceab63064c2a98162ab5f06949ba95ada39a15faad5d50911ae23049ec55a980da126aad3c54d09ca1302ad2c8451086230c46b847309ee14342eb85a08b4f018424745a18b4213142d355a3884a0c4aad0c5d704550496092811b012d567e01e952cab3b06c4908559b80c21232accc56903e6173aacbd2e901da0f3c2c153a58aa64e92acac14908a20942ac9c47311df23bc2bf559183de02faac7c1ef2541563627091f6a7374e6c0bc558b80b61232ac4c1932b0f00f40545229871648a2ac2c29924ed218e1a388630279560e34491deab031c6c3aa557f852619628fec7770b8247f2abec56902f50a360198a15051a0dfa914c2a7245210f23bcc7790ef61352abdc3a902ad55e620a87bcaaef199448c5575861e07e4061557385ea0b5aab8c4a700da45daab7c46909ae1352ab6c4df038a167aab5c823104255a639691de92431194490556780e6475aab2c7710f79491638e813b248a1d62ab1c7e9081a10e21ffc3ff06a5558639c8352aabf1fe41c78759249210e2aaec77708054afe2a692bea9c307a42ab94e1016d556e2ae84d4a693014c9a45559800202a2aabc7cb0da94cd60cf93352a1146768ce94baaaab0cdc00955538bca23a63768917121e23a4aa8c6450dea14daaa7c25704aa220aaa6c83b29a1533e02d854d299d552e1a182a12a93221c44c54b1a9624d8a441c2a111061852111c05b265e00e423288391196235c03f848d09ee04c42f082230152270c42288df11861c9c23a554783f6093aaa2c7cb10454fce9f98614817b06c405e55438ac6167aaa0d17b1107233c441553f899e167aa9ec757249210daa9dc5f1274d513e01b944eaa73149c9bc55378ad254d60d99362aa6707741de817eaa63)))) (q (q (ReplayFast.packedGroup 6 0x261caaf83e5101e258c4c584072ac622e4432805d027604549d642218142029403e8dd1014636940778de70312077c71b8f8f26aa26f41108990a4ab028403e80a51ba2390492783ef1c19493e0c381951bce17dc71b49df8142029403e8dd10fc2504c816944b07de38341d889df0fea2782924c0a1014a01f46e884d10992168c71b818f032a5ab46dd52058aa6599493f80aca33f265433a89aa9f1f134426487a929e13cb63d485a2940b1dd43df4a01940a280277bd24908793a4e01a8057290e0202501c7750b621efa1b0c67128a1017e3998a0280bb017402f836088bb106c22e4cc39082466c424882f233d27f64fe82d90d3a4522601c39d06ad280e1ce876a93fb0294b16908e923713bca1248af8b26041a453c3fd0b49087e457884680fb01f407780a312362f545ec88a71d3a0ec44b18269043e255a453c8a71e59032e08980cb096e02da48dc8a7129e01f40778017003e0fec134809512ae1d1462a8c591aa600d402b80af1082466c10f896313fa466c4a482cd104e057c48d80b693fb4b1c48dc4e9210d087e4a58391014a226c919926b043e481c20f898b12ce261c938895312b61fa408992048e8b03bc26880a50762258c44d923324d6087c903841f1316259c4c3927112a6256c3a289fd0fd207a417f8cbb182e330c8048cac80fb02946018c01014639d445380ef0052005c00f80271296253c1fd8f8100fa15c448d896713fa261c39c85992d4a089c7b181c1049e0d5c9158399073a09d42d48957130625ec33988010bda23ecac049fd92960e3405283cb12c6226c10f9207083e262c938895312b61fa408982f3249d246e03e80a5114e253c1fd8f81068210b44b9896f015a212442388b110fa246c1ef49738e7e040c91f491b8f160e5c2168571129e03bc4a580a3014a39d426884c90a1a1c8c2ce85d724aa090c06e8f63045a044c0f28faf11be17c44b98fb70b82246c39983c280fb229c05680a5114e253c1fd80a103ae085c0ec810301ba03bc4a58c031802028c73a84c9002e007c1348275012a255c2438d2f00fa3e3cb1a8f9e914f03bc0528017004e06045018ef713fa3eb40d281a91dda3e04a1d834912960ff41f783e5130e557c4b3896307860e3420387730fc2229c4e049fd9406064c4fe81911d253bde0c2819f1f59280e0528a032ac20fbc0528a03252a3bdc077894b12ce0884ad05561a52a3e040c28fe0a52b06440ce8f629407280c77b85230e7e14340c080ef014a028cab08251048e164c2f985f7252a47a41e181912d55557e4b3898713061c641f2955f080e258ab55d02d06a2424aab0ca031dee0604ab0892981de0e5c26884c90b4624a4124841b0e7e0284b55845b2d671e9417756ab89a600a400b801f004e115c170832907861ec43bb898b0da6260cb52895b0d8e1fb48a65561a896280c77b85230a1a08f4b599294a8970f849195295814a57247c74ef794061cfc0778ef707de48fa77bc0a51dee06040518251048e164c2f985f723d20f0c94a818b205a3eda94ad02d1e85280e0c080ef09a213240528017004e041c2d2873924a6280c77bd295030a062c77b52959dda065c7b14a038302132426885a50b3e009c00b8107014a028c12385f30bee46348f483c31406062c9348fb6940749a47a149f79342280c2bd89f681df512c94a80a1014a374407780fb0202134426495611c1a0ec40ca89631c6e49ac2d2544b81de03eca2596ab129d5ac644282a0a897512c077812d014a028c73a8f63028e5abc69756ab83225aac0c98191289603bc07d810109a21324b58859f0b4a49ac1a88fe104765ace4b1815d12a55ac60969007028e35ecb57c03527e3015c9f880aaad5703bc05196aaa8974a5407780a50142512cb578dd0a89703bc94a80a5030a0674a2556af830e5ab61a88e0cad570d4474e55a186a23f82ab0c35101dd512e1a88f80a52b03bc07d894e9d270d4484449fd8316064c79c4933814a02840e8824113fa0762077c39b014a02840778dd112660d5c70686fb07620f044b149339266028405280ef1ba236ec1a0812d2ac213442648f2d0302063c71b92951fa2168c71c823b1d254a5605080ef1b7602946e88f2d031e38dc3d78e3c9e5b0fec4a74933814202940778dd1068204b4ab0839b02a6379c08d81df12a503be1a0812d2ac20e6c26880a512663bb47cf803b09d23cb40548841108a211c8cd885b10fa03a407780072cc602dc05c8f7303ba0bfc7da944b02a63d8c08f94631f5e4a542ea85d70f9608c47db84331f020b947d9544b8a1a02946028eed07360ce426884c905ba0d5c37f86fb0e722ddc7c785151f5a1694120859c9e5b02940c08197034a068c7b18fad1f023cb412285f712ce3edc1fe87fd130d3cb626884c92b4124ce1a0812d28963cb449955a187fa168a796c1911e2a0bac79f4933815a0d04096944b12665aac782493387360d040969561289624cc42091ab1e76466c424882f1e5e13a426893c705e6598c79680bb258e00240ee8d1f236a3d04ab890091e7a1b9c7a14933908246ac79d884710fa04b40158029002e054c77b811f1266077cad056ab868204b4a2596a985c23cfaab0c0a50142028c7318da51cea512e01d80c90316512c0745249a4921d624fec0fb09a213241cd81c706ae558439f859c935f063c6e849a19342) (q (ReplayFast.packedGroup 6 0x216c074812d28d530065c08ca70f5e2e0460b8197234e14346004c3997ce2e049758c38a777158c0d885a29803329c60084dd2d5930e66568c38a5d7329c60081b125d6068c51352eb85ca31528d3c03d066e0cc49759586995b00f4b6291a70155314e20c8318982b1bfc1e14bfd8f5e5ab25f1c2c101392e7e2a685b8972b1b1c2dd4b91808653640d581472cf607c40f692b904252e2608f853d2cf12e16021809697032e045c2819f032606945c48b912b661434b674b9191862364b048be71802305ca6c8cac97132e045c2819f0352064c0d28181182a2f8c5fe8c53028e010c068835102092e160c981a5030200f42328337066a2e144138837117e2354ad985772c062f8c5fe8b9101a2013ca684b8580ae2e525c0c4652da220acac396c300ae21044218b911702465c46b84e92c1254249dd8b9f171253645c256d1ada2567c42188d726fa322ab68c4651386561cb61850d1082465c9dd96cf98022f9c60b96cd8086051c94053bb866e0ccc9dd482b866e0cd401e882b2b0d27a64f486cead97182c33d917cad9317cc2cf56c3807a0cdc19893750a2a5b0a9b7c03d26de4dd2b63c63111395b16199833505e60b4ab61c1a525d74bac4225353ab664d4cac356c188ca270ab5fc5e70afd5af609980e8a54b06dc95256bb894a4a72a24d44901d15ae61998331033a10bc1ed56b780b657a2b5ac4e32c9d5ab62b181bb0b490ed60d783b503e205da9b5d6ad012e4dac04c56ad80d601a48cc82b101395aae35186d0a573010c95c5697828e4d928dec06109de5a5c8de51a9808a46a28d8c047095246c295dc043266d060e0c192baabc35684af094b2accb14ac514564185e24b1a99fc057267d58b60798032ac47162426a560989ca176427b55eb8a1a5722ad0c4e52c11558e02b9462aac315342c0555f836e5342aa1c4d5258b11b496254b583ba02faa2dc4df039603442b1945b2a6952ce0c194b290bf12dc27b483f8bce00e428a81330336271441f885f296954f60d98fb8a8cb060ca32552b8e621d92970c4690a36161c970550b88ce15342758856a6ff15b4061937f24a94d1e0289346a9b315a4a9554878c7a593aa25c57f09ca472cb1153cd89b24f32a12c047094a12029fbc4e92a1654229f2c8bf118e466c41f80b9063e02029d1c4df2a8505d60ba93a2a7634f6409d53ad83ca13cc2ee854d27594e060bd817f01a2076a9bec4e92a114c7e28695b2a52b019c9ae527184725862935c3eb27ed08464458211297949560688176a49f11ac03b937ca49b06940d18d549fcb047c0a94f67814a3d9a7aecf5d03d23f923c9c7730f25492639087730f213e3e05280a11cd7371498f4cbd8b5e590a501c73f0202527a499c0fb126527f614186c512311cae268872b047217424f0c71b0ce6277e1c987568ebb0e4c33a875c93af104450143f989a6028c1fc831493a3049c10a49bd822a04ea4dbc93b248e1d624c8c40b0d712526191892990064182489c38b0cea1c7c401953c915f107c18848a38e62560a44dc7190cea1d5a21cc38f0e320f2c3b9843911761e42445c71f0685219640b83a308151d1607d81528c8f03ec0e843fd814a028c73f83b11cd50e3605280a31cd2062c73d42cd8e3e59020f3c41f0da5057e0148017282647ac13d40cb814238fc0528fb501960614807818b1e82009c0c0801700ba04140a38d83032644e4af590bd01463b4c01e8cbf197602acb1a9112819702947da80a31da6028471f80cb0002001c0578841232e45240f382e521220ec49d8807c8197028471f80cb000a4e0444581e705ba0b844fe40cb8196360c1c685d7014a3ed466080a31da6028471f8cbd015e21048cd91ab227e079c323815f201e077c1fe80b682bf005c00f894f02be254c11981f703fa4f920afc94909a207742e8889b12c6057c16688268c8f028c76980b907fb13a488941e781463b4c82f831505e6256a065c0a51f6a028c76980a11c7e00d40578841235644fc422883b232e466c02b838d0bae32fc65d84d12b36020403f90ef0722032c4b591130bae134427480b7017207740f382f90b9e228c249891312fe19ac323438d814a3ed40518ed307fa403c0ef80a11c7e25dc4a7895326aa49344c580ad071a211c89c887d0b3217c411689870fd245321c6c0a11c7e02947da855307fa403cb4595ad108e143443e838c87fb0ff44bb894f046e254a1fec029002e007c01396a501463b4c0528fb503d244fc0508e3f00ba005c01385f32272154c4af894f0482252cad6850d01ce042c7a0438d814a3ed40518ed3014238fc02e8017004e077c928822b29b23d02077c0ef13ad08860f489b681df27441ea89e080fb222c8cb82d705a612fc006816680bb01741e280a1014a01f46e880a30e8a369202ec05d014201f41fd8e0c80bb253c05080a500fa37440778017004e0174110838d07e6494c7068107030e06546f389291c6d0e36110805d0142029403e8dd101de0e340c382511bcd088602e807d0142088402e80a1014a01f46e880ef002e009c0c681951b7622bc71b438d814201f4110c3fd1c19017692480a1014a01f46e880ef13be39049278e0d24aa08842fb8e37031e252c050807d014a37444ef8e410bea38e42fb8e370aa6085c4b380a1014601f46d280a51ba207a47068e4117722ef41c684f30bae) (ReplayFast.packedGroup 6 0x452ab8ec2e90266513c04180550646423c0cc94b504515c6e89e96531f6553c62ae94f0ae331f443c440e181c2209a032c48d091601949ff548b8366522a9ffc60327fe1912486c8f3121a22d2b8bd44f1b75049665c8124ae07052cb81571584b209ea092c125222152e61ba94b8ae271f2c2f88822ae230f54108570b812e4eac25556fb81aa00cab7bc0672755551619c833d04f508be27184e52089073e2f39062824b403482e96fb1c7a5c2c16096fb1c7a049494f8067008202540ee812d039e21f446d96f6839f073cb7985fb045e0c8c52a4125824a4172672d509226d0496b858125149b1b8c8a4470d89ce138c88241cf89be51340c081cf2e210496a6a94c7024a32d415a41258182049494f81dd29aa531c330804100ce0254375870d1ec22932386c37f02a60ce419e87010e1a33948f7827b05d21edc3e5868308b2207a526c6eb025a0e6c1d483a12a8a13dc46e887f045e0c8c2178a5b04222932aa2c5d72a8a452ab88c229085e423ab87d3d9226d5c36a6a9706ae1711c425581258082019c051812512da2852b84c0430286033c0835707857a0ab41bf56f9836a05f2983d6ed260e5be2b82c11b06fd5c0e1a595beae03050c067812aadd70784b7556ff83324b6a100c20125495bee71e96fb20b95bf637186e922d5060e0c18fb2adf711aca3f8125094e5bd2b7cd371041d5bdead0913cadeb1ba48a156f38bc22832a76c4a7123a53b424e56f1883e0c4ab76c04500ce081cb765307808a019c9838200addf1b8c71f55fb86a257eab76d30706fd5bae0c392daadd30824a2dc30f25454be610192f902fd4c062a996e8914f4c040d984df0ac6229ca2d56e9831215fab73c11b01aa4842b72c30f0412031221ac4350bc608b2998c2af26615b8e06a817eadc3158c2d256df8c9e484a2dcc1e10aae16e29dcc19b27715b7606881b3020d5b6e06881b52b7d4ee628a93b8adb3158c0bd54458ad25112b6bd4b709a9568e8ba95a32acd04960338041253e049495a56d583664952a46c56329195b4e2f4843304593bd60ce81a31de951fe0518067008a285213cc27928fd2ac6558866915655b460ce81a91ffd5b3e0ed944503ad5b1601e819311e25b12a6ac06f29a95b162a981930b015b0e3a6875103f61752a52c46b095e25b29e0d3c106f24266038862c9fc701cc8ba81f50c593efe3a7875100e612827c4c1ef02f53be677c819103523efa77ccf8903264262779cef9035206947794ef99fc6068c77c48ef8a2a23bc9ec539989fe14a268ac19103463452481c1ef1206158c0d8921102f6008406c901b077a23fc9cc527b815e49ec2394c01807a06441d88c01015d406e18381f9018934ce2a9854d1a6521b69ec886d274935be27384e31add32a6654851517d13bee0a393148e0f17642f2901a858740540d28efa81230244ab38307060645d423580670146010c9b89315142a052ca52943d05631d3c2504091aace0c1c8ba929500ce0b1c16182b10122127424d8707024e462a158c2c3058e559c183830322ea11ac94a80670146285449b943d09421d3c23182b0ad7312ac04c542189ba5082b4ccd830dbe3612b3dc4dd0d72133c2ce567989da562ab38c4e329e7016ca79566f8616599e35192ccaca71394b1fc55710ad58ce0968299010552862a6869d294157fe02d855a9f47154c2a68fa2a9af019ca6b55e38aae07840b2485f90be1602abdc33f067605f2a94c121023656faa47c5e10bd6454a5eac0bf03fe18b205ac0b517aa00f42328335066e02ac420882700aa21244178333291e0b4a1edc203017d087e057821f07b554760d881ef25f24842a85c2bd012953f606881b5009e0d4408654078ada501aa70c1f1249e4d42a68c4b5093952160fd80c2a88b03440bf53bf924e4efaa1ec751024e0dfa9fac74f2a514ede4209197290a0582914c4dd0f5e071c7e842b180ce028c158809124514dc60a19314a6cf17e412652ebaa1623526fac4751bea58225c4c12317114ba60d5967a90c706549b34387870e218a973c4f329c149c6027943c92270c8c489520f89d2483a902c193240910e63fc8438a48b138ca8451a78aae51128d1c4dd2a39332601a94fc99770e54922421187120842656c5532cdd27de0c089f682bf474c0af4ca78bea5a6244dc7f5113512ee00884ba992700fcaff4c75806a594a620c075276d30e623293f4819b0cdc0664c1f883649c24fec66313f92816021966691170e2444545a789de169a208c4111409305e2fb95e29823047cabd4c0783e64dc25fac18f25d122d633388b492e7082421380c487e30fc44b94be7902a4a0a5cdc04d2c7d2e0626d963287ff1ce41ff47db8d524b9a198c7510fb502d617580b485b72aec54787f9157902d665682e106622f9c5c084dd016a00f45fa80a50ac651bc16d4b91808a468a5c0ccad18610cc61708c55016a2e0401e8465066e0cd46038c410156212442088b1104e5ae402a806100ae307c63a8b9b0662129c66486e919250cc623880b317220cc2600c8490d3a59c25f3c03d08ca0cdc19a8061104e210405542db815632ec424869d105e059e199833505b102d605a819118a902d6232833706660cd4415958710922104417919702c2059c05a84bf05b50cc65f38c3918020cc40cb81a318210cc65f3806d007a0cdc1989587108a))) (q (ReplayFast.packedGroup 6 0x2324ac5576f835206447d0535183564d42bb6d17503ea5582b85d70b09560514ab0576b8c9a4e54ae086cf13d2150c3858402aed30aec0229684885707c421557678042126abb2d4670a7e1282bb1c1a32129496692c8f46aec31d3436a575f8a9a15f200dc02d003604327a6c1a303523d329a8c0d126a14cde0e09336813f051c04f54e18ac659b40e0804f014a158c45b80d129c150ce3099432aebb194434651a980da46a2badc74b0e9a208abacca1523315d5e04e806d09550c0627a8057108221148cd883b016e02e4180807eaeab094408d824ca79f442c28a8f2ea2ef19348bb95c1279e0acaba9c4f505fe43f687e80aaaea3501c0bf574f91fe470c4105685894e5a1290cc14724315d36272974b8bb230b2a72c50d29c945de32691770d26570403b876306fe4f3e18487cd0da90c060898413060226fa03ec3b1032201f49e75353908623049a94435830a078421a527b807a16742d1850d030249eab6dc3512db55cae0db96e0ad3b062c054406580ca41720e5c03d08ea56cc30981ca80cb0194888556180ce5c9c022943908d63efca3f972aa807133c28592dea64f1774ab0408583f64ea2032d6f500ca021452686eb0d76198401e847108ca32d465c914b040e3604b4e913d09ca02ac42088451086500c46188d721da56ccb0480730c9a143489b9327182e0cc4847972f1f665c6c0c886970da20bc4b98c3b100f95a7635d866103f65cc460393a9226e3ecc326958921da138ca01420780ce5c9ca1b4065adea021401e80ab2b92211446184750e4e184c055884311ae1b8c42088c90cc2403465c91492b4244f43758065040e138c67240658aba452465c86130dd6452c10387cb0be2138cb4e8064ae9306dc7dc5747832206147f445598aa61562b6cc1b12db1229e06788a6ae8b105c1f1c3e311fd5d0e0e085a0abb306c42b18f8881c3038403f51b7853e46da9fcc1852bb24fe2ba0c46f04b600cab9fc33902151a6e0e885a08aab1a6c2aa8856a7f306149fc5657868a1ef234cc6992cad5cf61cb837eae7713948b257398c262482b4fc6e922d95646039849d27e7559c14995a2a7635644b4f4085810a444299cc0d30a514b462f9855d25a13d861d880ea97df07ec062486d8d9a1a32042c0851c7a21b482e804b149a2fbc27285a92d3e01ec10b84712aea030499c85d92c12235c9d88cb519723ecc47688c121da5cd4b288073264e3cfc2868f60a6734a5c89b4f61866206f49f94bef949a4a5c89b913d2c8a3d84a91805529aa59140fd80c10d7643b448386eb09ee175c99c8bee9977044c65d57378a6a07745cf5591802a5642b9ac5530a2a063c2bf4bef807220dc45f807f27b204b41278249037a2fcc5f78ddf1eb14ce60fd969f232e2324ac585350b9e174c26287cb01623f340c081c32672424ab99c34b021121b6042886d1c79312e95685d490db21b4526905c90db21b4060957508e235346268c4b2e655a368cc82b5012921b66c080c12aea11c4033804125864a7cb4681dd10da1bacb859199047608e43a5874d1046339ab99d1992e1533363a8874d0ba5302e134810890db302c6668c0f10da47e45f741f9893a45d432881f903ea0ad48cc809cae6307ec9545671a4a609ea9f9d357020d1d861bf93310ec21a3243dc05b10f54ec601c88d7118211d4b28872711b220ec46a88c900b659c4ac5848f2d6e020408a8603053a4fcc9d8487b80720204ac5848f2d6e045443d4317901a0c5ab97c1ef2b395cb650183570e721682b95c0a308d6559c8ba81f9124e0a34149972986621282b85c0672e4e0114b85809508d63efc8ba82ad28fe249ab93c045029a542ab92c41908b502160429110add710c480252e589fe45e408251e5830e479497296ea8cf319e42505723a89e3cbaa67c4651192533c42b571f805a56fa8d7c5130a1e46bab8ec41d0fb9049603f8081025a0a64b064085824a021471e521d89ce417a45ac8b5050204e490e546d8f2e1e84a3656e9832a4ce2a5bc5e720ad50063c283c0810b021482e53278936128432684b4a5a7195425052b1830e47961d895e2920f016c271803911ae235446c96711182232441d965108ea593ca008080914f03441074085a01a32e4042487b920e244445a462f86620434083839b23c9060e12d8610810b29340258d810146021437586e90306568467284e3227a4c9c2358073142a450c32684a10a76452c10387cb0c5e4caa0e5c50d2c19060e37486eb0d76012c01c88d711aa236446e81831182232441d887f2ca211d428686130e4e5c8c79f82e9211e081cb79842f226e072cb924207996a43b48a1914b00e65ba432687cb09421b3c29f853b26624b7c3af868c839706840d980d125a608c20c1c8d711825c3a042c04b1b02229cad086eb010a44f4051818309ee4c9c2358073142a452c2f881ca8307028c2eb8cb522963cfc954820703964ac2042d5a1227a0ba4375908f033210bc09984df0072021427b823110f621bc0c14085833210bc2eb914b2552077410182291f6621ec1d88084839711ac26f855d2ab61aa479f914b03964e9c29d94b68307452c95481dd0406060a453c2e911ae236446e88c1107621fcb28850d0dd65c748478f3f114e5c7cb92cfb3227a1784b75572389c6016cb2780812e430a6c9ff571f8396137c2ae859f0be2) (q (ReplayFast.packedGroup 6 0x1e763ce87ac9a2f06ecb734d158bce523a2f4c5e9222d339638192229997019c6654cdba6de2f92665c0c5065e046c632c3a102a52e8e0bf81d8920f5e044838d1694b3147406981068b9b28943f98a36897f137496a44b99a2a34ac0c58d1a85b34e0c23a416182c2059400684bf05b10c1625c8ed105ba027c5d19769013e3b4425c803d0156211446184750c26072c18280450572551401e80ab108a230c23a884311ae2104464919b201a452488884e92c061b94ad08cb90cc6175c8a5913d0b4e157495485cd21d90c1601e80ab108a230c23a866108e2011415c86710cc6294c52c84ab092a5c9c9b281450c26551433086710cc619bc52c8a5b0e9e017c8ed827b08ae118c182832e974700f4055884311ae2e8c632911109d233948064c658cc2051c23882b92eae5a5a631c6630b4d2e8e01e80ab2b92143466d8ba30cc211c463184ab144e06dc80690ed28c23eca631c03d0156211446184750c26072cae4850d19b6452402182b92a8a210c46b8841233644448068cb909d2580c37295a10bae452c89e92a90aba17360ee97870b992e8e01e81812e122fb42748ba297db5d1c7c3819d1ed512e676882dd013e00f405588451076230c23a84b9257e027c16e8ed10972319406e803d01562114461847518c606740d4911b1b12333c6659634897300f40558845118611d463184b917da068c632c03d0156211446184750ce23a4c6c04c638156211441d96551aad12e601e80ab108a230c23a883b01ba013c63194e12ea612e463284e90ce23a4c69a81b71747523495294592b4912e60e5803d015621048cb919b109220bc8d5807d07620bc425c8ba31aee52ac8014ba3807a02ac42288c308ea210c46b88411192580c37286710cc6175c74985a7174a2e8c6cb8d8f1b3235b42ae85ccaea702ac422883b2caa5d4aa70c66108e20704a7081912abf12d451354e1807a02ac42288c308ea20ec42088c90ce2198cae185a7174a2e8c69a94e11ad931966bb8fa700ae557a631cc6318ca355c9139086a9c30704a7052bfacaa4afa5f6cbed1a45539ea73817caf2b0fec08557699e7e30e489b563785e20eb41694f1b8a2a44da77ed6371dfa067478d565580ae4e0a8c7c36702a90aae15b82ab06fd425e50e86671461405e0ef918f2ca93fa67f4819d0352405a7f4cfe9033e425aba9cd41033a355ab84d087033a400a88dd11b210d027e170809ea137426c36f9092813f450c170809ead93138c27b568781b214ba99bc28d05220dfa5f8c7a50bee59ea483d781034634ea09bc4e309ee138c01e88d711aa2364460883b120e11d423994cf0e4e143c34c409f813e3b4488881e32ed243b204fcd81013e04dc76880571e7e4cbc8064bed97da3cd45f89226826f027c768803d08ca0c6c05595c91082211441d88c308ea1c9c99b8d771e6a4fc402b81372b854cde10b831b1b0200f405595c9108a230c23a87271076210423293f100ae570c1c893372a9e038299bcbed17e258d295fcd231872362209bc0e1026e553a66dc2b9022133662f590f0998706a46a94939832234ba478d28310ca0942209c39100ae4b1c05b827f0825238606881ab02f921ee49c8178897312dc25c930890cf010cb84810d067e0dfa28cc55d03825b2227dc03d035223c427d409f85c2027a27dc78d257d0bee27196b510f61af4a6742f9895a1a520adc4cf0b4903362738edc813f03347689143007a02acae4884302b6235cbca809f21da44440f1c03d0156211446184751086235c42088c923365724bc89602813f129c04f900c82b70b1c2868111201a444401e80ab108a230c23a87270c26210c46b88411192466c2b880dd09d2580cad081e30bae17ac46f960721da0b1c9fa8043094e01b434a868f013624743258651196a44f48a5814306fe1f3c229815a83971a74ba9415b8ebe126c410853b2d0d04460219336819b00f4232831b019a336466d8edf1b264fc4947805710822114ae4883b1186570c23a83910e4e553c4138cc302220be417d40cd9da2360415d804f01ba00f423280a706364fc49478057025a212442088452b9220bc41d88c30a1a570c23a81cb07221c9c1a8954f104e031c27d8111020e238428c857110ce04ec10b81d702b65e7406648678636219cbcec887054209fc66148e18722553c47088f7110e1854150860504fe0b5217dc2fb137d489e947803d105258d2209c1130826489a5b2c7fd16c95e6e0c28fbcaf3303440d58104af2f405c0c98f6a87cf0f9c0865795a22213a46725793894e126abc8d77f12215e3e3828528a8ef466c963546d83ca471a65ec043013251dc04e45cd8f961734369853b09a6131ca3649118b4e581c8e391a5050624644888cbc8e5f504c1e1872f04f55e361bf8305065e3bd620e86d286133bd48434305860a0c22b9fc33f2e7d0fae0dd817d07d65ab2bc5c1b526c55e263a7874b0d255d4e01e9752af0f0bc405d430986120dfabc2d37d2f071124acf5781832e067468d577fa34a1b142d3577d833a067c6aa577b82fa5de606c8714a5b3013caa2802300de4b62b95d2a5291a5164b95555f81a2557ab9ec3392e7951b6a36927a905302ac42188d71082466c27493f126b20874b0141358be24db2097c12f026a0ebc41456df80e25b7abbbd13f04063ed2bbac1af048d5dce02d8f6caee3) (ReplayFast.packedGroup 6 0x5cb2414c03510515cb60209392ae470b8461d571b85fe1a7487e571789c6190aa54c33d067252a29c1c4d909464e0ab85c3db03a15c2626e946eadf31394a9856e78a1a4f32b55c30b2d5521a601d8868ad1b17ec54a5393867a0cfc2359392acf311ac19e833f00864e4a97cc56925f159ce03392b4acab2c141e78af0aca719f425056278e4a1e4aaffca7b14e20f1c54355df86760ce4aedca2314420f1c51255d982ae0412ab0c5632af5555601e80af1802210400691971959189e3139420aa9f114c41155439082567a43cc87904550ede06883b72df1549e03983daa9c3209441087630f9e0dfaa64d4c92add533e251901ca993150c385951a9edb3db488654aba77a1692306c60d0cb1529e2a1812722e94dc62fd8820a24f323438a5123a23e1774893501d8c6252aa7b6c5dd221538c61b48bd499431b6c80e4c9d85be02440988d3d02624dc406e8c9d18ea04c47fe4c9d8262379a63ac03500b613b42338f6d015621044228843119220ec46b96b52cf201fc27b86bd022a0e4442b813b09fa16ac4e1c861243614da4dfc1cd0b49190e0cf8641aa124f4c46b41318262529a16bc6272bbd06de0488d8082630b7c9b884ed05ae06dc91195310db604c432091348263488c18d864302620b94a90464389da0b5c91195310c8644da473c0d103ad190e0db952726e106de0db8cca8c83122404894c8875f18dc17ec4d9268d0b5e16e9087063604c4714416793764d7c31884b282631a7402d84ed006a31d44248841108a20bc464883b02ce57fcb27807f0e8e190c09889bf05fa0ebc16b41b785ba0b7c0db864111ce16ce80185b291cf1b6c34e84ed063638dc01c805b08ce542446b88d511b22304464883b2ca211d4b5a96b70102144c3a38139299e553caaa4641836e1a7402d937101ba13b423390871c525b4441589c32b0e514442088450e4e232441d88c32bfe593cb3c87470c82533c4739626836f06dc2b892230b6700e40558843044506de843937101ba06dc6f282e10d3a13b42338e31193a32847d38c751802270ca28884104ae1c9c2ac8856836f1a749b884ed254a07fc2449749291a10841de870b0a92470c0db908708ce0b8471491232e1231d451b8a2b108216cc42b537185be4dc2a6bc20328f24be29dbc39b2e594dc69db93711c51525610180c4a6e34edca4a9370a957014c26b8482a92b525401a805b276e02ac422883b2e4552569db8ffca8b31b6c71d53b7a92a4edc04894ab28b238f2a55d4951bcd4c863159320a92b5254a53c09129330b846c0549580b6328c99796a8a76f488c6519495276d4fe62449492a76f024468f84ed0122250442188d70dbe360404893f9276e357aa4ad5032d51524e259940ea8b333e4276805b28b236ec41c883b026656ac46088d92bde38dcb2886df09ee184c2868e410bae1e94b3d548f85321a32a30c6132cf5516602d9716a7f354246bd53e9812233e29dbc4d908d2024405184f72b42175c6be8b99172e36142ae87a52836167435285210a3650829c1c62908fd4dc60488d72a697080ca22531581a25be294ac39305410246048929505ab0b848a4409181220b8465c409185aa0244a4c81452ac2019cb4b972720360ae40229493252a028c23491b10e1a4d2c12c96730cae0b74aed409185aa02446349499028a019cb93862c85ab0b5436d9314a4470b8471e42d5a4460b7c03391b105aa38ea9b7c2ed2175488e16a82df24454c5616a82df1c510b5616a931500ce46c49b2c6db05c2450a98ac09119970b8485d42d5a9260b5498a84a521b50b567fe80a300ce4c5495a9365292a0ae4a4c8f2f12820b541788ccaa6cb4c5403391b1221d4c5604890a8a5ab0eb4aec52bf83664e2a2adc55b29654a262ab93e925114ad62348047142923e643188d48b734e2c021809701fa2e6a007c55703c2061427893f90152003c42088a12ca61afc2dd455b8b7221dc47c42d58d3a2124420882f11920b54004855aa4bf047c2a352239c32024616f82e1012238f277ecbab17520dfa777ce11030e37b26bbc18b1f05345e0cf979a82971e6c3d586b12a8502460a58d171df602442388d772925345e68b82e12ed1345e0a5949308e25c2c17092951dde345c8a44eef85c2444268bd22302963bf422582e100ce406ca4981ef1dde5cbc68b80c5011e0cfc1818cb92d19488e0a5943905c23ecc79f803d08ca062c05788410d3a5c6a7c3c6df22953bf6170976902965474170929522920b8401e80671f66423c0c883b1180201f4057800d05e24eda777c1ef2ee93ba637f925e8e1b023cbac42299dd206440d48eee8297052ca4c812d0572011417092b5060e0c0ca49803d00ce4a5465191110e1a02ac2358fbf22ea129c422884728fe077408d88c310fa0dfc23a83a107520e6c30982dd04f63bf48478463045608a421984a10bae452c3ef85cb10451c3615c804529320b8495a82f1007a4a5438680ab073621244229149105e230c34e82d508ea094c98b4ca385c24032612d371294d308e0c281971de1052e04882e1256a0c1c181949308e212ac1639371262a052c611870d193e328c1bf470d85c24a543868cb91f0e32d4a6b4c23984630941bf511b82da07423d6c55d09ba17c43d65003af0649127c3cc2d0bc244f26bbc2c70955355e0bf8179035e0ef23d6c7a524f5))))) (q (q (q (ReplayFast.packedGroup 6 0x43a9c3c7cb270e4e9abb8c4eb0aae5a7448f88410b5e5dc2bd2c4c50b9d5e8e279919b10ae002ca315397813a4e5c1348104af430304aba93bea9db01b4a76579f83ba07a42e8908aaf3b53647be49ed80ce27b4a1b538f9082211446488c30b4e198c23a4e87894a01b416086311d0e4e3cb2e579b80da2e42953c4a9254d58961768bdaa353235cb1288d48c4f1f34410461b8c36189a329c25b0ca646a28bbc4a322ed5e3e4f580151781541e2719506af0f27a418857838d9e27a498c57758e1e1bf429655c1ab824ef2babd4d921155d4e2e193bca72f00649cb5275a4ea581ab9fc8c92c0d5ce600c802101314bde97b8b7b2e0d2db620c8425049d0b6e16d87eb0fe61f945b65711a27642fc28a8f42ad5b40cc82b85151e091c4e1b887130a854ed601e93b508ed5a5e8f48532a8a713844bf489f80ae0204209c41328a51b2e36582930c190ede2b683b68c0b181444f5673832e48f44a041cd839a5ab2a1ac7a52869038601b80e0a6ef0c2c9bb5633ad9e55f2b12c86f2336405ab00d5172add577e036849d2d9602629c4c03d08ca154c9c455a5909e232cbbf538990ae210463143019082466c9c48300839307248fb55a390ee234aab0c3db04064be403896f10185540610185d0a6db17d49b652f3a5e632d2a60c19326c152be26e95008c1f019c06243e7851e183c32d41cd839a03441f3948c8223148c088538580864dac0a3969705724e12a3ac731295d50ee08f849302ae524432d8089011e0a3c01953098ff25c42486c7470c06243239dc52b01a25c0c05292f716f6479c022933b261204040a1837f2e0e096413d80330e764b12984c52b01a2479ca1d96db0a521404b1252f78df25e3a5bdc7130e0214a25b7c19317ed2dae5b58b6f16ce1fcc5bd4b6f8fe2201c5b74b6b900620043f58b6a823b046c08e80bea58f383c6db818f1b914ad695a913b0bb2445295ac5db0bbe442a907d141221a179489951a98d4a18428c7c379231d446e1768064a1371bac8494f47a1261b9484d4cb588d2135caad4ca9a3ae109405f42c399520b0c6f64ca9995239140cb8f469953066c0cf8dbe98f70114a3a809a98ef16fc26a4c69837a5132631c1930151292e27195308a0f141c09180da912329441908a4a90ef21dc448930898c3131c262841d082e1e22623c4a5235130ee039849c986701248f781bd183130ae26d91f88e230cec19f81ef035605da297c7110a5e31a260cc7010e260ce419f85290219303e00291b4977713a4963452f996a0b8465a8bbb0a5e2e5c61d86eb196a29b4b9c928f2b922114286883b181e32a45f88cc4981f013c19e96332e7d2fee31e808497d70f0c346433d867a0ce4027827a97d313848fc4bdf8a2e4ffa5ebc0a3067a0cfc23596008a5f01142974bc9836255824adc6a309ba556a297c71114da256c5eb87010e260ce419f80a300ce28545e4897117be14bc29481c102092f7e3808713028e14ba5e4c0a300ce285495084cb181e14345d78bc9046608ec2cf8ca897930ce44b0894d01ce2fa25d7c1472e7d256e3888a6d0e021c4c19c833f12b6051c082973f038214a24adccb505d632d41768bdd12b62ebc5fd8bdf0dd22faa5d7cbaf0dd22f225fdcbfb1832324c420919b234a31ec3748c32983330ac3748c6097f700fc5fd81a305e630aa5fdd4510152210446482f31866318c623495b86de02cc1b6831112b60bcc61d495b92b64e4a5eec33d067218aca604bdb81220192538ca7b14e20f3c5564bcf89b625fe0d6944c8e231c4465a48a392c6257c1e389668e23014c4518711179e0b841b780b306da0c44234837105da503c5e2897f175d2f3e5cb8057179d2f161b78363178a0b84165497f89460bcc03c895b14291c4645180530e2225fa5e8ca7714de0f1c542497fa88602cc1b7836d05c2503c5e28311188e022c179895b2569228e5e88bd68e23510c388836f0c6e4f34a078bc527ba022c451865b256a260c4bf866512f52f0626c8bc097a3014c234833d067e028c5da803300aa32d45dd8b97179f4c7414c8bc5867a0ce431b827a97770bb45dd4bc18c52128c2414bb5814659ca5d4c8d711aa210c8cd920e94db29b465a4ba1807a514405581812b4929b61758a6c970f136431486b8951305b40eb4a6dae460c6c1b6836308b23064bba836f18ae10bc4b38a89170e29b4188975314c61ac4371831f14a209ac9c982cb24fa0bcc5ee4a6d88d60db41b1845912ce0dbc19d833900e62854027975314da29d4ad191750d6e0f34a37911b2bbd2e1eb918c19085e5dd419d8bb5033a02b442188d7170e29d4ad083b118ee4be45fd4b8786360dbc1b683112eae2f42544d7231832315c217831b06da0d8c22c836f067a0ce454480452f060c44ba98a630d6609ec16086e905e62f6a544d7231832315c217831b06da0d8c22c833b067225a4ba98a6d14ea1acc35886b715121ca41e683b12e461bac3c584e318325dd45c38ba9179e46e43d28bc517824c9c97b9508970f02b442088451086232441d88d72e461ba43718c192b422e1c99997212d692e1e5c391b917415e0eb918c19085e25a4a3f55ab80ae598aac9c5e7007e56ac28a84b72b255e0627195aaaeeb0bb465a5769885e25a2bacc32112b95d5e1798a62aea70cec19c974794da29d41e78a8cae475c8c65a572d8142) (ReplayFast.packedGroup 6 0x58b424a865b0cba1aa4bc64b638fb205cc5b1925316fe0f448474ab18fb20d4c39e8ab293ef0ae4a2a82710fb20e6c19c844323162ac23ecc32d16e627dc30982630652283c3a78a130fb258b44e78089092a5cf403c841b0185284e309866f14251f663ec94ea9b6303ec8c24b7d9bb2061c6f747d993ee184c0b98443047208fc3ec84c3098a05ec5be4c1398263c8c6d881951b793c8e0c6924a9827068c1144b7d8736098c1398a0f0e9e5cf414a89cf140200ca5b9ca9b0ce6294a5a4cad30ce62c3a500c3570dfe036a3ecc613141e110c3a7973d05260b84139829504725f9c12c8b3f14062d0c11f82df08ae09144fb866107362d145a48357276e1bfc37d86fd0fb2195c927849301b656648478a01158e459c36c86e5224928065008b73060a2dd60d481a31e452dce7238b47834e370436f8db894033d3472c49f78c261984501839b003e005c01480a109921344499899516860b841948b3f141e1d3c5a3835724a61bec2d28f8f048a110c22b89f72e7a2d243ec8a0121263d347244b498caa49e42574b478e9e24cc26984d109921984501839b06720d545a28f8f0b3e169440c96190f620dcc384978d0cb12d160a384b493573e3c4a74995935619cc4ca4b1f8fc6424a57acaf516ea19a45b94af58cc62a62333cb310cce2b724f8caf515f21fb457e49efa9ce05da4e7c28f139d12c6234846b0cc212c44f7866313e1284e4e586711411283e5a28b49168e2df24ffc39b067211aca33962c93f315ec2bc89f893f75abc1828eac939f0a54b164173882e0e6c19c8c13163e0ef43818173267647d24e6c57b0af22a823dcce45060a43020bac7210d924ffa0b9c9ff24660e6c20b83bd19ca4d8c22c8c13163e481c0b986fb06ae03fc927827d06721c0c15587850e12470c47f81750f72280cb1682970986169436997d9073611641ab833914061b4c32b82e1141e0ce4155831b0736055c03d8c21139a490c4fd8a13139e15ec363915aa4871c6492157cd87261052921d24312b1283e22c82ab0cfa32f40ab49ff8736105c9b1832908b127364ff89cd141e1c749214c21932e268c4d889ad0e46490a609d7df06a52eb66098bad178606845d94c139826317c0ce8c209827067c0d48c12a6c708e411f8b1fafc2105c58f9363240d2c7e26597cc959f58b426593631f592b2620b83bc958f2b1c5648b1d0b6a2c9a564c5b10b5e2c7a563cac9158e16b456757e780e20c0c06257019d3a4204b808d52afcb03cc07f8a032c5a5a944b889512fc715dc84457e18736105c1ab97df8df60ef2beed7db145a15d451457db946a2a8c2bb8aaca4f30a5c93c86552d715f663308656afaf248c496921b11fa590c5218a1b0aee17b292dc39324b55f5636293fe8f7309643dc562d81fe58b2be2c2892f89104e422883b1082466c01a8412afa7069466457b183265ec2be8c54d0bb256babe7c6b10f692e5635584d491eb07942a684e90bce213c47a8b9501755f362629488a54b13cc95257cb8d7a593aa18c03928624a3a087c06109de043abe4c76523a61cb435c569380ce030404b809919520474b4957c789d222fc461919b11922364be1d1c72c0e16bc27b57c194665f0cbe08a2eaf8b0a1401957c394665f0c3ae8a1caf8728cc13882cd14415f0638d866f0ead4bf697e83310a8214140bf44158d8e1fac20a8757068a1f02bdfc77f0fad168e26e855d0f4a52bc2d1850d03025b02bdec465294156be28a95ae86330a1c18c51c5814647122c2c5e70b0a5422bddc7cf084a1742a9fc4c72a7d5ee6235846909615ede1d88f94af6b149c5c04b5396a60f1c5b454db8e1e1c242b74f6ba11e0ec47b54f5d8e1e1bf42944b478cd62d1a5a2c6750cd219bc5a24e7f9eba39fa933c67f24cd534e35d917e892f0cc401984970252151aa45d09307623f22a44d207077a03442b69488a8fb11a4a69947c840b15a4a9a948b040a0ba4a6d51a989d246a49be57b1807a318cbc8d6c128a2210cbc897b0af67471ca8696c8af63235cb6441fd83ee07f4b83554d91825532bd7c4d9284952b602894ad09055eb60288bc0801f178401e800ea47b07840c2923d2c3955ce0309462a84f106c22d5195a84e4654ab957ab834a21a2a83c05b2a0d32d696f8cb4af53566cbd3c4cf12355e4642088c923364e3cbc85249861e031245dc7fd079610dc45d9248ab97572c4e0443f8cde560221dc43f06b210ea932c71f24ca52f2a31d5a12a1a518ab80d7012ea73834b9fc2ed211d5c0694788412e7e14d427188411086466c46b95a5238e13dc84881dd0bae16bc84587ef12353c5e0cf81971e2d50d626e9434978b014c5e25627879e589ab4ec03b2d3904c610b8130adbf0abcb6f529b846a4a6ab79c2172de51c1e2f387069fc73efc7f14439880e10e2a0ec467283924de5eb89368ca7188c32954b181a252c2a54c05329512f760228bdc975f010c5d754838aca520a968c1fd25a155660349700a9231cc49cc489b8726226a9a0c1272ea5048e0919490993f14bc64f52e189de4d022c8c59125c1522605294888447400c11142d99076230c16c4b718efe13525b2cb6516e14a2e064818f2515531606894b10e754a96a6293ad10825562940c1ef22e948062b180510a464a94900823b250124468cd88c912214e9e03087cb021f1b4c36782f10c7a)) (q (ReplayFast.packedGroup 6 0x1164b9e86f906ae05cc11c823f24aa091422d87d9140647d462d86f906ae30140ca899716ae56346684997a3de5acc2d043138fb201ac0b98a030736106455884592e7a091411c823f0ea21be4666835724aa0c44189899722ce2d5c615958d00ca3144635819517f1265ea9f86ce8ea702fc188465d88320a44b9e4445873603cc5004443a56a483a14bc7e3164d082e03b92d2811f1fd49b1406b84ea0a5c0478bc3088a01ac32e8a0300ba1d4c07980ff06360e6c196832904c6082c4cb80330112055c4cc84432e79266607980ff249e273c34684b2932f26644cb89fb13450a5e047835500d60e6c19c8bf70e96017c34483c30cfa115c229815704b20224194829697ef2f0c2228a3284174fd4658408f87360554105839b06ae1bfc06d87330df201ac5e19253088a197418d8a03067201ec049808f0112054c221919904c609f46108bed80ba00ca5e1c20b047e03ec16f81d084170b7c0b9839b178603cc07d9255047249e41054bc38736054c1cd83570e661bec37f86f924a611140b98a03067209142218239047e115cb6c957d02f6100c8bc863f158e500c8a98e4f1ea230e48664b7d9bae38440ca8e4496eb06049db822896df0e6c9db824502a52d5e5ab8b7516de317a5bac1a9032230225abc37b06ee2f0c77e819517652d1e26184cb0b3d22765f68b7c888b06040358a03065a2274122844304ea0b7c22293b70b424d7c5a2814710ca4fd4256975d2e79111613a81730cba01ac194889d088608e422b8445065a0174114814728262d1c5fb8b57032a2f0c5ba8e4496af0e6c6eb8b571df92fde035865d176638445bad73d16af1a344e7865108d212b25a3c89d02e6197419484430472115c2228229028e04b45a381a903262fdc695973d006a5f9c9f88e6e968f22740b9865d0652110c11c8457088a08a40a3839b025a2d1c0c88c091a625cf401a97e727e239da5a3cc5d1aaa5f9c01a93f11d3d08a66098b47045206946bb4b4798264b1a222c18114065b640bd92552afa1314267931901860b7c369827505c22d0c2228b471c8e069c84390930dbe384a5a3cdb71b7a2d1c6e14445813e2dd4222489d830205cc1cd889d098a2d5c0be80f302a52d5e5ab82df1cd52d5e44e84c300ba0604035839b16ae4edc1318badac5a02240ab4b5780d60e6c5d6489d8302280c5ab889d05be39ac2d284cb16ae01740c0806b14060e6c2d08bad8d52054c5b9c2632c5922760c08a032dc20e6c0a9818102e60e6c19c80f323ee2dcc5d6889d2e792d5e0c081730e72494c17080f316ae52340be856d0f6d2d5e0c082df04c62d5c170827524a61ce4196805d0cba280c19c8eef1cd64fd42cf953f09961dec99687b10c22273c2294b57a4a60174035839b0d522064b168c1f2c32132cb53841d0baa17fa035c05d00d527ee13f929507261c74b1449f9832206a47dd49f587622d5a44ed2550472426410547b99e3238440d29094888b41ec70481a51e21056e263815a85873794843421f8b6a590a0a7c2b30d2901ae10f87330cba0d540a78f85230a0b7c0358245058501ae10f86f90e660d5419c839b1f0a053c32e844508860aac035973902a901ae501865d043e1be439c87330e7a0d540a78f85088a08e4221973d2fce461444e806b04b20b7c13982e100661ee44cf89f913e901ae0b9821f0df20d5439c8733230a280c32e814f1f0a111411c817708865cf422b86fd025a01ac1488f2305c227ec6b14445a30a0b7c161c2c3144d053e32e817307363e148c293b705be09140a7809105725ce410592111ed1087e170821f0652111422b87b507360d5ca098f8502e60d4c11c9255048a051c221865d140604b44fd8d630e9e5cf44e78c9b099a1b4a4fdc2df0fb25f9c13a889d13f61ee46eb8e11032a2c1a6b1cf850daa326e16f8e5119365cf4bf38275113a27ea64dcce319c21b7c64d49fb813e27ec6b1421f873611141ab845728263e140b983530472495416f8245028e110c32e8a03085a0d04ba189bb0f623394bf38d7f1ca2027c01a907d2bca5edc10f4445873611140ab4f85857609d434a4aa5955e2a942da8a42888b0e6c1ab924b02e652341a9865d05be11147b4ceef144d11161cd82b92f120ce413a8cbd0d2a11141e14eef9ed23bbc6eb4f699fce3e140ce8f689fcf06440c28fe6abcb3e5483e81911c35539e3a5874d1039492e92594e6ab3318ac34a54e782e60d4cb0c839b06ae0b7c5b98a26a8074d8c3fd87e5164d4d8e599880116494056a0186d2960f2c1c588857516112c365868fe71f0a062484a4b0d961a3da40ca9014a4970e6c92582b902ad492e32e924b2f1232c293cc09102ad492e1cd8339088a0d5c65e9454961b06840c38fba8cbb198402f865c95a72b4c4cf866b139e2c32598c6550d461f643694add95ba19d43348ada95bb2b743358b308417106c10552438ba62b1c84551f58ea233348b3cac7195d3c8e3a782952e7a196c221806d2c291aa604486a893ef142c3c487148fb31d3420e973c8cbb27dc3ec82752bca19725bfc0f32e8258b4235865a956f022424a80c300f12ac620c874f05265cf24f7c66b156d1976558865c841727bc1054b738836110c92a8e6a96c7182c4e784950cb51aa612281568cbb27dc3ec866107360ce4131827505c225ec5048b2b167e283c3a78b63139e) (q (ReplayFast.packedGroup 6 0x191c14b925306261ce41a2860b01fe198412f91fb010e024c57a805d16fd182e50183130df2056c25f81d50c8e0a5c39c925300d61d141a28acd08361f643f38a32868b03fc33087d904ce09c456e922d0c161964598923508d601743698b7f098e2d8c240429787360a5c39c8ac5068a2b3625f81d50c8e056c5018acb94521c745194ac5902e0f0a4f8c62b0d1926863639578868b01ac14b8745068a12fc0ea864702b61be420d87d902e628b458f8ad114451d16122881908bd0d160ad84bf03aa191c5194297940605cc3ec86f90836056c25f81d50c8e09d41a289a1052e2bdc5658b2f162e2cac59085b10eba104214bc9a1068a12fc0ea864702b61be420d87d902e6280c56f8ac513e22b343a2829716452b7e38d872716312b5e5118b1f14662b462088a36958b26843ec834500d62b445628ad6959b2b3459b4ad7897e07543238a03068a16840ad86f9073604b41a08153088e2b5a566cacd164a10445994ad79f6e39047a1913b019200eca24937495a312fc0ea8647140616840ad86f90736055c22397dd22752b160a3881d08bd269e2d4925f158d26861a2839b04ea12fc0ea864702b61be420d83770fb205cc50183390e660d5c139826304d20f0c6ef805f02ae5a144d3925f158e26824d3c41b06ee1cac2e989f72c2e022438785052c721a3a4d0c5a1226626844fb8089160d26864d089a6868b12fc0ea864702b61be418987d900d605cc122845f0fc2206c50f8a03080a09d45628ad1165e2c5c59583bb0eba0d12568c40504ea2b1451b83bb128a491cac08a32958b2bec59b8ae3165a2ccc3ba86c70f7a2514923958088231fb42084ac3946a28dc3f18a3293af1a0c02f475d8e3a1c8c5994345868a1d52323c23f0c8d07566d881d50eba09148f793b68ebb07548f794ea887f0e4cafc41d582b61be420d840506261f640b98a0303aa1ce41ff82ed0f6a1edc3f08819102e1dbc1348ac3087e1d745628adf16362c6456a89d704fe0e4c18f86752d622512561cb2715c22c545918ad70e3a1b1cb2b867513bd1d760ea82ed0f6a205c40c86f902b6106c18987d9166910fe5618afd15f216c43df8945248e10fc3ae8af704e22b4259ac3ff04ea09a4519871d0fcf287c51b8b1f143a28bc33797cc83ab056c3ec806b03aa117c11f8a031452117c11f8245146a504c516857522761d163fb87e7166907560ad84bf06721be41bb8ddf03aa2eb45fb844523ee130c0ea8745144d2fde1cd83390df20ddc6ef8156959b2c9456685b1166d2f0e5178a330ce628725d6c39b06721be41bb8ddf02a51d1602580a10112098c01941d581f6075225fc6f9083605cc1cd84bf099e1d1225fc6f9083605cc1cd84bf098a1d163a2817a897f0e6c25f8745847e1d125a4c5dd0bb23f4a58fca2d143616c451b44118eaa0d142084b0d96922c2a521cb23164219cc56b44bf82e61be420d8177073649541ab873d0032494c03586b901620bba0adc6f9083605cc1cd8181097e09140ad925502a5227627086b882b7280c03584bf048a117c40c815b0df222741cd8275140605cc03587d9097e091422f881902b6028440d86f906ee098c1348b0d0d5227dc0a9489d8302137ca26961482b70604735815b113a09d49f044bf83021be420d806b02e6280c25f845f1486495458f8e6b0b421e9444e4b73899213442cf489d913a423a58fca43097e028458f846b28aa01b45b94b57ade6401a58fcb1f02e61be420d8a43097e0ddc3ec8b57175a0604ac64bad8302280c2d080a124aa098c4fb808923ee2a5451f925f211e16bc506932493ef0d5407980ff067258b4ba084cb099a5a9c4fb4b578302280c58f85a1014205cc37c841b1486495425f806b175a130c27084db16ae019403c8b72975b06048fb4b57975a2d5c7f781871f212eb683d8f7d03123f7a58fca4323de060403584bf08be205c0b986f90836290c92a8b1e96af06840ca8f5e963f06041cd80a123ee130c13a826904c62eb4586cb3f0d2a2c32521d4eb097f060437c841b06261f640b98a030736111c25f835724a64edc37f89cd148605dc0bd957d0032131405891790b5e422c72181a31e89290e0c093b704520bb402580b10186290a4e6c181139a5f6a521cf49163e290c72e8e9e963f56ec7d04a439f7a28fc262818d2126422cbcf85df14852af681481a31e0d2a9e73281a31d3d29268148f07034637fa520c1911bfd28066988cfb032235524fdd029035206546e344bf82e601ac3ec83130df20ddc20d8447097e504c0c092551406280439585d32d4e28fc52089fb14922a943bc923a954b060454097db02ba3eb2524c57914920f4453f87f7227529262bc90931f061fdc0ae8a7e9483504c53d8aab155e17442b3923b155a0f4458f4a3f898a1742500c18124aa280484589992b1a1ed42218a7b07a22ab2500c5af22f21bfc38587b3140229ec5508a43155a05742bd83d11f0528064fd85b115062af40ae83d11f0127ee51f8a45149215dc3f6913a8b5f2a942d78a490b5a29024cccdd5211512fe13184be8f63424c84585df210d12fe50180c323de051c3d884bf05dd265e71c81911f5d16be2d785b1154d1ec61cd81811406168439c8b472a7e504c19c84d10ef6157c996962d0f6259843088079092a192c1658b3f14ca294c5488a9b063e27ea37cc39b00d6) (ReplayFast.packedGroup 6 0x184c286812488ef015c23b45ed80e653422bdc52f18e515e62f981fb2555146601a91b689a700d4bb944bf808a5512258c3c70421070e0e1938a88ef466caf3443f94e60f1c540441385e62f4a1d9c9eb002a128c9ca84c70d56120424184ff0c390d6602b84e9015620a4209931c868b18cca3e431380ae57ba14bcfd916923f5a148c03d105a11da047c291011e2c8a148c8010ff62cca144c7e314bd0a1620e840284df1e048e0425f9a2e5e5a0f5c06520750756269967e83131344265803282e7158c2af80da80d70fbc035415da46e3ec40c481931bd903fe4e697dc811b36ec4d78e36810f1364243406b80d60e6c043837308b2091411c823f011a057407f82ad02a903fe50185a1050a0a2406e80ff01e605cc0ea89cd17da130c8fb802b1c6e2b3c0c897e483ab0174be296a71346264c4d889a9134a1d742ba81172be505ce157805e82bb021c046828b050a0a241cd806b06e6116411f8239048a116c1bd81731406494c406881704e20ab4157826f01e6057402e89ff2f8a269c258825e82bb0dcc22c8239047e495412281d501c711a4a52408d873601ac043837308b208fc11c824508b605cc5018339011a038c929880d04b203fc079925502ba40a414882970b5e07acb53807703a90a5e7bb81950322418c8f78e00852340a492a8a3f23ee14644fd8a41062505761b98459047208fc92a825908b6205c40687e1048a085c1bd815d02ea0754a3382950daa07ac957814724aa0a44615958d095a1a4c5a096fd22410a464cb908a83d716a492f85ae83ab5a9401980a10e56262c5b989530b6226620bac95d063e25620aec37306f60a441fc828d2d4e25c44c2895912ea16bcbeb843e81c702341cd806b010e0dcc22c823f047209140b98a030b4205d439996a106ae49540ea80e303d627340ae41eb84b20dcc1bd829107f227da0aec1eb07a23e0c0ae8a3b063e28e20f5ca4f063e2982071c39b00d6021c1b9845904b208fc1228a030b420dec0b9902901c60f444fb865d052a1b544e68a8314c21b1c83441d5873601ac043837308b205cc11c823f048a280c2d0808d15020754bed81ea83ab0e6c04381750e660d5c12c81d514b907ae189815d148d075607980ff010e0dec4c4898700660c7c32e8a6882eb0e6c035808706e6116411f8245140616840b9817503aa2a040b98a7f011a05cc527839b00d6021c1b98459048a05cc53d806b0736021c1b9845b08b2085c2bd87230fc210fc4918925125a242c46888fd0bde415c1cd806b010e0dcc22d87e104fa05cc33a831f0dc61e3c53086f31562191453e41d582ea0e6c035808706e61164046845b0fc208e40f5857b0e460f443b981d5127624d492388a5068a0a5c035839b010e0dcc22c823914890d1620783b2852f10fcafc83591382057451c41eb873601ac043837308b20914556839b00d6021c1b984590472291c04681750666103c0ae8a5d02e601ac1cd808706e6116411c823f048a280c2d081eb24aa2a920f5c17300d60e6c043837308b208e411f8245140616842bb821708b609f41ab87170e7a07ac5ba82ed1f7907ae2bb87e102ee05ec00c8021098a02fc0588ab5157219cc4f08743052e0e4c491883503d62a9c6d343139eea49540bb817b1492006426280b082eb280c551839b00d6021c1b98459047e091450185a1154202341cd806b010e0dcc22d87e108b208fc11c8173140615e40ba8b3b16be103c0ae83d10ee627047c188a924aa24f41ab871703a905d60468579073601ac043837308b61f8422c823902e6280c38c817507260c4c339866d068a26dc0ea434594060e6c4ee89db16b62d7439e89cf06ad0c4e3f085790e32277c49288d114f207561e8879282eb2ce459e840f02ba0f443b995cb0f2502361cd806b010e0dcc22c823f140628a41cd806b010e0dcc22c823f048a07543c58175011a116c3f081730eba28b451985750eaa24944688a230ee61e3a14bc75504f323ec2f641d582ea0234035808702e6075212fc99b134626cc4d489ad0e3a10420eac39b06e6116411c845b047e09145018a35101a28b45658ad682eb02341cd806b010e0dcc22d8459047e09f41bd817314061cccb50881706ae096402f81d504be27dc32e827913ae28d450f8a37145e05d4518427984ea1a3a12fc373003e0fe490941d584b20dec14a894f13ed0236330805f011a0e6c035808706e6116411f8bc2811b0e6c035808706e6116411f873d06ae051c02e808c82b715942e8408d8cc2017c5698add2f72273a043c2970cc2017c14b84bf03aa191c222815b00d6021c30584c90986023413c8bc2811b1be40ad84bf088a0754323829700d6021c20d8313011a196455b8b0c811b0e6c501815b097e0754323829706260d12043c66123f60234043809304be26744cf80328cb319643338b2a8cb3196456c866515b5196633686731651182e14b84bf03aa191c0ad831314060e6c30583458e7a0d141ab460b82b612fc0ea8647052e265459f8add0cc21be420d83130fb2280c1cd8b430c160d5c5b786fd0cb2196c24986d3099e17540a98245088e110c521460b8c160a5c33084bf088a1be41bb83130fb201ac0b98a0307361d1412286a90fcd26564ca897a8fcf0d5407f839b067227dcba0803108c650ec80a4745903a2d1422f460b940601ac0ad84bf03aa)))) (q (q (ReplayFast.packedGroup 6 0x4b1499691c4939f273c8e249fb8bee3cb216bc2d7286927863748fc48317062c4f049f7a3a654acb0742d785ae468a308c6df20c1062e0c581a305d63e02148c50d0521148628d849da65a5b5a24cc7510e9e126223fc4d70abe158430e847f0a42133c996864b0c22008c24e49e183163eca4eed32d0a364b7cab749db9e72064c77649d7af2a041a0e6c05109ae148c0e649cf8abe134430d49cd872e0e7c13d49c1871249924ddc7950f3e4b12462c73906ad217606485530a2a4f6445f88c5232e21748e59596936f0dcc1b282ca936700f43d794330d7117262e4964a936309fc18f92948d930a0c3648918935f5cbc0f78021018926a627480b72a1a4df22bec54b0af926962b48178933f00e44cdc05b010219acb5a49978bb21534a25498f917e5e9c4ca42d9a786214401a805705b11af60a393aa82c701b4253809a8247011caef40e5aea6039483c807b02461af4846816321025c042598cc913763c54a81818b1fc254747c04163aa26058a44fd51727c11af635e951300f65c04091902918b6315c371908f283e424235ec12301ca533c83c416381ca41e444f90288247039483c812309d2139c2718e9d2122420403989eb211a058c2d1c6e92051058e09184e32102139c84884e91d3a139484584b72112029c072907929ee0c2c7f092a32a5e067c2f381dd04062104423884b1f02075c8cb887d138a058c928822b0a1a031c78a812d1bd5048e84480a701ca41e4a988fe10d7a175c2f290930246227c81489971f02530442085a3232e3c540ec93a503ba263a4cbd5311fc2052c84586bd0bca424c01a812318b23154a6c8c0725023c548488e9d26ea1b6c180412380f6048cb80498f88ae093244fc6e30dd2423c848978f2119168e422883b1082466c0a5908b2a623f8401a8c5918aa037444f8e9d03f645d4091d5311fc2052c84581fb0d7a175c2d181230b9d1af60a5908b2a623f8401a97ab09ee3c5446b94d91086318c7c04123a10200d429a81232b16232c42180a918c606040bc8f808b47420402d846700f65c040a5908b006a152c2b48f812982064c42088451086332446488571076235cac5964f266601fc27b8997022a1af41409552829700d409bc5d9128503960728e9d133e3834847814b1fc2168c8448137133630e40398f811e2a50240f781ab27f6527492a45a3933e3834847803902963f842d1908b285a139427b85df21261aa63d295c90d522e822d1c0e51d3a267c706908f09ba052c7f080a3268a17cc2ae85350b464d4c84988cb0dbe4244b84962f2101052e10b899f1c1a039474e80a300f626bc0a58f1502a220fc0998197131e4224b6089a90a1a26924d7c217133e38340728e9d01460604b6093610a1a210c46b82232b424204845846b00e626941ed81d6934b52bc4ad90930dbe42420a5c99f1c1a039474e80a318b6315c4d2908909ba26a47dc855d1f020614b60850d029616924d4c99f1c1a00e484584e50bc2250a4d2c99f1c1a039474e899b2a623e042728fb92115267e0728e9d05be446a072d73f007238344d289af133e40a44ce965101ca4fc24cfce0d133e422402b89a5265e3f844d48f810362158c052807b01665c04847809f2e1250d43308f46935f38344cf908900ae26949978fe113523e040d884e900724d844348843135b175c99f49a980ae13a4059803903165a747498841108a466c05c82d9063e027c81449a598b23154913499f8072316462a899b2f0a30e47c08fe11e2a5364845960911aa23648cd883b113d266e01c8c5918aa266c74e95112e7e3834a608c392c69267602b84e900724f924cdc471133504de238807b2e0204dc7c0899b9336423a09bd08118b231544ce90290dd2267c7068c39200604dc78a8fe10bb25d5a4cfd08100b601ecb8093b11fc220fc9228f1511ae236406881b3009255324cec47100f612b4b808571133a38349d88fe10bce20fc54a8f152a7a17ea4cec07b2e02420461c90031e2a3f849fd81ef03564dfa4cdc2ed20f2316462a8e0d2982064ca288841108a210cb60883b1186235cb04908b05f642044cd90290dc6424435186e9211a193436787cb2135266e62a8c5920f238340c9945129822104b6088451076230c42188d705f6266c84042fbac12232417d499bac12422c039964526ba3f8484884e72a11265e02d84e3298254c442088431fc2232446b86eb0dc6123cb049093212218f4042908a932b22fc461959b11b2175cb6449938a76128249acca9041d24b601c934f2b8523f603b8655093923ee37193ff2d69239639b85010a59234630993e091530f2c53b4153abda054a452c4a9203916562ca858d0b364bba2c8c5210b21227e274889e868b303c055408789b201440439483068920d625a961a905b482c25047e78d4617ec96686008f2728741918a248b2f165cb11475d9012557210fc71d043e23943ac474587461d9a3a1c41d26311cf621293a08e671094b82472b8e4a0f541a143f3901a0fcc22d46f98e66300a29cc16b043104a609495dc827b0fcc40b845a81cf045427c80e70a7248bc09e42a58e52552415243ed87da4c3a363c45726d90a46309829089db1a7427688d28d5314343098bf08d2719bc54d466d80ae4b9a333c91b108119665db972d18e5191e2a685d92765182e3e592ca8bdf14bc64641259076) (q (ReplayFast.packedGroup 6 0xa8a5afc46f08d609fc140895d23022602153c393054e490444d4b2f86e22cba30cc6a70c3127ee0e389fa936319d44d843f3883a0fca09ec39d027913b623384ec84df1d341374b5d807a11d230fc61f28292d6e318930296930ea490a44458232111259ec0492db92cee6158c32861b0c34b6f4b3980ee5a2256dc72d15b5172628285c8862f107418b41d38f16074a59bc03525c12cd677d9306860300d41804b33aeb65382386c2092dd913be27793a6811302243864b31a32e5ba2038c07125b12cbe1b49764905711944154b2d83225552592c19b2b252c8601b96bc8aab13c42aa4b1b83425b4a05ecbc901791cbe237846b24cd074e09f81d3141625b48d9872e95a707a47b14a0b941625a2141c28312b9284e592824312a10f8620b839707c2116a505ca0b131120c6418813a94171ff409f4a078e6e275e234846d0a511cbe018801d07461cba4e4c4cd137f106477a49a388320c4249dca1313912466234801d004a11acb5c94a48f3b08fc04a42a9a10e0ec47c642a385520d6c151472b9166185a391cad305fe0bd474447018a5e319a2d9c36723e10fee505866f140d0fd63a6877725890fae1c1872a87d30d8c380876687cb175c4a141f58fe626320e9c9850fea26220dac3b102c104fe3168e411232132c261802f027e074c28683eb123204fc0e9850d036a11a4b8841b5899600740179315036a0f9408641d3ab922c8209fc13f03ea2cb458d8b212342210c46b8919099a130c7d585b3248a34e47e089b317b504fe59091a1108a230c98f8b1b030a2cb459091a1108e21f448c879d134604fc1e284cb0986009405f895112e2077420083fb07ea0fa42ce898912c225a44b285d70e460e0cb13822b1276225c937413f8c5a04fc0e98950934718b409f84690ae2074cb8889a28f3b25c400e802f1232275c59789190996130c237846d2276331c662879d137d2cbe59091a116360614596884710fa2464597857512a210044c44b2f830a04b401294b504552cb623590f11642246459682e506092cb68308ed516422cae9f791a0963704fc5958b1b20092cae09f8b21165a24645958064965b0bac48c4b2b85ca4092586d19b11925dfa4e5c6690cd6272a4e9c28b0cbd1b0e4c086c31319246688a89191636274c830862d08d20b845864b1b8c5a04fc234846b1be63fec7fa8e8103c6279601e938f2341246609f9011222a279409f9093033a2c6c48c9060963702b442088c9099a11a423580911636429c6b381312d6a436431e9342963702b442288c3007a11d430980ad1086235c42391cb099a130c2358b1b0bce400c42f93d1220d2c6e09f8a6d165616cc5d38b1a96571334237802b08d6322488393fd21ed2c6e266846f005636649fe8d8c93cb18b472049c9939219d450449d9878e424a4e9d093063604fc1e2891988be5da2316c2ed22950e564b083c712c90c0e48d88d485cf00f4bc8958683eb11ac878413f964207d409f906108d20074012846b01c60ae4b5c41f583ea198409f9061013e0c0c1738e40860704fc83082df03ea04fc8308469161907d6012813f20c202fc0fa85ef072a00948eb830308de11ac9ae865f0062007415d93f504f61a341ce862c872b0e5409f85ef20c20b748498ce7004a02fc0f782dd043207d4048846908d618b42288275095a27944ec83c713a50e5609f82e120c104fe2618469003a04fc94991f9163504fe720813f06bf11a423584ad12d904fe88a846b21e2085c5958b21027e051c27184cd0996130c237846900565724616850d2e22175c2ce8cc7198a4c6c8a5413f92da01ec330801d004a02544a686870d121a044be898513021b8c38d83950eae248c485891906be04fa595c96d08d611a42554b298dd22c9e371916e964b00c400e8025005e5a9242ec18d007e217258dc52b16352c8623490be96375c444b84b158146159c5ca4b0da17e0c1472049b984c609cc0194759822a0e544dc8758960f5bcc7b64afd80da5e4a57dd655078e0f5457d4af9814a158cb8441af835e07ccabe4af782124ce40824af58c5638ea571c6eb1ca907b60f696e295c31ba4541c6e520c128e65418a39033a06840cc8dbc95bf28ec91686ce95bb1d3c3a58b4095b7205c3a24ad9a79e42a256bc5652cc12b4e81e82f31d612b4674a809f1d592b3e3c99028959b14bc5db8c6728622e4a565c3730cb627a2562c463279209ea55bc7d50da527ce4bd866f13e52ad62519394954f1194469445d936a1172552d005035a38d2551c59b275d2a8620d823508b110b6216832311212a0e7798a391b66069c6f44a3995063c5c51c8e0e95073bcc6f04069814a01a4b7d4a818ad2540253ed05d036f06dc7684a798e321fdc3ac4a7385065f521f6c16b08420fb2530c3e90a71297e0219396865b0e7c196845a949f08fc9604a49873e0cb422c49bd8cea0842435c39707de1162378c3950fda04544de886110d6486c49785370de21d62523d4670941276e39887448eb7009c00b8104811b02340c589da8def1bdc06241138226596a09fc13f0eb529161cb83ef08b5290e0a0806a94831d3c149837e94771b3c14986d29473066c0d08db68d7f1364a5645bb87ce196c23780328177153427485e711ea569c36086bf01765a542dd46ef8d461b3a30cc7950d71185e30b86ef0c3127fe35184dd2b8a) (ReplayFast.packedGroup 6 0x132c01794c3022e00ac0718031003a0094017824d077e25944b489512d4a0f2450397e312e1045e735895080570a9c08b80e300620074012802f12e205d410b83170056280c929839707e6253406e898d04f204f422d898510325a9408986f10a8225d213cc2a701c600ac1cb83f3131a494c18b811712e2280c0ba831912a2130c00e80b1099611b42358375083652c4625824912aa15242c983bb12e900ae18b80e3022e25c439b8319054e130c00e80b1099a11bc018802b004a00bc4eb85932d4a09e4195837706da4c6c1774279806200bc00e802501c6045c4b8873702ea275c2c996a50ae2258410b87e1101a2634089827905690cae18b80e3022e25c439b82a7027e116c1b183a307ea26143f6898c862f0fdc071417581c6045c4b887370632254415384c3003a02c41fb846f08da117c19583170e2a0d8c0ba431786d60ddc22c42a78986007418c80b1022e038c26684cb08de00c42368025005e0c5c406881908ae11342f789712d4a26344a8873702260cac38a874f2b8a4a1c153432b899600bc3be879702fa39aa18bc0e30bde0cac39b83f5062d0cae08b89708633038c08b846908da25c439b859b0a510ad6071813f059a205c4c2428b88de11ac3418656822f038c2378031003a11b4012802f056a04fc18c874d0eee045cb5285ef10021c543968984822f038c18c918d12aa47f44ba8117083a0ad4aae85a90eee1d34145829908de11b42f787150e6a1cb449d925b13090c6615a8317827e038c4c687eb10ca261215ac28b01c600c400e8025005e203440c8817131a5a944c2867507261c740898415082225744b2841907c50a9e3618cd68227044c2d8428b81c611bc2348031003a0094017895905160c5c190898d13021b0c15387e11032205cb5289850e3a19a43aa892312164a4415a897d0e6a25b43438cdf19c226ec31d42b5864226040718317131a0094364957712ba0d74195841906321f0408980be854f038c09f87eb130a4894344896c85172564266828b0d06197c367428b93920a9c1cf80e3099a11bc012846b101a5574230952324c60a2a153c4cd08de11ac195828a83a75bf4838417586da1162089c5a90b5a27544ba40e382260d0c02f80e3056a2d8c4c44113854e038e15a89591312074c3f08343056a16d41cb80e3099a132c261801d004a05d420c886b07de09d435c897d06b6423c390896507a21dcc4a88a1307e24a6c527824312e2255404a894d0b3a15d41c88d890f1e333c14d811312790d6e261801d240e0bbc0d680b086870ad44ac835b130a0e4c4c4889b12c21f1c33081d30fc2277c492889506861f3c15a85b502ea10644b0898901c6133401283c50e5e0f3c4b291c314c202fc3a98a3b06291f3e1ad82a7856a256415389888e3f1c7c5b947c99192593a3e3c2b512311cbe4c4896107b225422d8c5b112a91a0e266801d00560094017846b147616ec36745b592b20c8c4b4435b856a246415a8031003a09ec012868301320d7a15ac26d1312074c15a846f08d60d6c2da872f2302207a33dc74b0e9a207a2e2c6e303d516d64b4897d13021c848bd890910660fac134896086b7133426186b9056a0a1c071846906b6314c032903b21aa1b8c858435b856a2624143846f08d625f433d87210d76074c2668031003a009401786cf13022044409866322f62614b5293ff119e0d6c4928a7887f70fec3318669141110de3ba8409acae52f21ddc5b513310ad626682b50da60c844c4898d12ba26041dd8945121e10da15ac2b5083a282c3e785c5101e262420489688b8b1d3415a836d08de11b420e8a0b0f921c543e6898916ea257215ac98903a60ad440885c48e330bd417f8e8c8b8b25744c285c5099a11bc235828b8da20a2c33dc65b0cbf1a044b645c58e32074c3f08321130219a43aa8923121610de4fe826d12f90c86237846b13a50ad64c481d301c61334018801d004a00bc4b4895d0642171415a84090e5e203c36889812d4a1b1482a85e120dd10264ae83210812074c3f084cd08de11ac4c28719071e10dc368828b0cb61984340867b0eae573432f4437871e1c640e987e1279625941e588bb086e25f445c96cb248e26043348756856b17bc0e982b512d91716071895d12d20c842f7898903a61d34237846d0b8a1f2c3e3871516ea17d47ea4b7592d20c840e980e30996130c018801d004a00bc41296a50e5e1cc44c0859d12e21b142ba90688b8b25744b483210812074c01280e3099a132c2618031003a00bc2e28b75104a5a9439786d113024f2c362896520aa41bc1e585d9205227ec8344b7583a61f8440789850e320e3c77b45c581c63f5215ac74d08d20094017846b095612b45ba82b5012617142e0812a96eb11a423588250d1212aa2e8c36906f20b2a2a0c4cb08da11ac2a092ad024e17425b9c3892c220b324eac46d08d6049c2a4489b8e4a1c644ea468b883e1d4a113c031003a009401789692d4a089c4a640e39136038c163835e8cbf19840e987e108de11ac345865f0d761bb2071c0e30572226a5afc2b901c5226e18d895913122dcc153c985113619d4491929116be0a9c03d835e96bf074c3f0846f08d60d7413f828116be25744c0898d22fe1aecab24b73863624645b1c35f0cc2256400e802500f60264341867d12fa26043908b6296df101c45d4b63aa82))) (q (ReplayFast.packedGroup 6 0x232c4608b5c87eb1b6c04f43d3a01a0fd41e98fd50d4629b437486eb1242078c30993e11d0a4084614941e87a73f548d0884311ae2104464884b2b9200f427189430dd602d423390072c1215cc60d83d311a618f4350869f091e122c03191ae898700f427189430dbe175c1c9906088db11b46f3448390ee2a9a237c2f302d111b6176900c886f1e9483041698762155c0f4943f109e21bc446843702d111ae9f688d488d34f1ca869608889b1a8c277443d8f1a1794b409602887707a41414437801a0b4a20dc787078110562a685d90b010fd61fa8fd488230f3469e440d8a125982204c01d2412135c0518483090218942ca85910a41100634e8553076221dc27643ff8e9e5d821fdc8d511b2232441d899a87ef51c42ea43f18bb25eaa1f5c5d707250f3680682e107990f962ae953a879b40341e68fd487c7068c9b043cd9ff20f8c17683cd09ba01ec53686e30dd618dc9e6940f2412146c25983e50d461f6c9f086b91852502a1f2cc27113e409a1e6c6e907ca0f346f68ff10d4650c4375861327c240821f2c3f10dd2138c536862b0dd60f9435193e11be63fd461481e3283e3a121f2c6eb0dc60fac6f8902707ca0e4a1f1d00d1faa3fe4176900707ea0fdc2718de712864a3c37585d907c621021e6c6e307990fde01a8de687eb1b8c80743e391920f8cb5a43f1806a00e46f143ed853623ea1f5c6e31fe50f8e31e83d3941a533480843cd9fba1ba480f43c9803a1a8c05184dd139e4ff21dfc79527c50eee0a1806a872b0074068805100650cde0d59254866b0cd419b882687271e9426e927b17420e3e26788d0871707a4279819328bd0d7e0728d5286b71a94a0d8f5c8687154c928432fa4aa22dc2b68ac886570f3c1e68a34852b0e14338954a851f0074147829500650c9e00e931916e2100a190d3d523910c660c58f0e859b19ac2d342b587aa00c2153c723234902ee0f280ba85170f644e042838bb25eca13cc38b1175089e5ed8ed0844b138cb6494ff091d087e14386d083eb3c6c79f417586d24bd209fd00d02663cfa09ecd351b1235048d48d10822f0dac1bb845a81c7421c6168e0c816318ac30c40318e4a0fac015d5cf0f21009693186d2803b007409f802b01c625a40128803130a1cb41fa83632d45009600e813f005607d44b4401d803a038c266846f08da1f8440a880b04f2009431e86cf01620e3c08b83390e7200c40ba898d0d86103410f87150ede1ef44a29247027a0cba10fcc4f19c20aec13a868c82eb18f44e5827107f500c608b802b0061045e00e80e31016263405880250c7a09e400e80e310161f84206811706861dd44b086c30cd2102208bc0b1004a1f8408b896102ea25149238669297905d613c840d0162009431e801d01c6202c3f086c312ca19a43de94bd0de6248c485864524d60a0a08bc27901621f844b083c7120a22e444b888a8163007407188151309009600e80e3102a00944c2402f8e721c52012c025130200bc0588279003a038c40587e1131a25844ac840d297a244c4958395110e49ac4d8895c816300bc058874f003a038c40584cd08de11b419086d30bde1e6413c80e324d60c9c1ca9028816309e400e80e310161f8401585b506420d0c4c689610d76101c21b403184d216d2017c01d01c6202c13c874f0e7211bc23683390e2a1df4195876f0fc211ac0178923252226344d087bd29a62572017c0e30e9e1ce4237846d06721c543cb8279071e1f8423487570e3a479c4b84025803a038c40586610516260200ec02b12d202c40718031003a009401796a502ea04fc3d280b101c608942cd897108de11b409f87a10f2e045c4b08383044e0f1c4b2833b07da487c38a8955131a1d443a58975043e2612113c0e301621ea484742258162038c4a882b5027e1ea43d2811712c20f4c847411781c602c43cb87a10f5200ac237846d06721c541b588c5022e089c112859b04a23072112cb470382307208bc4cb09860ffc92e41138eee1cb49e240b18226045c018802f003a0094b52802b12d2130c05880e3100e04fcbad822512c20ffc1348318844b00ac4b48807027e038c00e84c30162100416682250e5a0a9a166c0e3003a130c058840106860f1c1ad42a7805625a4071846f08da17bc8148715078e1df44b2411785be044e01580e308de11b408b8969054e1d2c39682b5027e17bc38a89bb0f321df44b2835f12c20b34089832f84ea25f2166c2bb16bd044e23680e3054e1cb415a813f0e9611bc18d85ef0f3226ec404898d005625a438a876f081a1df44b2835f12c20e74018802f003a0094b5281130f7e251c91c8945110a2564197838b0ce2460c21e82a112aa089c13e8732854f00c4017801d004a5a9401589690636038c4c28805027e08944b083390e720a9a112c02b12d226141c7880501c60b344979239230624144aa896507da254411283d308750d7e1e3908e86bb07cc114435ba10e423c29789ba8687038c4b2926b2eb10cae206840713c50c6604a835e862f0e3c10f4117822e0ad60ba8978822f045c07184010bde00ac09f975b01c626ec17742a787ea208a13cc02b12d104f638d86650ead045e08b85ef006200bc00e80252d4a04f40ba813f01c6132c237846d0f320fd4943898d022632ba0bac02b100e25a209ec02b12d2038c3d1872d027e20144c2411781c6) (q (ReplayFast.packedGroup 6 0x1cf46794919878a06cc0a9871b0d760c4c70c4909af16470a38dc3c5036638da181d41b25922e1a102c4c7060649120d9c90902a608142e284e305da06cc953950905be236441d88d5233646a40308799257e2444a278d8083670bb40a982050b8a1c6c176806109c654244d491a911aa07748cd88c9234a169c178863d05be1e640d989112f025a3a488d3c71e1906cea9a81b32daa243e26791c30dad1e669e38f7a8e37018405994630e361f3c6c7471b89c6542446c883b0bce1c6ca2787988d57159c35584d4840b08142bfc2ed1da10c4e92288d91076235446488d71182179c02d831300725944b5a84750102144cb90420582a629b42e2890f12120bb49538d810c62138ca8488d711da236441d87db05da016ca27820505d2423a102cb810a1a179c98084db014206842bf89970a9613543558f3f09b602843df8cd5040a3032487c2ed05be218e03290ba90b32164a3247c780ca430a0d9c1b3039253f426294c4878b0f143e38e3d09c6054c1708e372a1223548cd8da529764f1c70347c782a61f1c2e2886305da45ac37182df20e1218e2f384e30c624a9c1768b810a1a542446b88d511b223b48cd883b2602218ca5d92a71a2239ec02d944f257e39a2431c4e32a12236441d8d971dca3f2c02d944f1352518c7ab81dd2a6e45923e3c5c502a60bb43e3924511aa466ca5d8ed08f9f179c6888d652f665e040ee813d2a6e348a3e3c7cf1dc91e663e38eae85fb2bd417e43c582a6243c1e287991c7e3274488854d10c64912488c6e31c01243e1e287991c6d218ea0e88d68f33054c3cc8863248a235416f846705da5284371906c90c70bb48a447bd80ca43523ccd139193a16e63719056878b16e4271846702a638dc3cc83c50f7a394c67f95090d3a235ca7c95b51bad1ef60a987bd1cae32743718e048f7b179c2719443279a340c2868c9d2a12235c47693012ac233aa1e2c79902a616e471b85e7014629b402d924511ae2364476883b289e1ef464e84e3248a2354464958b0a6a016c46c883b289e235c4768e3d0bce4f34286930110c60f140d0857f0a96535c49148639b76218c101856925f259a4a3c486385d637223decbcd1cae37049e6850d0a3e149c980942b1bb615a4a0d479982a616e471b890f0f3216e471b87bd1c7e32740a98e3f2f02218c3718db490c7054c9228e3f1222235405184e3009e246403388631246080c9a580d10c1e00cc12c96f092471b8c6e349199c7e1b8c677491185d63832487c5e70e361e6670f8c9d0dc637da2dcc7990b72242617691428b73054c2dc85e70b8b0bb489b45b98b8a4dbc2dc82df1b0624163718d448b8b241427084db0b89241602d80a309c6054c48286311686143417691372a12235c46c88ed10764c04a278fb3040a3cfa482c2ed0b8b435464e85c491a33e643718f6e919f1b8c81a479982a6233c2f382ed01661e6403248cf82a61c6c17687bc8e375b2446c883b11aa232446b88c10072205cb2884750a261c6a45dc0a30cae2f6a45cc6a327bd22d60328ed08e431c84780489b80ca3b7a44bcea7193a40ca445c03f00c2513c0998839106e57bcb1888c1122257523bac0610eea513a10ec061043a513c4ce883712225942442c5eb22991ef65ed87bd00c921de2f091e48e6b178489f44338e6a4184219902890673a9ca218ece902f016c27180392d920894a8388d711aa04cc46088c92ca211d4246872728f52016034837e882310442ea47ef836603444d2906c8fdb0c4436a47c7a35226a40ee87c68f9f01842f390d52f025ecca3191a91eae07748b295371f9516e6254804100ce16e454a85fb29aa24fa3e3cf251f2e54dc86447478e8e1d2424547c1ab8e4a1a3dfcb812f6a4de23decc9d1b2d1e8e35084c08627016c01c95072d6a020445a8474843b4a1410e83128f33456c64e8ed88f230064a7447558eaa33c23c7c6a30f1e369c48d946311aa390cb64844d0bd639223c7d6ab0c7a08942f585e11c9259bc72147798b621cba3bacb0d106d1d5e0038cac8eab06842c2878b170d1cf60a9924511aa23242f386a308e212b454a85fb0c021f2c367863d2d6a33e239ac42f23111cce37191388e5f57148e084d48e431bac794471d8266541a302c47508e61c9c28786048e37016ca8396b5010204e4301828127fe1b8c44146f39b161b8c6a341539ff2328c0a943f7899e0fdc3f7469189c602ac4a188410bae5ea2208c7cb0c02566a163c4a9058e011c318965d04f60b7450143d38e9e1d2c34841539faa054c1e943cd8b161ae20a9c41102a60f3200ec01d137101a600e80688de3007458a449d803a12722cbc01d0b2d1b2600e939e8d87007439e469f803a4cda094c01d0251081600e82048d0f0074b164683803a471224bc01d092d19a600e94888ccb0074a2e465f803a31da32bc01d12b5186e00e861a81130074044463b803a51fa30cc01d284116d600e8a148b6300743bc45ad803a556a146c01d0519165600e94de8b2300748df4575803a46e22a4c01d24e1135600e84d48a4300748b94033803a00ca0a9d4432019040600e8047095218c4160852117c659748d6801f2c2604041cd81528a831f2c2fd452189522e42276c7af08d91336383901888db138cae48c2d174214342eb946087a71ba480543cd9fda0f3423683d305c235045ed83048997) (ReplayFast.packedGroup 6 0x1f3c27782ed00964a5c064803f1da11f3e27792c30092012c17692971a46074e0e98f248f7f1ba403147bd8dd24552305c6ab0c1513be0c785c4878b012479f418f85be1e6437484ef078a029c2448063031e1e66176905c831f063c3a4c2ed1f65063e176818f21760b469539142831f063c06482d10386423c65683b1080221d443888731162233442988db07ba4f1cb048ed11b0245248a5913d17f65ad2168c18f01920b446b28eaf05d2423c65683b1080221d443888730f7a22c446688db07ba5ad4b0490d70c7a021486442d18192138c23380612cc63594427803710de53e400982d117e91c7636d90748d4300dc2f3871c89df01241768f3e888302147a1443b863e570a1fbc11502762184485921b2aa10f162e282df0789074e0e98e68878b0124176806507ee3dec1e28e7b0dc65f1c7e5898f1f850fde02482e9211e217479f403f807e1b8c0308467278e213c42888c100262334aea847504aa169c3748bde878b3bc49ec8fbc809347bc02443879d623acc1f28eaa844f0bcc7cb83b102d2477486486970b59077e0ef83b1030e05820e9c6e9007226749e3965108ea2144393883b119a0fb4ae141c98f4a539c16b40ff8dd6366a024c2df01fe0f1402440ff81fe089c2718489070e074c26d81c905da0fdc8148e971856054ca8488d5257e2cc47bd43f78dd20e1a0e9c6e905da40ea07fc2df01fe074c1e2c2ed09dd0a0e374905683a703fc024c227009243040538489078903fe11382ed03a603fc03084e309120a0c615874881ff0b8c03081d30db60bb411380a109c6122484790bb09b630ac9c592bf02a60604a849463135246a446a8fc303ba3f2c8cd88c9234a581c178853507ee4b3426a80ff1f990a0e374903a83a70b7c176804920e2074c053848900c60bb4024846908d6580c2f2828322d9089e16f82ed044e13bc3504227888210ec176822688830b7c03082ed08760124271848908821d260a99509135246a4a3188d503ba466c9e387ef0f311106238848908811c6e0a38c0b25751a8621d84710092029c2448063088306f40a384ab14bd10ee16f843b05da138c053848900c6054c277950929e601942388d110f9e0184a318d8e88770bb421d844105be13be37490668883012421d82ed22a910ee16f838705da019421d86e91d2d10f6b9994dc88770e1c17684e30db60fbca7986e90dca582483a87bf20d90fbe3748d4c870f0bb4024914285071d248af40ff8a9610f2024c0a709121984031804918d2138461590bb014e12243308063009231a427084c70d42089c48d88d52d9244dcb0485e5227a13bc8a5404985be1a8405384890cc2018c0de888b00c20e1c8fc958d098e44dc024871b2d92175c087891b106e22fcaf49651025a143412880ff02120fbc4068397088101268fc84c7037a56346a680491b1e1bac2778d98809306f4ac6804908760a0c69a81dd01a24d3238dc03911ae2354460919b1192594423a91a50b4e144c539438785da0e1c44586a121761c6c82e846922791c6e26d852f01421aac65c871a870f0e1c89b488b814e12243308063037a222cac688b49117029c244866100c630ac5f490ba90b3176476646498d561de43d9864929950b26a1b82c91df51efe3a490608eab0194747474989de131c8fc473da5d6582238dc6310fb61efa386c56709a91a861c3870d0d4110060ca84008e1b1b8c16f905c8d430e1c8a443c59856018a1c3c0a7091219845f4806286271b8c6fe420588be10cc542410185be0404318935f0096137c5a1850d02a60bb4a5f8d81040a3ecc0d986e31e1906ce02d81b2840b016c7ab8fcb036700dc0998859289d040616f8153020247bc17681b320ea35343ba8f0c836742ec3718f571116365a080c2ed10c63a5c3718ee480c70f140d9820500c6040471d4063840a054c38d83c5036638ec031924485fb1d3406897512386487ca7e85012f15018e03188d50afa38f2031d24500c602446d2406385fa2bd403142fd9b562f6c70e406380c6369417e88d51192235c2718a6d070e0004189863d09161d2470c88c108ce38e45dc95a7091b1a843024313861a0b049fa86a306250e1e160830d27ea1a8c2718a6d091e18f4189c9e91849018e6d2806305fb3864bc08dba80c70bac46e887f11aa232446b888d10de01ec2f382fd001200040038063062637dc704966b195a07746e5860f2c6e4d2a189c0dd11ba21fc46b88c1115a21bc2f384731bfa3834289842f034232b41188dd1070e4bc49a542fd85820c349fa86a309c629b4246848f0a6a18f434686ef02261c343e586b90c025e92102c1530e360f140d984e305fa01841028cff248a4fdca88946311aa23640ee8dd71c96232441d85692b16513c29a83131b7d08160a9871b05fa0f140d9820509c61cf468086a3279a0bac28687548e7b0184271924527ee5444a3188d503ba2324ac585350afa3764726856928e50c4e2ea89092889081603083131a0246a4a3186a319d633f4102857486271aec922831311aa38742bec6a312350bf638d83c503661aec0a9857d19fe016c92288d91076513c6df83131c360bf4728457d82a61c6c92283c5036636941e281b32446235c47681530e36179c1e281b30e7a38f405186a3279a2e1ca0d850d0f1615f239ec3c503661cf40328e1c8e7b0f140d9871b1232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c7778bb3283d1e3e26e86830ac6375c5d5941e8c0b2f1ca0f8e4a8afb0b8403184dd021e085c53680130dd21b946cf8bb120c21a0cb2c83c488231a8c26e80a50ac61352031c489021e085c03186db09c2004c2be8e47021e181403080130afa518c726810f042e1814271950911aa46a4009857d082215a46ec457d8912043c10b8063002615f43c786e91bfd1e3e2be860500c2043c009878e8afb043c271950911aa15f4302c0131b4a004c71b8489021e085c03180130f7e1b6c71f810f0912085c03184e32a122354464964f0cc201ec25985e70c0a5a3431e830b021e085c2f395570c022a523dfc01327d218160098dfd021e122410b87be88d71b9472c410f821e0b843e3410f802637f40098e3d0c0a1a8c087801308d618ac9f086eb1c8111ae087860500261ba457a846a89831bac6d7446b95c60f1626e88b883074824029960f03065452181c0a30091043e08780130c0a38dc71e8dfd08d6004c37596091c82113471c4225aba61e7c3bc410f878a1984009810f0a5e181435d848902a6138c2338e371b4a37f45df8bb91c322ef41038cf9044a1bacb0496c91c72390426080851196521a087c3030c0a0f140098e371c7a37f423486a3279a38e45c382eb089a4ebc3e8810e86070f1430280130a5e1f6c71e8da5177e1a8c9e680a306050f160098dfd0dd20f122a8c5d92ebd089601c805b09c6119c46b88d911821544260883b2ca211d411280810a26143c486456d8ada4fea302c6050f8d22b628d93cc91171574b0048838a16231400cc0192c15181600988831c7d130601c88c10aa2594430285730981220e170801306251c36353870c90ff1a940c145bb8bee072411992a0851f0a3c2dd47a39c9e195c72445518aa21e8a43bd2a907ca077429a9275238d104646496070a6a466c8e381dd082121ce271884f1196235cbe148718db6417a2c2c19f0b0921be83490032079218e3cd95148eff157405194f729aa4d142bc84d5255a1dfca8d48598dbe3962429c7eb153d180e2718841108a232441d88c32c9e4cccb5b95b316ba0a041c886030e4e220a27ed51d031504e601a805b09c621044228843119220ec46b964f2b1601fc93b95a109ee045409c82810bd60a8447488810afe486c27e853690a315a4bc5483d863601ec53e48179dc61b7c77047ef87aa29ba3e7c30b07fe50122bfc4670afd1f1e0098e3c87db4684422883b10822324ae489210e4e0fb4999448b8bae138c76b8ee327b217647338edb2d9a1f2c73c848b0d9d1dd67709157287217648b047498bae138c76588590f96301c3778e75091718f4247848b000e14d4ad881dd0ba51a8676994390b8b44e42ec913e8aff215c46497ca8a2b1e5440f4345908622341a244ef8e7e14b2270c0131c7d121e0518d7f1af62e5c3758d851b021a8c26c8b870f161e9c3cf8d530c9206a43238d7c88931f0463643fb889258221f7c1fb2a090f160098e3a85c74e4496642d1863e4f9a0e9c4891496054c01a84e3046213dc2eb81d3267d08c646b81d390864a3a0dcc9ad02a506ce949801909be0b8c2b1939a8093012420441998dd63b52024c04d0965004e0248013031f06e426f8dd2816f1f1c76c40498b8a0b7c0e98049014e138c244818f0462589405b815300c6542459288d5233623240cc82ed1cd10666024946d2d06244427093c71e12199478740b7831e06b40e9897f098a0ba4a29908f098e08c4b1280b7009206647348515034e59920ccc1b30dc606648a44231816e4dba0cdc6e91d1102de16f80a70912074c168806309c6054c2f384f711ba21fc0c78231016e0bb4174908f0336179c03d8ed1253e077496d8a7c816f0bb427185e709ee2354464919b2d0602dc9e39074816f138c2f384f711aa2324b0385352336018405b81dd28da4f1c83685690baa1f2c54142d1979e13ba0e9c2df03a5087606c817e83a7122410e818f03a6054c11882ed0d420fba118c0490dd20bb478641d380920bb436d82270dd2353483a803703a5089e3748f0c843b004c053848900c60bb49d88ed10026029c244806305da417437193c723362354b0486eb22920bb40f5d14b180e44f20e9c6e507f64184b048c0720d906ce786906720764f64be3899520d90666375891b117e2354b8781019e923d64b048c071e9d013690487db0c622774243401385be004c3cc403f83d63a5a009c489044e054c01f801305d20bb4847842f0dd213bc174908f00b601ec2448153078a04cca278199107a21f411885e12286013453684df014212240808631227a32e4979848680271ba427782e9007e122411381530ae20124176908f0366004c7788f971cf61dd410e881683670bb418d88628027016c244815308ce074c0648037026606cca278931107220dc7578013119257bc28b825511f5074e02481d2807f1d2401f82ed0dd20b446c0403f8dd213bc11382e9009612240a9831b09be00fc1768065211e3594867842f076221dc033944d0582432404a80bf298e293c10c8a74807f15fc113848902a613bc05087cf05d24724427886f0dc652cc064888d03be00fc847907f0cae422a3e7c489044e054c8e4919b11aa213c446886f09de012405082e903be423cad086e32116195c78e42278e9213bc8ff84ef09be028402582e905da4a5c84787cf1d5e4f1c8c982268f9f) (ReplayFast.packedGroup 6 0x199e29188a500c612240e695fb028e054c0c289e08b3f018403184e30dd2199c7a94585897a14bc0028199008a018c2cf870306a216143504703a11e06a489b46a18f7a018c244819f0326054c0a396db13c1167e25e83d300c214bc002819900c6138c2cf8f490ccf00eca1796628b3f018c0d28f3e897b14bc0028199097a41722c2c63109520b042bed613013112f603193d707a714bc002819920ba0f4c2978005033245221e9c52f000a066425e84a90c620b041e9852f008a5a4c76844bd8a5e00140cc96f4879b0edca9c94fc8333510c0cc83cd0916417a1e6d4430c6e0bac1e683c5097a4184372905a897b18dc1e2945700c615f484d81a30dd21bac7aa43cd85d6018c1e69029097a06a482b44bd8d46018c33380ac879b0baca21857d0dd244d403181a92119066e92c81a52ec506660cc8637279a510c26c819b20be510c9e686370dd23384375951727c245ba0cdc489078a0bac0cd83cd1d1e1ba43d143cd8d460f34341419b878a1a8c0a9845f08660f3434189670cae17fc54385eb1da906660cd905f09b2018c271848905d612f40cc8152897b40a435193cd0a1a136431b94b7033a21a435c878b0b0a3a4462282831e0d06660cc8e8e8337510c0cd848b8dd245120cdc4d905d6122427180630336066423886e91065066610387030331066e35193cd0a1a1364a21863702a6066c35c878b0b0a1ba476b419b8d4613649e686370d0614040cd84692b8a0a0a234c6a30d710a0e9e6852700ce028c35184d90c6e01142d887b32a724c4412d97410b2a03e413d419b89b214b439b86b88333081c34194390e0a563c2b74005833242ec0cc8283033614bc819846900c202cc03184e309161c8c9eb9663109e210c44680ab29ea001479382d305d60eb483f948d03223e62245c62b09ba0b0435187db27ea1ae43cd87ab265a1c5431584dd05d60f14031857d0302122cb0186eb0bae424c2cf81a30a3a1c82245c06305e62ea2234c469207a30bca0f8e8888d342f4160862b0fb60f149fa83c90dd63aca0ccc199091622d40ccc28303361984297806303c6018c23687ab0f4a1e6c2718489033241842348e99185a22142ef8153287241ba234c7db13fe3a3a0ccc06308da1e940cc83138dd645320ccc06308da1eac3d2879b0fb627fc0cc428386260a0c86a90c32076018c2718489097a3abc23490c927ae190e0cf81a50326054c79294d91f2d12f6638852f040e190c0a94283862640cc244819b062612f40a9852f050642dc031846905d64f5c302c1a9034a064c845979d1e2115f69eb806285070b0403184e3091215f475890c50c0a054c77d943905060fc48654605ae2e018a2bec62b0582198424493f5097a054c1038832897b018c2718643216d0c4e03184890626019425e90671d2e1814bc28152897b149445a831380c6066c33081e303360b040318489062612f48348e9910de054c61c8efb1e1d12f603184e3091212f40a986a1185912f603190030e650c4e0cd862b058214bc24493f5062611340a982071d1d113603184e3296e30b2189c19b058218ac9fa8063016a198429784e308ce12241898153040e00f47658bd9185a4684ae48573108a212c46988c309190c4e175806309c6085c80186eb1d9644ec01e9089185a175c5ab96670f960bc4540807d1f59066e0cd90b903360c4a141cf2717c2081c730419b83360a0c226848b8a4a4172226c06303c6018c23687a50a4a2a0a141c19b091614bc031848909ba13b423687a5050611346248e9520e640a483080a3040e1a0c351815308be165c2c78433033a12f2226c06308da1e9429784890afa11340a987a38dd63b8c67182068afb1bac8b7444d842e018c23687a509da004c2088eef2b0e1bac4218ee311ae22ecad091628507018c23687a515c1066e2be82830afa066c031844d218240e4175907d0f1f06a49eb4775834a4f5a226c0630dd240f481a86e520c211341759037205221cc0d493d28afb15f40cd460580c60b9c83397b1187206a47bd87571e1915f62be86048eaf40a40a396da8c0b078c031457d93ca018a292cb2b00c50a0e81d86e9219d066e29784890506054c0cd852521a21ba481e452580c6138c29287751859149629286e91d311496022848900ce5ae4b9382ad0a4a334c49380be8a4b50e403184e30dd25d2c837419b8a5e066c245c03f0dd214920cdc19b091631bc1038eac8917066c351806309c600f42608ad11dae1bac1758ea1035202acb608c2d1082211428691971192230c245419b8afa066c10386e9185d15f6351806309c613043748e911872397c175902903525144b6095870cc6143442096cd232e23247368757091d1306ae2820685070a0c26045259136433a260c4c121711386b35842f03ba546419244c180c6400c89a428385060c4e37490328507018c801828280c7004c9118062830f13745fe410f8a4a526a031c013062613843e380630ae2043c10b8013030e130457a82e1078a0bac219845f12ce195cab98e010dd61e8a260c2e10dd2061c0878013098255cc70044c1821e085c0c3806310ee195c175843308be259a0c3c6a300c6137408780130afa2bd417083c50d72061c2608d9e830f137457a82e1042e0f1435182eb08be10cc53680a30d06195c2cb85630b1e18140c385e11601061e3c782eb042e)) (q (ReplayFast.packedGroup 6 0x18c2718489007e0c6c1f781e31072232c11193332d6e267cac5964f02a60e44140809f022a0a8427e82cc83c70b44031403f807e03fc03181e305a3210c8d041e380c6138c41c88cb04464cccb5b899f2b16593c08a83910502078c81486030542324c166c8311111078e03188cb1072267c1f6403f85ba018c05b84ed01fe0bec01f40ff8642018c07f80b303c60c1400285251a99078e17080ff000a14946a240ff81fe074e0028d8081ff0b8405b800503a603fc21b8d4e81ff018c23687a5000a1b8c07f41d3816e018c23687a50a5e137427680050912074c5c58d07205241840518683283e195c2b18589095e3524694920d0bbe27d20e9c06308da1e9429780050dd21bac6ca81419a262e9ca0f40b7816e05040e990b70a4a018c05981e3060a419a0f1c0b300c6138c0f1809f059a4ccc49688370cc61f22166c063059a19c426541e380c602d40f18c4305a2037491342d183c60b9c1758abc83c71ba40f141d380c602dc0a082d10302074a168c06326c214dc1688e92828302dc059800500c605046b083b508970b8418243b580c600145958d46828302dc0028d5f09c6018c2bb82e6816f0ed485b83b51d4e018c05b831b028214dc24484e32a62054c1da854f0326060427b96090bae1814225951f049a07bc7c9454f828208c4031453780c600d402d84e319924d8442088451086232441d88d72b16593c93b807f2c120a041c8811505422204485921b0a6e1bd42a7857f0c890ed605b831b00c60ed40a0448da9f6018a1f7c0632b0e33243014141816e04460029498816f050485b814100c602dc0888141216e018c24684e326c2210c46b84f70bae016c422883b24ee0a6442088c92c9e18f4ac585351992050424495312c1217940a9857307de435c75790c9010a43522b9c4e31192562c29a86e30afe3a2481b854b138d0fbe00284891d4e4c841f7426f83f6173c13785d287df431c86983ef21a112360a08321800a357a0a0c14100c60c841dad28f29f6180a190c06305f71ba41f641418282018c00284e30aee35ea0a0c0632b0e001417d81411af50bee00282fb076a0c846a243b580ca3442190c0630dd2119c271958710825b0442188d72d9215cc42b803d11921d1c42288c3016a12320a0ccc90d4102de19080b70b0a1c84297800500c6138c244819f0326054c0a0803505d6190c09b90c88283013c6858b8f1a5a028c0f780d12db60ed40a081490d3e1bda2c2c5850e430bac861458580c606941758f24816f0c842c280b68e071c0c83086e520c91c0e37486eb22b1161603184e30aef57242bb8c2c86430c8417590ba8643001424484ad00c60c840a98585037e289a2c2c585016d1a861f686028b0b00140318c3905f60bac69144a99a8e1bac6c643d39a8e1ba46c342fb89c6018cac3884111921d1c42188d7108a230c41d94512d82016c41582fa8643400c05bc2eb016d0ae60568062836f17ec5164111835241e2002c063091200140db859f05721a841e98321022216140a98147013a12a438143218b3e0c6c0db800500f6018c1908a7c8e071b6c0db91428d430f4c350859f114a06dc0028063107a44dc79f919d26e91a860db80050db6450a1e9c063036e0f4c2cfc1b7000a130e371905c889b45540d28f52880339a40d28ed8836f0b840db4321a7a656920dbc6a1036e0c84a2b80052066130c03143218b3e06dc002832105d6018c200844d0dc640d42dcc1a92051113616082eb0cc2018c24486e3205206a40ce81531df6078c748440185d61aec03184e309121134371903520521a7439e80ad080240dc42188d111ae5364a848152889b0b04031848905ce1b8c22681531df63a3a190c321036e018c24486a10e0641940cf81930352054c3ab8f788643001436d83210db6018c24482e72b0e1b8c42190651d2a235c922960900ce054ca91906a836f0b840db80050a5e16e4a2186a1279a18dc36d8c490e0b1b7ca8b93e120c116e60db8005086e1a84819443780c611b437186df086d06de17081b700c61c140d285b900091c1600286e31e091c0e36d8004836f0b840db859fa8860014153c6db0dc6416a0dbc00500c612240db81530b3e0a9c01d80a91082233c8cd800508ce1a84a5094bb206e50e474446a18dc60012190c6e320710a9e2cf8320836f1aec03181b7128221048cd859f0d4202cc15346a18b3e085c37188968b3f018cb6086e32d5906de0db83218dc63c020dbc06320061b8c783400580c61224002809105c20c140db83210b3e42ec088c2b90222054c333c2dd033a423a2cfc2dd0e05161610b82dd1fd10c86031800505c206dc1908523834612f616e908e86435aa400241b7800a0b848a4800505c20ae418d807b00c612242c281b7097a135c088852302a629f416e972b06423eca1e9c09107a506de00282e100f6018c27181b71e7e00ec43480a90bae210442197a910e644f22c2c52f000a0b8424484bd0b0a167c0a98cb905724cf49c2459f8b3e0014320c2e1226d167e03184e30c81161600282e101220c6c03d8f3f00c600ec05488431082138c43485d70b0a3b64bd4887322a116162eb85d914fa5ea489e44bd80c6001404882e107a70c1485d4199833e065c7a540058a5e00140cc905d097a0f4c29780050332018c2448585114a167c333908f032206740a992011f65) (q (ReplayFast.packedGroup 6 0x50206fc48905c24d2417590651e0e40a40d18cc880ff004c031848d08990136297803b002600fc0028063091201340d2807f211e056409e83e280ff1bac01f86310076018c009803500b6014c271846709b21a8c35c81110f164a3c98e88491082211414c83231162232441d964f00fe18f434686f904f6094c41381b90346037c1ef41b99e7222e47a141a5809a018c009803505d602ac09ec03f0c6214bc01d80630026016c02980050912211441d927705324fd489b813d1da1056602981419e9239a45f9813d89ae0c0a026c6e9007e0014244804c816f5dc47e2403b80c6004c0598063016e06a401d813d05ba548209ec03b00c602dc0d4902905d6417201dc03b149a018c05b81a900761b8c175909082733d5c36d8f52820317e412540b78a5e00ec244801309c6018ca9881530ae2016c01f8cc926c214dc420884504621b8c37588c9107613dcac5964f24ee175c29a863d05324514318868d1da645248a685c50ebe21fc137403b8026018c01d80b3816e4a3a01dc01300c600ec18d82e10a6e06a425e403b8076037429786bb0912004c27180632a62054c01f80b30cc21f6c080819303520444847813904621bacb0481eb1f6504e662683cd1ef5044600982eb01c9040600984e300c654c401a805b26c214dc42088450462232441d96092b16593c93b807f05020a741fb40b3807614bc244801309c6018ca988153007e00141d780b303263b44b7a83af189a05047bd40b380761224002803f075e018600980631992450a01dc4890026138c031953102a6016c01f8061007618c405981a526ea0fc4bd58841108a211c2f29197119220ec8e5964f24ee18f414c868d02023b448a58085227904060098063007e18c424484e32a62054c2b893cd09b21a8c28681590e620bac35c82a10e921eca059c0610166122400984e300c654c40a98571032606a408082eb1e2904067868ef104621bac08040b38912004c27180632a62054c9b08537108208c437588c92c12593c31e8e6308823cea030c4890026138c031953102a615c418d82e10a6e10040d2819325ae07bc778403b8912004c031803f000a00ecbe9804da926450a01dc063007e004c026857100764f3426c850d05d64a3ca7d88470336399c8e582a0809b1224271953102a618dc01d83f12fa65eac8af8edf0bca07ec8b690090f96133c56f403b844e3d4a009c111000a00ec01f801309ae482400284890a5e01345c58d4d0c6e4d2445686a327d50136031804d007e001437581d30c6e0f14175909327ae515c0d18d268027004c002803b920a00146c140138d760014271852f002613dc01d80610fb6360401f8005279a13640598b9d095202c4a9c40b3807e001424485e504450186297803f000a12241e985e5044635343748d928077018c002804d037200eca7a8691108621cc6be4013809a004c0028061007e018c24488d711aa210c8cd88c9234a471c2d382f103ba18f40598139015a53d40e6813d116e243c19b413d9a3606a4690413991aa466c026800505d64f1c6a640b38166054c09c946303c60bac09e88511b1d078e4a0968b1a4105069fd856d098a18fc2808639268d03fead08d8e809b013418d8a7d05c2013601f8053000a14bc07f84d7009a03fc002852f1a8a00fc2448005269218dc26b86e30dd6360c45c814081ff018c002803f0a5e03fc6c484a907a6351c5ce8d0f0de64f3426c86610fb602c424395390076348207fc52f000a36040028d45007e4f3428684d90c6e018c27180ff1086235c27b85e503c6211c8e5800509121b8c1118d1f249a360c68682a18d461a0ca1486b8844713649e68637268e147c2938b991b0a360c3ed80b10e29012626b8048809b34445d28d4d01461b8c3748d97009a364a0f1c00505d636020e6cd2f032628020dcc0051a3d03fe01f800500c603fc0dc80ad039a423c0d481a30322362469192011a5d07362448063000a00fc0dc80ad0a5e53d40e694571af600146618062839b136402984b91a322e0c6828d1b014a06a469080490dc634920dcc0ff0a5e00fc002806309120ae41758d11174a35343718d9729ea348c0b38d89032634bc9fd83cd098a1f6c312934681ff00fc0028063091203fc09cc153015a241c0ce977d211e54949a440ff80c612240a98941000a00fc15c819f030a34bc1758d23039a362201fc0ff007e06e405bc063006a016c271846710822114421919b11920cd441d91a50e8e593c93b831f0cd62cda01fc03f21760b8409c8063016e03fc01f81b909c62104464964f00b6211441d92770cd614bc0f18e891d5a1b8c375862b1d620f1475941e380c603fc271884311ae13dc2eb88411192562c02d8035108a20ec03f811524ee0e44b27866b050200fc05b846703c6037409d8c7510c2088c48585ab0c8a182442b41e381fe138c42088c9016e018c42188d709ee593c02d8845107649dc33582990c7a00fc002848903c64c8415041e3814613742eb80350d461a0c0f18f212b8a50342b197711f290a8681c86e321a104e603180ff09c606e442188d709ee175c42088c92c9e016c422883b24ee19acac585350a5e00fc05b81392b4217ac3718387044742f40f1c0a30cae1124a0f90c6837303fc9478062807f018c01f82e7030203fc01a84e30912078c46b822303725b2201fc0ff016e) (ReplayFast.packedGroup 6 0x1341378281016e3afc09d8005044d04ee002945705d6421c19b8f2e824b1eac3cd9779298504560c581911dd503863a186d2817b137435c82910b3902de05b804d000a18ec0f540b7809a09bc14080b701c2001405e832528ae0bac18493d681c302dc140804d04de137405380050d46028c34185ad0ac61584022863b01c20bac84382c3078202c422f811528864f344fb85ff0b1616345808b0515e22c0c3fb92fe822b3fac8568f8d216a178c8f240b7809a09bc0028115016e3ff435184dd091211c4255896b0b5a001415c8411041a28f40f081e51ce502de08a8281009a09bc26e80a7000a1a0c45d85630c760bac07090870586561c4208847232e21f488680b71ff9045601e8281009a09bc0028bdd05a6507c31582c1078a0bac058845f14a20c7ca208ebe81c313743418561078a188c31a89fe816f02dc7d286e71f5502deaf1843525fd021693f92b0809b00148268005009a35ca038c3652ab9016e2e8963c809b0134002807100b64a64887405b80b6119c35d86612342134ca1895c91082211414d8727119220ec9ff96b70922593c08a84f909d6238c46f88eb01c223dc303861480e301341738489064a4d2400286a3170e1e6c3d588ad0fb63244893404d800a35cc0428571009a001424480b708e212b40388b2b1d7d01c64b5805b0ae20134351813b2b8a067ca978a2728a22114309883b024a4ccc1a880f50532081400e931100e102de01a8005016e0b2475f40b7800a15c405b862b006a1a8c05180ab108e472c19284d9170e4dcca0d878b0a1a152c2c196d10505021610b8571009a02140028d73027703742b880b70cc21aec09d4085800a021411842c9a7de02aa042c571016e013400286a3014657140428b931aba1f6c1c3429d86c24dca042c0350ae202dc315804d0156211441d8571016e1a8cae280a30fb60a7416484d9170e4dcca0d82eb070e16c49d7851f0e2202142b742c980b6122425695850d1d0a76192940f070e1a04a54413b80b600f405595c909a650c442088450a1e144c14d829d27fe232441d848f09225adc2758115138604ea137c005209a0b9c13782c885a71d3c3a582c113e10b260028231846202f2137c0b72886001485480b704de0b9c02180a300ce16d435195c50592001401e91a11092211c417887d23963ff431582c1061a0bac84382d329c603140ee966b16362c1c3e5911485a70bac843819f0086028c03385b50d465714178830f00fa2cd47cf80d10066094c16983ad269605fc88684c527a24c9a1c3c4d9170e4f341b0c5b12a710cde0d193d6866b144428b88f284df0014885804d800a4134137804d016e0cd43ba80051e063c7ca218d1d27de4a3a19ac005209a0134595826f800a09bc75f80b7000a028c35182fb21510c9600290a884df013461c826e86431be42be43038d561cba17dd41b170e23949e642e7800a442a166cc632a5a3d8a15cc00522190a868e194e285070bac84340b785c2001405b904c824b00f40cf959f2d82514409288448503001482640b7800a02dc885426f800a3cba05bc2ed016e001401d823185d61e3c8434227965642a205bc0051d7e02dc24482238d46571426c8683281e18dc9e682eb09661ae42808bb50e6e0a0c29640b7800a443c0028ebf016e089c0028222844f0014885863b091212ac35195c5008a27b40338005046242a405b86a3000a30e48d08ffd1092211c0cf82eb112621f48438361044d08c63739114844f4c4405180050912138421785dd064a0bc436892cd018a0a3c4538f3284474a646b941eb9922081a0f1c2eb275e4f320e9d22d022106e606980d10add0696a6d84d482cf1ddc40587b282b3255c19189668283075c09ec0a501a200ca09cc80b2ab904c60ed8a1d04d22882088d7870da102f60028ebe816f01340029110816719d44f740b1a10e10ccb758fd280ff096c02780a300e25d0413d868701ea03e421e4063809e042c473843c80c321ac22c83a304f60f9c507404d85da00ea024ca570cde296a01fc50901b500ee0028e2880271a0c3788ad6800b004c03180b3007e0014244804902ce0444024852f007600fca2b804d016e00fca2b803b0e6501362448005007e0ebca2b84d9279a00ec03f87db19561baca9c80b1227501260318061017a0134291804d007e04c426b84890026018c05e950302a6018402484e326c221a442088c91da24524ac5877f0afe16ac89e404d80c2013482e413180c2044601d9136817b018402680490026018c7ab8f0d1cd204c463a4061807e0184318804d009214bc9e680bd05c230fc382905e817b00ec05bc2e120ad01860248013007e018c24480b70272540c0a980bd09ae01840d1818b211e158c4fd811122d61b7c8b641118db61b948b840df8e3a41c2030c0b700c102f601d8013091a455205bc03f000a4fe2026c0490a5e0134526803f0c6200ec9e686e30dd6330489c889f229901363748049009a1b8c8b5404d8dd200ec01f800509124d243719156809314bc0098063009a012403f813d251d01fe3ed803b05c2415c7478c3f07910126026852f0076004c01f800500c6122406f81112a06054c05b838d0316012403f8ed1061626ba024c05320ce3a5c6268048816f1224a818153006a138c664886920e2455476f8cdd0bae53dc05e80b722bd044629780530912)))) (q (q (ReplayFast.packedGroup 6 0x91c8ec8b3f14a62a14191905a8a4f0dd435195c50cba160a271c6a306960d5400e84c90d720fe45a2896a87f30924123881902ce15fa10dc2e1028626dc351842513d2006c1aa83392b8a194c1fc80d101a603cc7358715142e28bc50e8a1b0fa619c43698419144a1e4c10d8fda87f30ce42918e6b129e007413ec495144d050e00d83390d4657141a582e104fe09f4134814328ce4c4a195cb7d13f24232152c1e1210d09fe35195c50ca613649e6829d0d72147c29b83f90da509f600d834b06721a8cae2827d019e0dfc25a88fc84fb006c19c834b04fa1a8cae2851328ce013c083850d0a2e098c019894f009e04f4019897b130619bcaf295c916f909f635182e100360ce41a58143043f174410f82ca8287006c1a583390d46571435d8143019e034407c837f1cd628a413e8655145e28c4393909727fd050e1a5833928ce013c131812b827a00cc735894e80371a8c170814302560db41b284250ae6006c2c4812b0d460b840a1836d0ae6006c036908704fe0a94049849b065603446f28a268657013c08684f90d72132429042a5a10e013c35181090a922bdc8f38de50e6e1234145ca210656288a00dc04f136e006a095c6a32b8a0b84095828b178a15ca145c2e10d465714095828b054a174410b8143210e013c3298c190a265e643ad95bf0212078401080d30a2e481c2b684e30d6e1cdc2d88714854b1a8cae2804f2a8a09ec2b985132e3d04ae9ee82a5055a0af443392f700da013c09542a5809e551413d802d04b20414b8194688517050c02782e1054a55142b9828a854b0b8499185268517013c00dd61304f6006c25a850d0a2e2cfc71795c9215d050e35182e10a5e15cc0a18365084a0a941458589828e091c2c2c4472e4a160e20e94e28aff5c94369428b86ca0dcc02780dd0596584c13d801b096a145c59f849b09f2289c54e8a6f15361fd414542a585c214bc2b9814306ea0dcc1b2857f00da1a8c13f804f04ba0f4c73582a50126126c2c283310b061f548f591df0da61f843968419083e00c65108a23146a289457d8773006116164a780328b071a8c01383310faa1b4c20c841f0b0655ac2e695db2125160e30085bd103e1adca3742a580f61a8c4f4804f01ba042457b8a5f24061c5c39b84930d72131415185fb089a2c740478b230eb22b02151c4250faa13aa13fc6a3084a01ec02780dd04f6025400d969b23ce123492a8e6b178628745108a2f070a1ca41a382a5113209fc4438a1f054610643c9442588521094369457f809e0b2c13d802d2bb1050e170852f028615ce35195c5009e194c26c93cd2d760a7435c851f00521d6c29b827b147647ea0a1c1430a5e1a8cae2804f0a2656fc0848021005a033c13d97070ada15cc123457d8a2215de9de84668ae709449a084668adb571419684551bbe087e8c5821e89db15b42768e488adb06a40c88fc08aa320942a7d09b205114de39b922089c72bec5768ae715de10e457241438a5e1a8cae28653028626ac14e41438a5e1a8cae2804f09c62924293806d2e0e04ae0678b89028654a40954527809e037417083831cd63e3c0688105249e47ea1c1ca21145e28943948383068e226444a88f7124a45ec518865507ae28cc40197c089c714bc35195c5009e584c13d802d04b2006c8f3848d09c6495439d817d096a172424d44e3809e39ac29b852709c514dea94837f0a4f5c0caaf45258a4a38ac0d38db88a4b06a40d18f3083c35dbc0f08e2a8a272d142894523a80e05e228bd49108cd144e47e93568a231f2c2fa882285cf36fc7258e4505ce386a27ecaff10062c3a27cc737273113b60ca8ddc89d71b3c24985d489c70dfca338b890936556425a44e19e9a370c0d38e4889a758ac50292bc899b50f4a33849a89973454266418d9e0606347b840b980ae13ccae1884d017112a63c383bc85a70b4cb044491895a2f42247c5fb089a2a52246d1c303ce0ef2244c6a326224bb2243d0610bca415a23bc7ff0796424a236ce951ef24194785928b20d5119e25a849a889b28342ec8b56889304441bc854304151106a03946e853b136414e86b8887b4a3c98e8841063e11da21bc4b512d510d62ae87150a76126c285851b096910be400948a829713a40a5441580ae50c4338931c882330e491344018fea2aaa1fbc5cb09410fbe420919b2b550fb60f485d92a1d0f8e8179443208d0f7e49a80be87bb001ca2f43d3808604f21e6c569147e470cb1943c98bd6178487f41df905e465c0ef43c19d460f0481742c9a10e3a941549031216a42ac7c682f305910f0683b8f8b08de428a1dad061209e13ec82843afa23244ac27d912087233de483581932c7656221c6c78d0c8d0e1e7cd91a71e550d8637590f086a30da42a14325864a02aa19bc1d90452253a192c84311ae5824874430989ca13a475c42fbae623e82173c5db0a9a23ba149c5f50d464b343e586ef05262db418842d391ae23b42a842c9832a0f74b9888aa85871c2c06d42b9807a01f214dc38705f50a468e6841485071adc2d8923a85030bac092426f89ba070435c8a592815049626e81b10ac6049435c4231808a051cb6681ab25d207c439d4227803e00a49d5949f04f500ee170803a83d715a4a7191c3270100ee176803a83c306546e7404d8f8a207201dc04d007504ee4008b02816f0794569404d800a) (q (ReplayFast.packedGroup 6 0x1614127806d262657141b686530bf21f34369841f0afa477c396857f8236050a2bec29d01a614842a4c97b0cde260a078c1070d4603ec2128063028e0b841b2858500da4c4c00d80f1249215243ea8293236642348a3905b086213e22a4c2e10036060403193dd00da1a8c07d84252b8a0db4083814706ca16141279313009e194c2fc87cd0da6107c2a4850d0216034c14e95690aef046c846429d8a2a4f8c40f41078d4603ec00d806301e20db4212804f05c2194c0eb80d103d6041c37d83550216123404996cf288a13142fd86b90e5a1e7c024845f088657fc84640f180da013c95c8b850132075c07880a50a4107de84d908681f7018c036801b009e07dc07d8269012907de03193dd05c21a8c14e81f70ae7013cae2854f00da4c4c95c82ad0222124caac970725ee2eba0fbc04f0d465714031829d0a9e006c0d59207028e01b49ee818105c208d49899727055a04448f1810b0a1a2dec97b81f70a92165445181428a9f2f5c1034495892a2d4c5b04495892a0f541e78b54892b2d341e58b4e853b006c03181d7014a59e435195c501a2013c927806d07a6134c07e85950129050e2d1908680c7006c35180dd05c2194c109806306ca10944db814306aa03d408180fb279a07ac0eb858500be012414e86d305e2125410d926905060b6a293c7f3153d13e654587eb151d125610b87e1096a28f454d8a1919762a4214ec6a3084a0d942c2824f0f9a1f542fc41eb884a5714ba88167877212320a1c2e100c61a8c21289b706ca0dcc1ba82130036571402786532c2609ec0168029053a059c2c281eb0286042c120876b0eda1cb431341eb83d603f412784b50afa126c8f384f9091a149a0f5c0dd021609045a28a9514de2a6c400871e82cf013c1708063136e09ec01682130036194c08396150215041e0eb86a3084a571408386d3083e5d44b6787372ba1041e35187cd23861f4cb678aa32ba1018e170821300361a8cae281eb00c60d541a580f501f6519c08381d704fe059c217ca3b07e71d4c369416787e6059c127427f8d72132400e4107814a0072031c2e1042609fc35195c5009e018c2898551020e0f5c0a1960c820f1a8c170804f0426154400d80630356481c13f95c50a2607ac24a80f722ea0c4408894e3020e310414987d106fe2a8c35c84c50a4e173c299849300922a5454d842f14ed149e121843e820f143490381810a9e149c083455186ce096410f827a820f093c1bf8ddf0a66041c84381570093012433a86711565149e8ba85d1096a2cfc2938a3d1f4a44840f48ec28a9f14340c082430272046c291d08720521ba4293421b8436424a24ac04f0036018c0d5920705c2084c13f86a32b8a144c0f5865302165834010802701a6087c1cf83670a661d4ca7184950d6e197c09c44958e82046c38a908720521f1484d42fd9f5642d415c8e3484373f246ca90d31caa00e403e41eb85c2084c13f801b0d4657140f5834b28ce086c0eb80c108ce50f44e885cb1475030606093be8437084c35195c5069603d413f804f014a493c10d41eb85c2084c13f86a32b8a018c28981ea84270dbc10941eb85c209fc0f582fd2922082c0a142fd83d6018c00d82350356481c17086a305fa07ec14984950a2f28ec271c3110da512563e88aa3087f046c1d7c54f210d0bf600d81eb01ee0b84031823503561a8c17e85d1043e085491580730a410cf684590930bbe2a5217ec27f009e1a8cae2827b0756096410d42a38aa2421a0f5c2e104fe006c03181ab009e1a8c085960d0042033c069821f06ce07ac188821529c6172c23341ebac8a150c41a41579c5e0ebc857411bae8e10fc1e583d514d503ce41287c527c5018e027801b05c2194c0eb80a501a2493c109806304fe45d418880f329c607ac08582fd23f61bfcb0984b522f2126a079c1d701a2013c052924f0ca60c44a7191c305fa5b3c39b95d280c70b8400d81d701a2013c052924f0d4605b4a0d946f00c647ec960811b096a055c35b83a9167e29bc54d8a8526122a72031c6a30036075c052816d28360b84068804f249e084cae28063028603ca109c36305960cf20a1c3d72c26145a079c01b03ae05ac17080d1009e029492780f30622538c35181112b8a018c15185d105960e7c10987d10f962a8c290849502860d7c54288a915390a8e0eb82e1062202940b686a32836571415196912cce4c32151c3ab043712d42664143a10e02c4ba3410795c2149a079c6a32b8a006c0eb80d1009e0294927806302da506c0b5807325f207fc2bb401b8d465714170865300360ce41aa8143084a086c08380d101a603cc38a87d30da61064123804f04d2138a083c01b06721a8cae2821b00da4f740a1842528b60d2c1aa804f05c2194c291826900be138c0a3809b020e14342948501054615cc4cc8585054a1394212824b0bae17e427b87cd103e235c46a86d30f1623048cd82f105a615fc754943f1f2115fe23995b3000237fcb318da68ae72f0c2a4c5271c5e5b0485745278a4e5b0486389972181149e72589971c890e468328e0320720e4474a44e39cd6017c036809517860eec3c9905a8437050c351842500360d2c1aa83392b8a0b84329821b0a4e138c06980f30e2a091c1fc8c610d71149e35184d9279a1ae450183f889c7006c3518143084a0d54170821b136e27a427184950a4e) (ReplayFast.packedGroup 6 0x1a8cae28653012e07641208233014a16040b6879f099905b6ae9882510421be43e687c50032355a04bc6bb05c2006c3f08025005e194c35180970f3e1e54a4f80190d6e12340b6824d084a05bc2c085c72be20cdc181416f8d461e54012801b091a1adc35d82e10fc200bc32996450d06189c2b7850104524f34aaf416d8476202c2fa881522ea05dc369822905e201243c9846c812f1aec170801b0fc2009401786a32b8a574c35c936d09b2169c0b68097096a0084198849a82db2094baa82e71692082a04bc23b02f2016e114955e805f28e40ed8a2f256e016c50e87930ce2352c7ed906520a63c2c376883f0e56245a012c6a32b8a006c17080250f3e00bc022806d012a0af415680970a9e05bc1fc816d24da2034a71416f80da05c40ec416d8f3e1a8c1fc825124da202ca7140978d4600943ca802f008a006c0368095057a2314246879f012e560c1708a3903b605b4406857f08b105b63f0803f945e28945198a21144619bc258402f804a1a8c00d82e102de00bc29c803f03b202942a8824f02da086a2a8c9b70d46202cb2f85168a73203422a8a3b059500fe017816f004a1a8c1288247101628ec01f86d289d71a4c54b4383ac0a0e0a01fc2e105960d8c2e8801b0ca6171c9368073007d00be012801b005e0764052879f0d4657143298581099b501c10dc6b72c4100be0b7802505c21a8c017825104922b6c4068a3b0da61adc10d926c805f05bc01287950d46202c40c881514761b4c0178246842301240cd402f8d46571400d82e10ca61234936802f043608a426c955e82df00943ca87e100360b843518a3903b616045178a1702de26dc10f83a707320e7c5198a21144a19bc10883c7091a288a0b7ca2f129e1e7c32986a3143a19c40b78793063e494c4068175143e584c51d84190d6e0c442e3830307bd05be6a58fdb02663c2a012c6a32b8a006c17095d30d72132426c84cd008a01b404a8097057a0ab49c9852104ba09a4275854f022214e4012824f0492111c2b6806903b1009635182bd055a044429c82930bae0094123818103b205bc08d80e2804b204c0124539884a478a275c26904ba01149c982ad057a1a8c51c81db09d614e4ac186fb091a154452488110aff106436945518fc200c229cc825103a1f3452444eb8d4657143f385fb0d861f2c27544cd8d461ae426c95d32b8a006c170854b0c0a1334134826b0ba226dc29c81d90afe0dbc2a8457f87ae0cfa29cc6a304a2169c2b644cd8d461ae426c84b5003613340ec860505c2152cae986a32b8a23f419f86f92c2614e411a844710220fca29cc01b0d465714ae982e10a9618140ec88fd067e1be412785390afd0cfe412881d046a470c0bf96e3067e377a266c6050036152c35186b909b2574cae282510492111c22a85a7096a23f426645a7aaf6169a302c2e10d461ae426c84b511fa181412e826904d60b2c1eb89cd103e470c2bfc57f0aed181635186b909b20b8400d854b096a23f42fa95d30c7e060411b82432cbe044430286430df2203cb09811b0d161b4a321c4b5167e207c366905b085a2a1231fc4b52b8a557c114819b2af659b459f8ddf101e091c369842503de0c422a5c6a30d72136451c81db2abd119e2d881e28337066c3dc42e7904220943e692e282e3029435186b702e21482141c0a50506006c2c086a32b8a02943c582e10ca6006435b975102fe19942d8872d0a965e0c0f1846709262cfc22182e72119087632986a3097e501c38a848d043916065e2852f0e022edc5f28c391929069e81a81a91bed066e0cd8dbf034e3912080c2e1136e23fc8f98f8903de15a408043b5876a37ea173c5b502ae0b9c056884723961604381463d814a4e4c2e3403f81461adc01f85208c4f171c0f7833f02ed18267d88f3d226a423442e90b88b8f1a8cae2879f0f2a501c246977a8437028c2d886a32c42006c32995c50c1223fc01782291786086c2e381e30969171e3cf84b5178a223c9e6421b814616c43519621045201ccae28653281e126c2d385050ade1c545f785c70f3e0bc410d8b130fd62c3a017c1ef1f1205dc2b5877b067e00bc00c417182e25882312c52b2d5a416c58b8b190ce62b522d5c5e50bbe2b848a743d18b562d645a583d116a1185692782a182fe470c24686d307720c420b3c06d01f60114351966d05420064b83842502ce05ea150c17902fa493c93682a08c131094a2d4607acda05e42b680188c0b175c07141e7a386079c90340e3a10e422c27284f711ae210c05680e31c1100fe01f86828ba7174c5bc880316d1180e84984e1178616d21dac3b52061174e3fe87fb0fea2d9a2decaa5216a447c61c8f368b6b3d548698e55187245622d6d0870dd640a22d5cb1115e60f3c57445a78a5e1c045ff8be5210e217464a45a395f62b9457783cb15cd163653f8ab907962a2a2c5c953130625bc4a5926919751626124942704a10a2652e828914b5160e068887a8afb110c24a44ed8ace5c621e6ca9b0fc62a7a145d09309da0a2a19ec11b05630d7c8434107809e0294068924f26a103ee3a882b081e30f342ba4063867a421a00dc06300da041c989826901e2018c0368107003606ac17080fb028e1a8c212924927ba15f43ea82930da60bc42c182fd95c2413437382fc8b072b84843457d81e2041c35180fb084a018c0a382e106ca))) (q (ReplayFast.packedGroup 6 0x79c04c823f046a26fc8ba80e3020251bc1818021137e5714019924f00ea0c446ef80e08203258c4af83cf130d038e07184d10606148c286810b004300840dc8781085d038e21b962081331a8c329801b0c6a57143098637159a1ad401781e70d6609d408d86a30ca6006c31a95c50c2618dc56686b5005e079c359827505c240a484386e90aed023e7358a230f26289451a83cb205102264db839f043d00ae35195c5003618d431b861305c2194c136826504ea09dc35a86b3159a00bc0f3802b045200dca3781190112493c019807304fa0442044c6a32b8a142428380db2cc2082c1b4837502ea1e04bd084e28057194c00d86350d46571435a86130c6e2b34017826d05c200ac04785b30e8a0264a3783030112038403989a28133255c4a789830cea0caa044c02b003618d4047874505c216cc13682750d66194c35195c50d6a184c31b8acd005e079c044946f060603843a182f108321d4c11e83af0516500c17e832a811f00ac3518653003618d4ae286b50c2618dc566802f03ce1acc13a82e1087d022622f80319cd60462015c0dd0d46194c00d86352b8a1ad43098637159a00bc0f386b304ee09d413687e1005600c4223851315ed00c6170801b04ea1acc32986350d46571435a86130c6e2b3401781e70fc2046c018908720521ba4195402b9cd6288451a8a1d14460e143928347079e1dcc015402f814a1102012c2db02d5006e017806d008a4f74012801b05c21a8c04486f9012e23141ab86fb04d2023c24680950092076c120823f228e174c1d788010b19025e02282bd07360252047c6f900da011413480950092527c0cd91470e72189404b808f048a1e4a044c02f008a01b4012801b05c21a8c04482bd04ba038c04c81d902e201a41d781790235038e22f85850659026635180e30452079c512809910061ff42e68a33022628d2071c25d057a0a64022806d01f61a8c052806927265c1c0bc84252afa02649b38a390262289451183c70b59026684984e12bb50226017804500da03ec9ee802500360b8404a809904f600a412c91db012e0224024814d0336416c8a3858503c61f54221821d01c500be01786a305c2006c2c089b7043e0d9c0b380250202076c0ec821b22ea05ec29941e389f2200c3f98aba82f70c44a7181390eee16fc2e081e31aae12d4bb34101805e0b844db816711fe04020b6c525210d040601786a305c2006c2c089b7043e0e6401291eb23e604041148a2514662884511880313b104060b386b7005e1a8c170801b0b0226dc10f8399074a0d9c0b3802523e600dc2d88575275e0c9c1c186d314720404188416ba12613845128a3504d20f5451041678d461ae426c802f05c2006c2c089b7043e0e641d283a706ce00948f983af0236470c1de86d305b61c2c37d831109c214c403980bf043205ac1c1411f94f62a1c1e58aac806f029419b402f804a006c170802f023e00dc7b28239048a0e842c2930a806f0b8400d80250d4657142c0865302da06040ec80a502ce1adc2ba946f0b62501c0f1872d009216d401b821d0dd6421a0b3c11f05c2006c012802f02da08cc8ba81d9014a1a8c35c84c509b212d40b3839b04e6485c30a4179891a1e0c1dc8a3b19c905b608f82e1003600948ed804903361e4c51289291465047e170801b004a00bc08f816d0302076411a817924a6584cba2828282f316cc35186b9098a05e452283970b0905e600c961302fe12343c1841707e505b608f82e1003600948f6816d0d6e01240cd955f129e119a0b6c6a30d72131426c816d2abe08a40bc817b07c200620b6c02f084a08f422d83a30c060844047411f85c2006c012802f0d46047c0ec816d0436093c35b85750bf10876375815684371a8c21281f303de557451d926d0da505b600d811f03b20b84012802f0d461ae426284d9096a059c37c8b3f0b6a0b6c8e18a77211a2a741e58a8482cf23f435180192c26126c0b391750541059e0f7926d23a2538a01bd02920c2352c83290531c063c2c83580370719047e170801b004a00bc3518251048e047c8c68a3b0da617e4b22926c823f0b8400d8025005e091c12886a30d7213642fc835d2abd00be22f8a3903b61e4c50e8a2f144a19c42198fda804b006c35195c5004a00bc022806d02ce0e9415680932cea126c08f8fe502da08fc11c84471bbe478419d939302ee0cda0b6c02f004a006c0b383a5012601b424d8fe5023e59d4351816d0f3e1e548ec8511091a0cc42a187130a0a462c2128ba3008a194c31e8229144d05b635186b926da1324198852082cf00bc02293dd004a1a8cae2801b05c212fc04b814502ce377c035971482cf0b8400d8025005e4f7404b86a32b8a059c0ec8241046605b43cf87950439059e01782e1003600949ee8097097e194c0b3879f0b8e476411487931786416a0b3c06d097e1a8cae295d326da059c37c827f103e0cc43e6820b2331059e35186b909920114ae2854f097e059c0b7c22903ce04663c985a32051025e51c81db012e1e4c0ba8c64812f14ac02dd6ad145100be01282e10d4600bc8fd83a5136e0dbc10f402f8d760b8400d87e1004a00bc35195c5012e08e4223845522ea1604a33805b101a145a02dc6bb0fc200bc22382391eca1a8cae9805b04fe0464035405b8d461ae426c85810c0e016a04bc6bb05c2006c3f08025005e) (q (ReplayFast.packedGroup 6 0x6c05e865705c203bc4c3816f02be259c4c187f905d602c42198ae1204103be00d84dd05c202f432b80a3003e01b457c8fd12e4e03bc1498233255103be968922905c2116c08c40bd803e011400d8af905c202f41b8836d06de14bcb91863b2726325c5ff8bd3082608541888220817b02f4170801f00da1a8c07789bf05d6042a077c0bd003e01b407d80450036194c07783c50c6a09b4996879d286903be00f806d017a0b84175972702f502f6170801b15f20bac09a80a3017a1e9490680ef26aa0512077c01f00da03ec00d80bd0f56194c3cd871505d604d457c920d0f4a13440148027008a1a8cb93815f0d6603bc2cc85930e36142c462853d04f65c1c4f4849313e6228c84640efa43203864f388c51146424a05ec13505d6007c022801b15f21a8c0b883c503ce18d41368275017a4d544a9812b12ce046c4c1895712be258c2078912817b006c00f8171078a09d430986a305d62be409a81e709a2028417093dd09ba17dca1a859d0302143405e80ef0422084c9da8af50dd20382109d7b70dd20aa2108c0a120664ed46fe40bda10e40a470680bd0dd241f20b8c01b09ba1a8c0b886b8839f259c4c383d512bd017602e827a82e318d409a82eb05c2006c57c86a30eca09d40f3902d20c2424c077948b0dd24bfa09ac01f00da03ec00d84dd0ca61a8c98d9621020315842af96610d71018e76a8fb708de450200fc5ef026a006c031865705c2007c07d8029002e009c32986a302020bac91984ed086a18d41e289cd08be4b4422d41358036018c2f78101026a006c031865702e2482421b417185c20bac00d80630cae17bc080801f01f6009c57c86530d4610d42769207136e073a08cc657245217cc9688977240e258c4b3898726da11da080c01b00c6195c00f80fb004e194c3d5879b0869018e08c806305c204041b1836d05d61162080c01b0232018c1708af90ca61a8c0b887e1078a1e94ae289bf01120bac31a8275265a481c22c97090746260c4ab8101137a257a0b8c11900c60b840b7c2eb08bd018e2f782e100362be432986a300c60f143d2867b0c6a0bac136827502e1018e170811900362be426e86530d460bac0b780632636028c9aa920d028b254c4b3896308660ff47b18e7f03d23d9a031c01b15f20bac0b782e10232194c3518145113a0844996841b241217fc25a806302360d5439f869a84232be426e97090d064d544c3896712a610cc7b18d9d1cfe06441ea83cb129e257c4b181d1246224cc081891501ba162a0a2caf902de13743298635265a5c24341935512a6261c4b384331cfe0f5413a895e8233006c0a282eb078a0b8408c821106c60db422d42118232051400d86a302de137417083c50ca608443cd931b050a028c0dcc9bf0a2d04660a2801b02de0b841e2811906da26dc10887ab0371084600d814509ba11a20e7c16f037104660a282ed0036137417083c50d460bac10b8af902320ce41b1836f0a5e2edc10983e905961ae48438c99022a08442c78bc28233051400d8af90d460bac0b784dd05c20f1410b8653039e09a42e891eb042213442af932d26324c6c2a192090e82046425a85872c365a5a108caf9240e5c244c1896312ce257c21c83c7130e424caae81e2839f051400d8af905d6481c0b782e1078a085c0dc87ab241212d40e7876d14ee2a1454e84391535073e37f8369069a150cb09849a8373006c329932d0eca5c244c189571292259a0bdc58508b505c60f3932d2e1204040ac9028828b18d431b86130036194c0b78171028a4cb20b8c4b5003625acb84416f8d4657120a2c2ed1599006e175801a82832a1c4018aaa827b051409e81410bd240020b5c4250faa17520b3c1670ffa200c55c416795161fd454641458996448c80241418bc6176c7ff413d8bd61c1c2ef9012827704f4403813a827b2c8c4018b00826314d49524119936e1744165918b050e1b5a073c0e70bb6179482840e7a0c6177c8274099852e17840e74021809a008202dca870fe62aba026c8010fe22aea017caab0cea2952010c4011559006e176801b0c6a0084022812b013201b407d86370c260b8401d86a3005e26fc085972708b6016c11f8145048a013408c9706809b011431a812b0c6e013405282290261016e036804501f618d491f86370c2600ec04a826102325c1c03481d904520cdc295807b025228845198a17145228ac1c480e6805f006c010809905c200bc02d412ba3b201b43428094805f011431a86530256076435a802e825709b431a806d2e4e0d5c02286350ca61a8c35a86b3005e05ba02dc099003618dc1708a3903b609b4295879300b5013613286b50d6601340954131a33e1822095c06d01f601149c98033081a51ba08cc52f0cb21c0466d8c948133008403680450036026408c83bb04e2025208cc0210132006c170806d008a18d431b86a3137e042c0a3972715ee2a842b9410b808a1164960950a813300840368045003618d404c827104ce04f404a931306a6111409540998042006c0368099008a09b413293130281038e2be82a281c30ec46e74099803618dc010806d008a18d41708af7028e1a8c13682650d6604f40f3803080eb20942a0881e805f01b407d80a5272600ba015d1c30a2d008601581810d46571400d86350c6e184c170865304ca09d413b86b50d662b3401781d703b2) (ReplayFast.packedGroup 6 0x2c400986b88113584cb93401381620b84044809d003e0564033943900265b941b5846082b3027400d82e10d460bac2d981d28163022404e801f05c202c4a1c816e8163006c04e8089008a132435a82e10d4626fc52282eb065a0882044c6a301121ae417080b081131ad4170801b096602748f6803b01120562058c01b013a00ec31b8635095e1d1405840898d460b84044409d803e006c351809d0f964db4410881f15be28ec36785f100be2274ae982eb0d72196c26484d90dfa0d6c25591d923be583463d854a826b0af499d85948253006407c84ee813b1a8c09a801f2b8a04a403396e52e1a006c351809d0d7204d426c84ab05c21a8c35c84d9003600ec11941298076006c351809d113a1ae426c82e1003e04d4ae284c909ba0bac0c487d5238612ac022823304ba5c1c3648069025255640b842338426056659f815883130b8435186b9098a006c51d86cf0a2e196c1ba816b0e1e4ab204ec01b0c6e12ac04e4135803612cc09a415382a63fda0b8c1d900c208a45798b1107962bfa09ac03b00360b8409a415fac26548a0acd10302be411a09ac077150a1ff454e409d84da006c01d809d05c208ba04ec6350c46007c00d803b0d460b8435a813502b20c0a030ce0b210641dc61c8f12803f006c01d86a3032a0bb417082eb003e011404e86b9078a13640b889bf03120514524806121c2389487c90a52e9a43ca0c4c6a3013a1ae426c801b09560622110d613003209ec1478259022106260b881950d460b8404e86b9137e0bac015803b00360bb426c80e12b8a13241e2801f008a062415e825d04d25c1c99d803300d2033c0ec83d083130bac170818910d64b0463d41718d46027435c84d9003612ac00f81710d465714022969282e300ec00d82e105d60654351809d0d72136407083c5003e05c425582210f9a4dc2110c2e10d465714175802b023609a465e86f900e905c600d81950d46027435c84d9044212ac0b8422186ca1f34565881f0dfa1daa0b8c03b00360b8417682eb032a1a8c04e86b909b20384ae284c9078a007c022802b02e20af412e82692e0e4cec034859503b208a42d14171808a08840b8811a8443209459f85d721c23894852821d861230b20b8c6f9073a051cadc409d8c6e006c17082eb003e09d4136803b01c205c410e84ab013a2a7453792c1079e105c53b421d832a007c31b826d02e2006c2558189803600ec0c48add18fd062622a8447008a006c99d96b882e300ec00d82e105d618dc07082750236470c25580ee82330624285401f85d60b840ca801b00761a8c00f89b704d2022410f80e1074e088440f401f80360bac17082ed032a00ec351801f043a1ae41e284d9137e12bc070811904664b044358a9d0a96584c5378171017e0f3c5308a7684671a8c060c9bf2b8a11540604119803612bc01d86a30056294c54b8a77023219c419990e11c4a35ac63e90f321f23aec18483f1244d087600d82eb05c20bb401d86130c6e09d407084af14a62a74537811907b2514410e8cf51c49007e00f803b00360b8435186b909b212bc117ca97150a294c3388323208d08868e1811a803f006c35a827505d60b843518adf2386007c00d803b0d46135445180e0803f065433d801b0d462b7c3e296610c6e12bc13a861305d60bb401d855f003d08766fc9451205d047603380bf1952028c022836906fa0474364825d2719086e81f85df2089065601d801b05c2065210ac4ab1509084e91884ab23d6476c63d405d80520172105c46f1b99065603b813502bf1b9c37590e0828b1a8c260412b80ee04ac0a28143041610c4109878d151a2ab422f8243047a28d40af81a9032a0cbc6e642138dd24372108cdf90b72410a105d03f1bf240bc1178c2c82f738540d490a082e30064adf415f8dd205b20a2c5ab0f62388486f909d09f6437209cce2121be0e1c75a4135a07e2b84823412b9c4a43cc87c90a509f6421208ccd5b214a0a7c81740f39d36421c70590832116052c6a840ef953a29bc54f8a850ee21fa415a40e18286421205ec3cd153902c654e8a9b0fea01de87291030dd2418200fca9d150a1fbc8438e0b2106422c83b803d1be9006e00d801f0bde193437787770d4627a4ae2862b0ca601dc59787cb26621a34a09872d2c26264c38a40778d4619344f486ef2b8a18aca0b86532aba04e43ae880d10da03cc15f93310a7a291a00fc5ef00361a8c31586b909ba1314264864d0dde0bac8e182e113d257141768653003e2cbc3e587d126621a34a0996a10032584c250853b23a21d840bf924f009e046c11481d9159d007e00d86a30c561ae4264864d0dde0bac8e182e113d25714ab88653003e1f140588111055e01dc105868d06625a8413f833c81631934039830d09420cc4290868d0ec61d7c1bf853d0e29007e32689e908061c2c37d84490c9a27a4039830d094257dc19883690a422faa00dc03b00362be400f93dd017a195c05180b10f5e038429797230cb21c045ff84130572421a070c01b017a195c00f80b10f4a057c3d78af9241a1e6c3d580270146157403680fb0ca61c5429d94810b2614742e780ef136a117407040ef8d4602f400f806d01f6006c058879b0f56194c38a853b0aba195c01394810b2605ac2e7820b008a46640fe80948163006c05e865701462be407780b125520f9493996668163))))) (q (q (q (ReplayFast.packedGroup 6 0xec00d801305da18ac01382c127ea01143ed857b0d46023c346864f05d6044487881191dd2078c29b87770faa48ec13d86b70052134c332865f03b208a409d41198076006c047816721e1044622185f9028202768728e27043a429a047c2e1002618ac01382c1008a1a8ca09961304f60964088867d172101e67058e9b2106422c7bf803d0715018639682c128260f0c941836706ca31ec188867d0da900fe7118da1041637e2013c01b004e00fc32b84ad12d500fe009803f003612b43158695057e0bac17086a300560844158403f804e1a8c009803f0f9628ecb3395c505d60b8401d801b0fb615ec3b1875f0a2e00ac93680610f2a20540ad871480c3004c3e586ef0cfe18ac176801b00764db403095d32d9e52c4047403f85d6009c009803b00360bb401f807902321f4404e81672476470c24882b082331bbc33f81e2807f0bac009801b0c5600fc17c809d8226470ca09833c80c31be408d8060807f0bb401d801b007e078c03cd0e521ee389c75e90a71ae2321c6428410807f009c00986a305c2006c315851706ca26441b28375098a05ac2a283c2804f004c17682e10076006c31586a3013a00fc26e83c50d7206540f1955d06ea0dcc03c80130fb600ec00d857b0c561a8c26e86b90f561e6c3a68715031209ac12e83c52aba0dd42a3940d004e279c2c98118832b43947138ebd214e35c4830830901e70fbc8d0403f85d60bb401d801b01e600fc0ca8211803609a424841e786ee0c441ff40999b8a075caed408b9b8a075c3c98a2d013240fa01fc03f01160bac3ca86a30919065604e8189802618ac00d82f8811700ec00d82ed013a022a01fc03b0036004c17682eb01e602743158167007e207c8e1811b04d20be20bcd6490e29023e0eb808e813b004c17086a3013a0abc33f8110813b00ec00d801305c20bac3a587db0c5615ec256868f0c9e02743968189078a1e6c996944728261c541b483650032151caae88ff0622142c2c981790922424a0c4c09d0e5a00ec00d801305da0bac3a587db0af6044c07981890f2a205438a819503ce084424886f901a6085497e940702fa040ca0842159b8a08340eb8b1e842323fc1ba84210a8e16ba0f3c4ad091e437a0cac0130076006c04e82ed05c20bac08981890f2a2054079862b095a1a3c32786a3091a124439686a329c6145c9368b6d06a6007a0c4c443007e047e2fc805a813b004c315801b095a1a3c327803b05da0b84175857b0d461ae426e80f303121d8c015811b04e6098c04e85fb023e113486d409d8df21a8c35c84c90e960654407851706ea027403c8686832b20843e6935706fe1b241274189a826110c01f85f902361da402d417980b61ec410d84311122050e18f8a62826b149c54240f78df20064058817d02fe08dcaff80f5900e1fc454740b1845207642e6409d8d460dd41b9842500f2091c07a827e805700ac0f3837502f1022e01f85f9031100fe87290f71c4e3af46b8814b21fd007e1238be70499004e01d801b0af6004c0ca87a5003e088c35181950076006c2bd8013007e203417081b8803f00ec00d90eb0076006c2bd8013007e2b6c255801f09d500fe01d801b0af6004c0ca87a5007e088c01f803b003615ec10f81950d46571410380130f4e007c058931101460bb411787a5095643ac09a81db147208d201fc03b003615ec00981950f4e007c058821f045e1a8c17682e10f2a1e7c3d287e1042a13649e6940f011609a4119809d0bea199473581d7091a00fa04ec50d0f16027412e85490a42140c296839501ee050c11d82110dd2078211dca330cde28ba119c2692eb6208c3e691c304661524451908484675c1c290813501ae14b210ac03b00361a8c0ca82e1045e15ec009879f0f4a1f8411987cb0a2e2b2c21283750e1e0854956852909562a4c5488a9b153e0c5c51e42338076006c2bd8013032a1e9c00f82ed05c208bc3d2878b01c208cc25584ea845f02c401d801b0af6004c0ca879f23bd087e0ca803b003615ec00987a5045e088c05886a305c226dc01d801b0af6065410f839900261e9c3ca848d095e2f440704235961619bc587422f8076006c2bd8013032a0b84058822f003e0bb43d29493095e13ac8708c7918fa429475d8e2521e610446b5422f936e174440483a707ae462c14386d4816308bc0ca801f0076006c2bd80130f4a1e2c11d8235279a1434058423b8076006c2bd801305c2065400f86b7045e0bb43d387a50cca144473581d717861e4c82342358076006c2bd801305c2065400f82ed045e1e9c3d2878b01c208cc2558b3e845f007c01d801b0af6004c0ca87a70d461d2c404822f008a08d49888a3b0d9e0f9c32d827b00fe1be211ac01f045e011401d801b0af6004c0ca880905c21e7c11a4239a336579cb988e70846b017c3b5827b06ce0d941f387ec81eb006407a86f8845f00ec00d801f05c212cc1174233a1c243e48528e2521e6153401e85d903524eca0b7c6a32b8a081c0b74221805209ea0e9d0e721b60b4c874418988860502061d55d0852109c0614159808a48c4930961307520252058c049013b43cc87082d321f1007e01d801b0af61acc009c01b00761a8c00f809d00261f2cae289bf15be28ec367889d078a574c17582e107ce196c3848517077a4b74524886b00fe09ec0ed804509660f4407040138d46) (q (ReplayFast.packedGroup 6 0x4c00c801b007615ec35195c5283e00dc014809d0bf6011437788230cfa5a4a01bc01b007615ec01380290f3e004c35180192b8a1f6c3ca871505d64c44051941f053600dc08986b70d06142402e406190da475a01bc029003600ec2bd80270f3e004c35180192b8a1f6c3ca871505d6123498880a3283e0a6c37794e30d6e1a0c284803700bb04e401fc0a3266201bc290403781461d8c1588a4100de00742484029804e006400987db0d46006c01d857b01465714a0f829b05da00a401b80c303c500a6013801900261a8c00d803b0af6028cae2941f0e5a0bac3d986b70b61009e00980190d46006c01d857b2b8a507c1868027262200a40a280750ec604741bf40298026006435180270fb6006c01d857b01465714a0f829b007e20942569599057e00a201fc01300321a8c013931105d61f6c00d803b0af6028cae2941f05360c343b1875f095a0ac41bf806f00522084ba787c50e2a035c00e8bd08053006400d803b0af6004c35195c5283e5e842fd40278032004c175802923861a8c00d803b0af65714a0f8027028a04f42fe90f10ba6504c24a9080804f006400986a30fb6006c01d857b01465714a0f829b05da00dc2568026806f439471390a721ee5d3487f4029803600ec01482db21e100a600c80130dde19f4351801b007615ecae2941f21e2009e22185f916c9006600d803b0af6004c3ed86a300324f341708b870e6e018443180130d4600645c393cd0e6e0bb417082eb09b2009c00d803b0af61f6c0148649037200dc28f80fc8053004c351803f0033009c009862b0d46006417593e105c2117c02e92d10cae116c00b80291399017600c86a3002618ac26e86b905c2009c9f08140809b013455787eb1555006600986a30032009c4df801b05c218ac0dc87cb05d65a8422d839f072e0e84acc961300b90066170802700321a8c0b5880d037105ae00c802705c21a8c0a0c1410371056e4298a9a82831074aae4139895a5662091c0a7039904660d681b2822306ac19741038e520a5207ec74d0a6d027631d8206811f02941ca408b806a0d6203cc4dd136501c6251847e80d311f4091401985c2009c009862b05da00ec00d86a305d61ae426281b9137e5714b5091c300e2204c04582c10d1a193c03c8069003205f40bf833f261901a6022826300d21f62045c0270d460b84009862b0d7206e401d801b0af60bb417584c5137e57148e1808b14924cc40f6807980f20f02045c01305c2006c315802705d61a8c0dc96a105f101c6b508a4508b60cb4b0983a10d2a01769d584ac804f004c3ed803b003615ec351802705c24f345c3873700ba146c3cd871500c30dec0f3405d80261a8c0138b87279a1cdc176803b00360bac26c84710fb618ac330857b0d7601742d486650c925714906897b006e259c4b186170a3e54e420389010a6e1dbc94887c31315017600986a3004e00fe5c3878b279a143401d801b03a500ae4598944804f004c3158027008a0b04015803f00ba195a01fc03b0036004c01382ed00560b84351862b078a0b049fa87db0af60184346864f007e0294a06403f8af6137435c87ab0f361c5499682eb008a0f0401f95c90a1a023c20180710115023e1ba83650a8e5044441408b83c643947fd83c9013901c626e86b90f5615ec8cc826f02720d848204061802618ac35184dd0d720f14170806100e2511a015c0130c56009c16093f50fb60bb401d801b0af61a8c170808f05d600ac3e596671476145c93688af0116144440f8515053a1e7c2b281112d9e39ac35b894f0e5d022e2029667002618ac17593f50fb600ec00d857b0d461d7c07e84ed0116044438a40fd902a1e548e097ba8117004c31582eb05da4db473581d7143a28bc5128a230f2609e451a402b8076006c009802705da0b84315808f05d60b049fa87db0af61a8c015878b0f3e050403c80a5280e1adc26a4079807e439c01e832521b500ae00980270c56023c175808b23861f143e682c100561a3432782e127ea1f6c176803b003615ec41295d300ea175c8cc807925fa07b49a8837f0a560eac1a6817880f303f403c83c0811700ec00d80fd002618ac01382c100560bb4170808f05d64fd43ed857b0d46207c28a8823053a1e2c3cf85d70bf60504246808b00f203640f8975081fb0c2486f84f31d69022e351851680f300fc8d08c2d1082437c75a8f9b054a46aa015c0130c56009c160808f05d60b849fa87db0076006c2bd86a30ec61d7c015867d0dde1f343e288090e2a1ae4ae984c90da20114188933b06f20a342a380d302b500ae04780130ebe1d8c315802705820bac9fa87db0076006c2bd811906ea1f342a3802b0f2a1c5403c940701b2056c28594c301fa040c63d40798076006c17682e105d600fc01d801b00260bb401382c105c218ac04782eb0af64fd43b181190f9a0dd42a3802b102a022c3c58141008a1a8c21294e305e201e40a381d90452269c8744079a342210404d824b00aa060403c823921b5022e735808b03ae0834921415b8df214ac00c850a828342748508e1520ee428c0bd82910159046699d8b9080571a8c00982e10c56023c17580270ec600acae9875f0076006c17682c127ea1f6c2bd851710421e241ba85fb0e2a151c08883c10282046401fc03f1c1505060228147064104663c895eb0a15044606c81ea811f) (ReplayFast.packedGroup 6 0x6c9e6935f2412545c1b58377022e0d5c1de843e80370bb41708013017a4184012801905c202f483082eb212618ac01584dd0d721a9c2678013062a0bb459c801b018201dc28680c30dc60082061ce5b2b924362060c4cf00620afc134811b28020ef40d881f110f6160c90b8246817b004c00c862b0056137435c97bf099e0b8417680bc813b0304002809c818340bc6fc8e8b0396412a05ec0bd00ee143406086eb0dc238ccae490b28183030436f904c818340f4ae48e06817b0c540b380bd00621a2409a40bd812e02768188dfb20aa072c74640978dbe417a015c01900260b8418a862b0cc2025c2388b870bf2110cbdf8a67155a2aa455787710c2e1f9401589a0812f006400982e105da0bac04b801305c20bb4175801b012a027437586e1210e38cc88e90b309f6449204ed029076a0274059c6df1c0e41a427d906e813b0c5439190350f1a29a204bc09720c20096012809b9c4e3af488481cb214d025e04b80938dd61b8487180932165025e81483b5000a410c8178df909f6411204ad061005e01ae3718e5b22d23b9c8ae814b1b3500c6448842d0285006e253806d15fa0114160809b2b32053460a917880330bb400c84dd05d6004c00d8637279a00a428d92090d7250ac17097bf022e0b6c8308ca50dc633a200dc01b0032137417582e1022e025403b89db002601ac018971d095602f204ac4dd099e0402035c2eb00360b84009971d003247b40358097007501ae2d984dd00da0114b93845b06ea027404a823f048a01ac2d08ac510590276136825d0d7207543069728812f12d405e40778b3a090c2d2407585b235e2018c03120c1006e00d82e1002600ea01fc301251d00ee0178ae1228d00c603b8025800a38d47648b2b2169006e0b38013246200c400d91d300e9006e0098031004a006a00cc2ed002600ecb8e801905d60b8401f85f9009a018201fc013005200fc09540939c662cac763403f807e00141da81570dba1b9c898405d8bf2013201dc2ed00320bac00982e100ba00ec31b84d90d725efc16d8061a0c201dc0029131225646f4764403b85c204ac0098167007600148308d79226244ac28c8e3480bb0b84030805c811b1b64373905480f71bac57086df20e501760149231002601742118075842612bc0774061a4620b8435a86af0c6a1d9c1b2803700bb046c01fd087000a038201dc167002601dc2cf802fa26200867648e35039642d200cc2ed05d6008400c806d05c25c9c22185f908b60ebc1ba8417005e09a4538402f808a02540358a708033004c175802123da0b848f98019005e012200cd71d0076013400c8ac3047a0cac088819a805f0b8401082eb23e616cc009831523da5c7431b827504ee4f2401784b51682299454c86c522dd00be026828900322b0c12280b303365e641954021802600843a5874d05b6329467186db19d10086175801305c200840368045004a00bc12e8269057a0ab42fc80e3007e1084126824f028e024c0ec96750936029424b402f8026009403d82e1062a085c22185f90ba6299c5438a55005e0c7201fc805240d00de2549207014a1352012d1d323d648c4022806d04f6118c3b2876d09421bfc1a8402185c20bac10b8013004209a44db85d10fba47ac1d78167039e046c25483bd240e1e14083941b004a16d457085bc80430b840098021006e059c024803ba0c22c9c8954037802600a400d80318fba1f5c1b286fb0ecd00a6a9593cc803748c400d402185c2004c175863704ea0ebc08d8423003712d4077401984860082009c6a30036004c01d87db0af600640518027006200a43cf86b70ef100a601d801b002618ac3ed857b0032009c018803705c20bac3e586ef0d464b3401480a32b8a507c14d8489007e05d440d8ab11492584cacc810b095900fe3e5830d260a53541bf40378f96028c35185f503f64b7451f82248063009c0098019003600ec2bd86a32b8a507c17080a30fb60bb4175803702a6117c2198601006201740eb8e6b007e2c0466c90e480bb080c078403f8d46075c735813b0d6e1cb4181403185d6004c00d803b0af60064170803708be1a8c01380290fb6028cae2941f05360c3417694d506fe4cc401f80672b6a025c90381d7006100fe0a984ad040900de009801b007615ec00c82ed05d61a8c01380290fb6028cae2941f053650e401b86b70cca0c0c39684ad2b320cb401f9331019e02340ec84fd21e100de00c802728720bac351801300521f6c00d803b0af6028cae2941f05360bb42568037065a00fc99880d5019e481c0b84037803600ec00987db00321a8c2bd80a32b8a507c14d8027287218ac25695992826057a014c30f156d009e0098019003600ec2bd86a32b8a507c17087db05da009c4df802905d60174406879f0f2a206438a803702ea1adc341856b0a0a075c735820f158e43a202ec013003600ec2bd801905c218ac01482eb0d46009c4df95c5283e00dc22c8a4910d60e8cb0985fb00c2122201bc6a30052006c01d857b00320304013402980261a8c00c8027137e1f6c00d803b0af6028cae2941f05360b840b782eb08b60e7c1d18138804f004c00c801b007615ec35195c5283e028c3ed82ed0c56009c014879f0f2a0bac2468715006e019c160809d02a617ec02e811310da031435b86830ad614245448e6b003a42045838aea80bb))) (q (ReplayFast.packedGroup 6 0x3e7c06a8f2f296a4d6a06ac0670d79034e05e80cf819e1b7488740a9815202f2000c2f709ea1a741a290fd109e0002067c027222502a675f80272226072c854402f807a3be40548841005e1ba48b0402f8dd200ba062c7a509ba49ec1c79450817b012c82e40b78e9e127a04ec005208101de00280312081012e03b90bb116a02f4888804b227a0274062818f23de02dc067809b2a1d033e6a08d352bc2348a05cc4e5185902768a5804b018a071426f80a1227a01dc88880bd019e001464f84e50bee1b8c04e80d300722674b2884750a1a184c9d1956d2a7e16842af861f017257f414c93f509390276174908f05e605a404e8f9c81734e7405c81e905e249f47e540d385d2423c179809d02d234d2062d13d222202f42728d810072031471e40cf89ca033cb4f82e9211e1ba4179809d02d23f12067c6e91b2603cc72840c580ae02ac98e8841063e51da061c0b12ae24522060c2c102c502760e284df0bee158c9d193bb0f42530c0689686809701dc85d913700ca44f4888804b017a0274b044001800246ea025d13d2222019403b80bd01823b4402585d92c12235c4608d8100720fb4a8796512c623ecc0ee81f5025a4ba2060c065227a3b446c0814b1c7902f688880b381621ba4018914280ef01dc88880b1800a43b204ec8d5233640346c095631da1026e2f0900c80ef026c88886e30946014c318848500ee452204dd6f5222102561d9976a8127586cb9b92a2811b13fcad4408986624b94086407b8a9a067c2ee95ac80ef128c32695c1156901d6a5c86f680d70104253893680c71ea4904805309ae113c4fd8c170bee15842af932d104a18e412d805f240609ea030c4d92c9a59ea02ec0712c024e0a02dc4d92d7601a4bd7404d80264512024d7bd2a8500ee7df8c828063129cbcd402f9dc246ac7e3402b83220ec403e80af05e22124420860f105e465c0ee816080430084370802b05c24132015c6df0043006c375802080530b7c71f40258026417a010c01305c2417a00fc0131da5006e009911280330bb400c82e10026007c010944300350086022802f0076001416096850135006e9ee80608033007c02282e10026006492b80210036051c012879b0f5e1eac0e08a5900521c54b30825b0e36164c90c89cd0b1100a608b81e28037006400f8021008a004c92b80250f5e1eac014801b05824fd4358802b0b2e4ff45b5825b2ce100ae1608045044d006e00c8025003e0084170801324ae004c0268593279a006a014c2e1002618ac31b801a804b006400f802100260092010c6b300420b042059413011100869128158803701ec00d808d22523b0c0e58e2e803f0b8400c801300421ebc0149457003e4184849802f000a065435886b30076187c035948d00c5007e010802928ae013c00c87ab0f5e1e6c1708013062a495c00f802b0062030408b942b0e2a187c049403180b6078a015d4570f560174015401f804200a4a2b804f00321eac3d7879b05c2004c018801f0182045ca1587150c3e027200fc01905c20084014803128ae007a018c7af009e1eac3cd801324ae00ac56d80c1022e47ccb30804920b500ae3b281e28053006401087ab0f5e1e6c1708013062a495c014862b0056014ca0793cd0a36166c2c988f1009a41840189253022e545c38a818304b61a0413d403180620944baa82bf02a900ae014862b003200843d782e1002600ac8309093005e00140ca8075022e1ac430f828100c501d6830862b062a00c414c86b10c3e1b8c72d8ee719d2366c7ad828103163a4a035c7af241a23fc1bb81248057006401087af05c2004c92b806b2e8a21940268599047a00acb6c807505621bac37081151c6501d6814818d0dbe0c64703406b805200641708013062a495c0f1801f00b700c415f840a803f004c00c925705c2078c3a586b10c56008404e861f050203d402d8599081647a400f4029803200843d7879b05c2004c18a925700d6014c31b93cd0052166c2c9804d20c21ac403a92530b66045c8f98ac5030501d60188251231e47ea035c01900420b8400986b100d64184594807480d7004c92b805d09ba033a02ecadb096a056a010c2e100320bac35b806b00424f342fc93af088625dc2d8402180260254009925700ba004c3c5872d0f661df43bd88e10042219403b4021859202f438c8e33223a0084b628fa880ef004c92b86eb01ce047a035c01905d63ba4035862b05c2004c062809524ae01dc02681e3048600ac0b686eb205202cc0d34077862a495c39687b30efa1dec432874b016207b421593310062030a035c2e10026006492b807705d65f3c35b86b300d64f3401485f9275e0134221877d0ef62aa45558a7b11c219bca45406b8026495c03580cf15b65d148f9804d0092090c11e9255072207dc03d8156819f5f240f1407785c2004c00c82eb0d663ba403b80c5ac8e4f3203bc31524ae01ac03b81e30e5a48943d980310efa1dec061c0f7205101ae830806b00e903060e08a5901a61474521810c817b421c0f080bd1c2e38cc6e78e2d1b4633dc34e84650cd902f605e80a91082466c17d8fa32766176c0108d7527863b0205ec035007a357203ace35226244ac7648075216901de2fc8adb009900ae51987eb146d009692b805c804344742ed9124803742bc36c90b28033006431582e105d600ac26e86b90d4e) (q (ReplayFast.packedGroup 6 0xb61b3836900e63efc05181bf06924d5c01681092c36128423c84a300a100b69ab802c80a355fc36581a4805b014419885430066147c1a5962a803b00742b8802d010e45d40ee8099011e38f48068f3f06863eca047c4a32c36049c61d86511f7e4e0c04784ff058a525c2a140998db63cf471d900b0bce04ccb39408f89464e0c31494750d29021e00e85711472076c8ba820301a100de1de8785006d00b600e80731f7e028c2b88051011e075c735808709462f0461d961b0ca2026429f853b22ea086410485c90b86172ca4b82b3005a00cc06386310251031e2408485098e19dc30e87892a9e1ed2016c53f00a2128c016863106960414608814e813311342fd8b08810f15c400e808f1cd6075c028807301461aec07a917503ba086407b8033018e021c84780991bde48147b1409989ce54c4a8488f91bb1021e051807300a200cc2b88fbf010e03e41af95670652026207bc21900e63efc051857108c612842e485c301ee28b451185e71ed503de26c870d010e0d6ca9c40f58ae239ac0eb80d1889a06da047c051003a1aec2b880f50302023c5e0908f1fd206846f7408f9f720344039808f00a2118cb3b84a10c5e11e428f854306ea07fc334817681eb01cc7df80f50946586cb63851f07b638c42a140f580e60f6c03986bb09ce15c400e844d1f7e2f540478463094203441b483650a860b84385856b2a66118c25084f70a6a235c46a884311424d845cf8e4c803b4a04039901b240e3f8c22880a30ae203d411481d906be28945118369078e0f2c5108a35069a007417082c30f6d03d635d8fe30ae203940a4928100e6406c903845106d2559cb2282b706960eac170811b0e5a1ed496787b70ec655fc38595f4817b0b7c05e40f18a3e520a05ec06f017a5164251940f1c7902f603780f1017a1b6c76740f1817a128ca078ed0817b00d4273971a80df0b840584029999602f4078806f0052403ca97884b033e179c8a496e7138903c605e967d01cf0014067406f80de00a4073964501e20b848b240f1a502582446b884329820b847e540e7800a0b84882406f8bde03343e7935d00de55d400982df1ca22f2c155937708d5033600292d703de53dcb3e801321f63e741fd94c0817b332c05e80cd05a9038e0109092812b039c04a40cd81e2004c00280cd01ea450c07190ec81eb004c079801301ea00d42748137227903d60098c071f6600d402b84e903265304a2f884103ba466cb2082e281e71b948a540f185be03ba04ac4a309320252073c4a3156a193424c853f0a760ecc36789e90fa20acc30e868e812b128c8bb8094819b0b7c05e80cd09d2039c274953101df004c71e40e7aa6238fa071c4a30c9a18c415d868e81ab004c7d940cf802643b2066d00f018b004c80640bd9da6004c76840b38a9a5e8a04bc64d07ee1b52030c7e1017901062b49632804f1394066401b80c20104013801b0026025a030d04d0037009c37580270dc2006c020d05d22221bac013c027008218b2013c02700c20104720801328723b54830800122990106059804100c214bc0098027013a031406b40b3804e0184020852f0166031400980c8818b01b407d85f501890326371848a8167010403080a180261b8c015406180c24172001c193240a000c1ee406181660106826806105da44bc03092c3004e010488581c3210e136c6158bcf0bea4b0c05094391d8a3e9c79a80c907624ca4656912d10ea1f2c305882f03721a5c8ee404180c20ba401380612586442c02080d5210e42c40678f2e81ab17d40d6897f03e655f48e18a3e819f21747cf40418bea01048fc8147037a2cec262928d04a20924653845503fa4e32030c061209903162538afd018a59d2030ce29004e4444a1c80611d7d031629f853b0c960312030c01300c103163288ddf077e2cca054c047094a577c50840618002444a013c0bd05da009a017d4e700c100ae00290ee804f02f401593dd005e009c8208005005d009ea21802727ba1ba400286e32201018603095170c6e4f82017c02f2099023626c84a5284a5aec319808d0a5900be01580bd2886033a015c02b1bfa00ac05e802f004e5bba017ce29005702f4015802f01c602a483090330a5e03542fb81c90302031206ad05900ce415cbe886bd1e0902a6015852f005e038c0738005213e00ac05e80270a5e00bc07180e7117a02a4002852f01ce1aa487840a9800a14bc05480d481cf019c2538fbf03f103560338caf21d2129c0fc40a9804e035405440e3805e00ac05e802701ae5db400286e921d500be05e802b005e038c83085f72066009c07784e50725038e01580bd005e009c0718ea7000242f2071c0bd01c6039a077c393019b13a406640e79d9a450427486a881c702f4272852f01c31aa400c402f805600bc07090592066415c2a685d9013a56bc7828043028e0302070c02f005602f401380d790e2416a017c0bd004e00bc7668001227d00be01580bd004e00bc069c6e3217900be01580bd004e00bc0548147008600140608eb7039643ba017c02b017a009c01780a98dc63d04be89138805f08c417586e3005d00ae82680bd0152034c06b802b0e02038485a402b817a00ac88a40e18b765bda015c5f709ba1e949dd94e7007a32347cf82d7038e00ac84340d781a602a406b90ad222e035461c8f3281af034c05480672b1e) (ReplayFast.packedGroup 6 0x76126801d04a100ce177800785be0b84003402f85a2235a013c1c12b2a4f02011c3930bae30b200ac4dd0f4a5c2ca7840078bde005c01f8027000e005471e913d2b42235c42186672b0d0056058801508e2008c8064015802a4034a8e967d005e45d40ee8033227a3ecc2ab891f1eb21b7c7ab4033acfa00bc07e4015802a4032011d67d0065005602782bb00e63f8c0e0814908a20d2c04483ab2ca6586a003c00521da00540138017004638f4003952700aa11c425a8217027e0544611807f157d001e03983db042e04fc61194512b0e211441d885b010657a4004800700b23cfc7d98b211802040a011c027002a00fc00b8e3d0046005c01f80272e92452418592a303ba3eccb0e8185109221044179197036a12f202ac08f2291008eba484e701ba119434e8fb3196e32ccb0e818510825b04a2888570e4e156416e82571802423a00ac027007e005c2f7900d0aba07ec2f996c3290a548ca6a97e7060e0054011805505560dfc2289547025a0e6c98b95ee804f0b7c01f80170bde01d49118305013e004c0138097082a026c1fa8e830bc230b204dc0130db63b7204bc3050026009c0704075807e005c9118305013e004c3d6866100ea03da04ac0131c7d01be27480392a6e0774b0f9359025a213ca728b3c807f0b7c00b803f002601bc18280a5019a0254009900d2df244f204ac03f0026001487685ef002e00fc03780a500260c140668095061600e42388fbf254617b40ee82030caa097c166949728a2210442388430702465c43e91cb11ae025c2f39531045a217c25b8b6f02ca035204bcf6326f60b747b5409580260c1400290ed011f0c2c0398097254501be077803f807e488c17086412292139ca98900d000a43b4b22928100de235c42194c11f6501beb04913c807f005c01f806f1da601d620a809e80df38fc01fc01707ea488a00ec1dd025a587a00bc0171a8a005c819801d002e02f200ec01d002e00fc2f78005186e412c82486370e0a4f3201fc5ef002e00fc00e806f1f7e01cc90480530146515c9e688ad2a2e1864ab7974102e60da41ba812100e900fe00b8799007d01bea6780de807f005c05e80171d1e005c00e800501ae1984a678c35186237e401f904a803b005c00e905680c717b425a806f2c35017e0028d6c806f20bc8cb81b4802f526416f805f000a427c00b967d006d017e00b8005002643b42f7801d002e023c01b805f0616004c9518063012a139489e409580260c2c9518063013600d44a1406383ba3efc0518013018a44dc26b92f30d562ddc078853b027e0f9405f85eb2295017e00280132cfa1f3c9ae84b3002a43d46408408806f005c01b8013217500de00b801d011e039c0098ed1006e004c414900c806f17bc00980a51da2025402f8013197232dc659920909d2450c26b928f0116210437280dd2336452c04e935900c6077401b405f812a004c8a1801300be03ca052c013226d023e0778016806f158c05296d92b3a00dc06c837729dd017e90480530aba17cc94380950d8e115c1f287cb0f2e5c4c29d956b0c72017c1108cb480df1374051855d0a76135435286cb2546080c2e180710b22043c17281d0806712d4019405d80e6028c30d853b0cf2586a019cfe31876586c1b48367283100be2fb845700e659147f1901b0ec61f7a00bcccb00de005c00e85ef005e0174047922305c200d401980b30136250a059c4e72e75023e02e808f01f501c62ae8070811f135c051855d2ade3efca8b86a50aba3efc03980a32ace45d436584a100e314ec2e186190f56167202ecfbf0146128c038805d1876586cab7864b0166023a05fd00d2ce63cfa059c0a31f7e01c4ab784a31876192c328961b00ba135c29f86ad0b6204042f88453166501fe16e81d08067014c7df807301463f8c80d956722ea0da41b382b70166128423186cb2afe4754019956f00fe05ca059c5c92991023e356870b294d00be2f7802f05c2041c8ad402fa26e01ccbd6808f017d005e03780db003a17bc91180b31d963b4c00b803509ce3b444a1802f01ed005e2ae84a30932005c76840b3803a036c2f780b30aba04248a493cd01963304b004109a99e4d92059d13909d202cc36d9134820f1b6c8aa40b380a62f04059401789ae2f049c180172a2e1352082c1f32db1036e037801d01b502de3a880b682033e1c8a440fd90b2395a06dc0db09ae0b845ad80fba2861b6c8a440f99dca1b6c76f40f7902e1b6c3728ee681eb36a436d8dac81b7009c17080b3a2b6391c76c80352e3500be2eb87a5005d02767d98ed11e7e465489e409b813644f200ec01d013a02cc00e903281a3582483640c790964d846fe40b3803a02cc05ec01320b902ce82e84d916b6035a04cc0131ad900a68cd8028803b0074a4c40519a6a154c028408789ce34cc028c5711a02423c69a81230d3a0ec425d95a2805b004c6c0400389d2363c0018d348053079401480b2800707a400140298d82575a00ec2df199600a405e806f0bde007403780bd0bde00b427382e5201a54c471e402dac8a3f8c1b485710d764a04ab38073203600b402880730146586c25084a32afe118c365870f29b6135406d847b006501462b886bb2c8a3f8c94080732036559c016917503ba0da427385350a8613fc02893cd227a3ecc79f85d925110146b228fe306d2150c27f93cd1c79)))) (q (q (ReplayFast.packedGroup 6 0x3842005c003012239346d586db0176394400593ad0a6a2bf200ac00f002a000c252806d093614ec53680b7002e136404686bf01961c3200bd149002b005400b84e70006024400793dd1db20b7434e82ff1fd256da00bc003000e38da00ac003001e4f74806800f00060244003801705ba4f747f480ad108e21f442091972336212441784a500da51ac09684e70bce08ac36d81dd003a03e400a869d05fe4acc020401da7ba02441638ed104a61a748c8401780064f7471e401581f2405c7e2400f8006129403680b7008e006c8d885ef26d64ae49b483731cfa4f248be97752cb9001e252918700d22e6a001c0070162001c0018020800f00546c0800f003a136c00a8007002e2d6cb7a401d802a00740038017006e3b4200ec015001e01cc00e89eb000e5bd400b401d800e005c00780150636564425196fc802b003c26c8013000e005c5ad80c8801f001c85d8013000e034c00b4007801e001c016400f800e00546c14007801e001c013801d006600dc8f78039027e0bcc77f4033804e003c003801d007e00cc4ce965103ea01bc806913723523eca01fc007001e00dc013401d800e003c00e8032806f38f402b843c803b003c00290ed000e1ba40079143001e005400380272292193464f8039133a11d430984e90dd6452c3e585f527524e1c3e081dd003a4e743af948e80670c6c375804a804f003c0138006802b003c00a8d80804f0c6c45a400f8026003c6c180038dc6000a007c01505da003c04a4025802644e2011c013201d003e003800f014100860028019802643ba007c007001e00e494788412336211441d80210dc6007a007c007002a003c00c91752ace572428680731f7e028c26e831b0a5e004c3758023004a061c03c94b927e61a9401983de804b00e40098025227d008e00984e500464532012d56705e201cc3d683db212601f47e74019800e572428694310c26005400780130dd62fc48a6400f800e003c3718018804310ec5dd4019816a004c89c8c39197e022c769400f85d6003a00ac6e3000d003e00a80a7000e003c8ba81dd00e6004c1ed8e6b26c2211c43e86e3000e039489c900f0bce4b6a007c00f002b001c3718013227e171405c400f800e559c009800f29b21b8c00a400f85e2003a00ad13918723d02007c0130dc63be49b0884101ca5cc47da400380060b74010400380420b7c0028007002a004c6b68015001e000c0108007002e548467c801900260c1200cc073061652540138cf90026006200ac005000e35a4a908017000e008400180151a7a0b846808019833a561c42188d701fd00560078007002e549c012400f80420b7c0078003000e005ca908cf9127234bcac38849108234f40ef8d0c801f00140108007002e003c0098d6d0616004c95181dd211e340449c95871092210401b8d34801f001400c8003000e005c00780511ad23604039800f002a5a62007c04f007e34ac6788d59001e422a01fc0551a0634dc6c88939007d015667c8d7d001e34ba027cced1a8634ec7b18d3f1272139c0274051800a00640018021000e005c2f78d6908e236040398fbf0aba028c26e806309aa0174352810f290618648ba86b100e2586c250867d0ca21d041a79496803301440038d7b000e00b400c4025804a33e200cc003000e005c69e8cf90032360a01fc0852b0d009e0098d40803300f4273933480070084003801708e217bc0018055004e00648f7811880330064a8e8058803311c426e89030ac606c4a1a8018804f008416f80550006008400380170bde00fc695908b211e33c427285570026356434e8aa710aa009c68482ff287d009e0098d59211634ac232869d2946210401e8b8d015e12e401385f701c500fe02a8021000e005c67c844b127200f41708d351b1e13942ab807d076200fa02ac0030aba17cca90805503e6473c082405580420b7c0108007002e0b8469a8d01007a01f417894850609014616f80208007008416f80550042001c00b800300b24a04003805e8007005c003802100aa362402880611a02000c6884061802e001c01080551b1201440308d972cfa001404c4061800e021a028c05929ee59146b780511b2d01661828cf880ab0b84010404f8aae0ec434e8482807f02bc2418841059e4bea012cd8303963432010c0071a89007629d864d2655001e003905d05da001c009905f000e008400e80170c22004c02a80231bf900861768007004a00740038017004237f2019c071094100863d68610803b001c82e82ed000e007400b8dfd20ae00840328fd52f0a3a3a010c0131faa4874a98401d800e37f400390570066001c00b803908e200fc814801d01a2235c42188c1298211cc7b9850d29fa5ab200ec007003a00848304033800e37f4003801d090e005c82b803309d248740098754806730e427b88d71e0a210ca6c94c11ee5007600e8007002e00cc6fe82eb009d015627384e520dd013e8149057007f06a4ac383fb20b100ce01982eb003900ce0039029003a004c00b80331bfa02d461c81a92d82514461e905f1e0a1c9c28784e729b23dcc36d8699271100ce00390290066001400b84711bfe410cab3803f29b25ab4ade8f06807f0bc4814803900fa3dd2019c01d000e005c009905f1d1e072c6fe401d800e018400b800700ca17d4019844f08e23a3c00e8181037e5ab4b2880c7118d) (q (ReplayFast.packedGroup 5 0x94b624029803e006400184a7001630ec328802f000e005c00e802d0042024400d8067014e003c00981992b0e211c8e580231e824ee4b9a913f1f6a5ddc0149494804700740168022804b1d7c3c58715285600aa00ec007005a003c009802f000a002c01d800300ce005c00f852f0032129c61d8651004a00740188043123a0804060812d227e48f47da40318016000c00f8019094e586c0128331002e00b400e8535187619440178007007a009c18d800f09ba004c7a0913f01561394423855b10fa3ed43758563229a1e9401881dd03fe5bfca5581bb212100960078013005a00640128313004d0096007852f001600b400980050076007c00184a71876192c051961b0a76009430c4007800e003c009802d217900c695196f102fd005e01380030636006c0168016805f00b4005800f0026000c00f801900d638fa00cc02d0031002e016800a804f003c0168013004e417a016c6e3006500ae2b3878880535bc41758040804b000c00f82c1001e1d7cacc401f805a0094016801f001e004c00180910dd2417a00fc02d0017002c00f800e8017003c001800b000a00ac009803121dd002e01b802b001e004c014800b2f0a44e40058037007200bc01b802b09d2003c00986e509ee0fac8a640298056003c0098029201d00e60158024806f003c17680368017003c015800a806f003c0098e3f005700ac0008033800600b4013807680571b8c00782ed005500b601382a68057009c6fe40298006006c013c2e1001d0096026800e804700940074021801e004c815401d801e004c39a400b8026002a00cc0050032003a00bc023001d005600184a700da14bc021891d28d2058a007c015001e1b8c0618002802b5bd4007d05d001e000c5ed830505be38f2007c0072175002e85e8007800e004c001800b2ae25bd400380bd0006311c005c005019e001e003802b000a11c400a800b001e0b8400ad0ed000f000c0548006801f1b8c00e9048800f003c00a800708e2005c002801d80061b8c36d83e2802f0b8400ac0070161003e01580078016452400384c30017016c001400780064f74003801522b6005c0834007802a000c0078007001600749ee9022803b000c04893dd033e01b42528ee522ca04c424d400b80064f740058015001e328400bce870005002e00193dd000e000c0488015001603e40cf85e7000601b4252946b025a1b6c8af802903ca21e2005c003002a3a1a003c003000e38fc0018007001e002c6f794430db637b2005c0150006001c00780910016510c07a8003094a136494e86212f5e1434a218a6d00da02dc04695390db6392c2a688f511da5afc0d0815d076e) (ReplayFast.packedGroup 4 0x8c00b84f1000e00f423280ab284621242ab882f005e03ac8da83ad0012523401c40338052009c024800e8007009c015800b0046006c00b8003005200cc278803d08ca02aca1188490aae20bc01dc02f25aa03aa019c02708ca008c0158003005213c400d8017001e1534a114003804e00f4005802303f6000c2bc92290062470c17a807d0075000e01180030015006636e80188007009c01e80a70156212441780eb075a010401794d9035e000c01996c08083009c0078b2d007f0bac018403badb200ba01cd32f004900de009802a8007000c56c4033800605b2018c003210d00be0018f9e805b000c648402b80064442014c0032219009e00190a8804b000c79740238006444a010c0032229007e0018c8a803b000c64740198006443a00bc0031ae500560018ebe801f000c885400b80064132003c0031ff9001671480038006002c048801b005e0074016801f001e004c00b8021000a00ec003803d004e00642538c3b2c36194429a80290046067cacf8841114200942fd913f09ca153432380930dd616dc3c5914d0f762074410867f08320052012c02f000e005c011801f0006002c0338019094e00a448e8c3b0ca2192cb0d8027005a003c009800500760074010852f0a7e14eca4b94ed254625cc20f84190dd64d2c8a68fb5053a))) (q (ReplayFast.packedGroup 3 0x20414c827b05d60d0401881a92e6203b401794d900490046001802b001617bc0168023005200440038637279a143403d800f2a2e1b849f08020802300a4001802b0016008c00d801705ea0044007945705d6009401881a326c22124420882f2e6200ea008c03509e21534a1180ab00224f6a001c02b0006008c0058027007a02ac00cc849105e03ac1d692f9005e3d8401f40038016000c00380270056008c01480330072019c00c804509e200f4232801f003a18ac160869d015621244208845105e1554b1f885b01d646d4017800d04a6095c12a83d304f600941a082eb032e03b40748031066a04ba01cc00b004e) (q (ReplayFast.packedGroup 2 0x6003800500120034000800a801b00dc011400985c200aa001c0030029001e176802a800700ac170802b00060bb40024003804600ac0018011005a17bc00580a3279a222c0078009000e0064b4540098016006c00b803505ea4f34286863700a60d14055883910922104422882f10b646d4004800d04a6) (ReplayFast.packedGroup 0 0xac00080130005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37999 : (runProg 6 (evenMask 217) (s37999,get4 s37999 0) p37999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h54 h56 h72 h82 h85 h86 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3281 56),(R Z7463 u104 104),(R u1 Z3 1)⟩,⟨Z764,Z4662,Z764,Z764⟩,⟨(R u86 Z1546 86),(R (R Z6265 u44 44) u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6977,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3508,(R (R Z7698 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z945 27),(R (R Z4847 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1760,(R Z6592 u54 54),Z1760,Z1760⟩,⟨Z2683,(R (R Z7075 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z501,Z3775,Z7792,Z501⟩,⟨Z1167,Z5141,Z1167,Z1167⟩,⟨(R u121 Z2096 121),(R Z6728 u54 54),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z7228,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,(R (R Z4032 u8 8) u72 72),Z671,Z671⟩,⟨Z1394,Z5961,Z1394,Z1394⟩,⟨(R Z2353 u38 38),(R (R (R Z6866 u44 44) u54 54) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7346 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3314 u120 120),Z7485,(R u65 Z25 65)⟩,⟨Z789,(R (R Z4755 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1591 91),Z6328,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2573,(R Z7001 u104 104),Z2573,Z2573⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3575,Z7735,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1011 u18 18),(R (R Z4869 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1817 u103 103),(R (R Z6619 u54 54) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7124,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R Z7808 u104 104),(R u91 Z550 91)⟩,⟨(R u56 Z1210 56),Z5172,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2160,Z6758,Z2160,Z2160⟩,⟨(R u57 Z2951 57),(R (R Z7250 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,⟨(R u91 Z1426 91),Z6010,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,Z6892,Z2378,Z2378⟩,⟨Z3196,(R Z7371 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R (R Z7653 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z816,(R (R Z4776 u8 8) u72 72),Z816,Z816⟩,⟨Z1635,Z6469,Z1635,Z1635⟩,⟨Z2606,(R (R Z7021 u44 44) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3633,Z7755,(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z1031 82),Z4914,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6648 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2810 56),(R Z7147 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z592,Z3881,(R (R Z7826 u44 44) u108 108),Z592⟩,⟨Z1307,(R Z5377 u36 36),Z1307,Z1307⟩,⟨(R Z2217 u108 108),(R Z6790 u54 54),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2998,(R (R Z7276 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z710,Z4230,Z710,Z710⟩,⟨(R Z1498 u85 85),Z6078,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2414,Z6915,Z2414,Z2414⟩,⟨Z3236,Z7387,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,(R (R Z7672 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u82 Z913 82),(R (R Z4814 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1657,Z6518,Z1657,Z1657⟩,⟨Z2647,Z7043,Z2647,Z2647⟩⟩,⟨⟨Z463,Z3712,(R Z7772 u104 104),Z463⟩,⟨(R u86 (R u82 Z1134 82) 86),Z5108,(R u86 (R u82 Z1134 82) 86),(R u86 (R u82 Z1134 82) 86)⟩,⟨(R u101 Z1941 101),Z6696,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2868 56),Z7168,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4000 u8 8) u72 72),Z7844,(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),Z5691,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6842,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3093,(R Z7299 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z728,Z4506,Z728,Z728⟩,⟨Z1527,Z6196,Z1527,Z1527⟩,⟨Z2444,Z6935,Z2444,Z2444⟩,⟨Z3264,(R (R Z7437 u44 44) u108 108),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R (R Z7469 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z770,Z4684,Z770,Z770⟩,⟨(R u27 Z1558 27),Z6272,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),Z6982,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z176,Z3514,(R (R Z7712 u44 44) u108 108),Z176⟩,⟨(R u91 Z970 91),(R (R Z4853 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,⟨Z2693,Z7108,Z2693,Z2693⟩⟩,⟨⟨Z508,Z3783,Z7796,Z508⟩,⟨Z1183,(R Z5150 u36 36),Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z6737,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z7233,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z675,(R (R Z4044 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1398 27),Z5969,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,(R Z6871 u54 54),Z2358,Z2358⟩,⟨Z3155,Z7351,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R (R Z7636 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z798 u8 8),(R (R Z4759 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z6348,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2579,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2579,Z2579⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3596,(R (R (R Z7741 u44 44) u104 104) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1015 u18 18),(R (R Z4883 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1860,(R (R Z6630 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u101 Z2738 101),Z7131,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R Z7813 u104 104),(R u91 Z558 91)⟩,⟨(R u86 Z1229 86),Z5178,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R Z2164 u108 108),Z6767,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2955 57),Z7256,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z691,Z4164,Z691,Z691⟩,⟨(R u91 Z1430 91),Z6038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,Z6897,Z2382,Z2382⟩,⟨Z3200,(R Z7375 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z7657 u54 54),(R u65 Z66 65)⟩,⟨(R Z825 u72 72),(R (R Z4783 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,Z6480,Z1644,Z1644⟩,⟨Z2621,Z7026,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z411 1),Z3642,(R Z7760 u54 54),(R u1 Z411 1)⟩,⟨Z1035,Z5066,Z1035,Z1035⟩,⟨(R u101 Z1893 101),Z6657,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R Z7151 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z603,(R (R Z3895 u8 8) u72 72),(R (R (R Z7830 u44 44) u54 54) u108 108),Z603⟩,⟨Z1345,Z5409,Z1345,Z1345⟩,⟨Z2222,Z6824,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7280 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z714,Z4292,Z714,Z714⟩,⟨Z1503,Z6086,Z1503,Z1503⟩,⟨Z2421,Z6921,Z2421,Z2421⟩,⟨Z3241,Z7394,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,Z7676,(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z920 82) 86),(R (R Z4824 u8 8) u72 72),(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6542 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2652 56),(R Z7050 u54 54),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z480,Z3719,(R (R Z7777 u44 44) u108 108),Z480⟩,⟨(R u86 (R u82 Z1138 82) 86),(R Z5117 u36 36),(R u86 (R u82 Z1138 82) 86),(R u86 (R u82 Z1138 82) 86)⟩,⟨(R u37 Z1962 37),Z6712,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2878 56),Z7177,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4008 u8 8) u72 72),Z7848,(R Z644 u5 5)⟩,⟨(R u91 Z1381 91),Z5736,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R (R Z6849 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),Z7303,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R u86 Z1534 86),(R (R Z6206 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2451,Z6940,Z2451,Z2451⟩,⟨Z3268,(R Z7441 u54 54),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3297,(R (R Z7473 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z774,Z4726,Z774,Z774⟩,⟨(R u27 Z1566 27),Z6305,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,Z6988,Z2537,Z2537⟩⟩,⟨⟨Z183,Z3525,(R (R Z7716 u44 44) u108 108),Z183⟩,⟨(R u91 Z979 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1789 u36 36),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2697,Z7112,Z2697,Z2697⟩⟩,⟨⟨(R u27 Z515 27),Z3789,(R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108),(R u27 Z515 27)⟩,⟨(R Z1195 u85 85),(R Z5155 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2126,(R Z6745 u54 54),Z2126,Z2126⟩,⟨(R u121 Z2943 121),Z7238,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,Z4054,Z679,Z679⟩,⟨(R u27 Z1402 27),(R Z5997 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2366,Z6876,Z2366,Z2366⟩,⟨(R Z3180 u54 54),Z7356,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,(R Z7644 u104 104),(R u65 Z33 65)⟩,⟨(R Z803 u8 8),(R (R Z4763 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z6457,Z1621,Z1621⟩,⟨(R u82 Z2583 82),(R (R Z7013 u54 54) u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩⟩,⟨⟨(R Z295 u72 72),Z3603,(R (R Z7745 u54 54) u104 104),(R Z295 u72 72)⟩,⟨Z1021,(R (R Z4889 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1868 u108 108),(R (R Z6640 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2788 86),Z7135,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z570,Z3866,(R Z7817 u104 104),Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5184,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2168,Z6773,Z2168,Z2168⟩,⟨(R u121 Z2975 121),(R Z7266 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z701,Z4184,Z701,Z701⟩,⟨(R u21 Z1455 21),Z6056,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,Z6901,Z2392,Z2392⟩,⟨Z3206,(R (R Z7379 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R Z7662 u104 104),(R u65 Z70 65)⟩,⟨(R Z829 u72 72),(R (R Z4788 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6496,Z1649,Z1649⟩,⟨Z2630,(R Z7031 u54 54),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z437 65),Z3663,Z7764,(R u65 Z437 65)⟩,⟨(R u21 Z1060 21),Z5076,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1902 101),(R Z6664 u54 54),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z7155 u44 44) u54 54) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3980 u8 8) u72 72),(R Z7834 u54 54),(R Z613 u108 108)⟩,⟨(R u82 Z1350 82),(R Z5615 u36 36),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2284 37),Z6830,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7286,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z718,Z4422,Z718,Z718⟩,⟨Z1510,Z6134,Z1510,Z1510⟩,⟨(R Z2432 u103 103),(R (R Z6925 u44 44) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3251,Z7423,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3445,(R Z7682 u54 54),(R u65 Z126 65)⟩,⟨(R u82 Z924 82),(R (R Z4831 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1712,(R Z6560 u54 54),Z1712,Z1712⟩,⟨(R u56 Z2660 56),Z7059,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z486,Z3749,(R (R Z7781 u44 44) u108 108),Z486⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6720,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),(R Z7185 u54 54),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z651,(R (R Z4016 u8 8) u72 72),(R Z7852 u54 54),Z651⟩,⟨(R u91 Z1385 91),(R Z5772 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7335 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z753,(R Z4572 u36 36),Z753,Z753⟩,⟨Z1538,(R Z6223 u54 54),Z1538,Z1538⟩,⟨Z2464,Z6944,Z2464,Z2464⟩,⟨(R u56 Z3272 56),Z7449,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,Z7478,(R u65 Z21 65)⟩,⟨Z780,(R (R (R Z4741 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨(R u91 Z1584 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2567 u18 18) u54 54),(R (R Z6994 u44 44) u108 108),(R (R Z2567 u18 18) u54 54),(R (R Z2567 u18 18) u54 54)⟩⟩,⟨⟨(R Z190 u72 72),Z3568,Z7721,(R Z190 u72 72)⟩,⟨Z989,(R (R (R Z4863 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R Z1812 u103 103),(R Z6614 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2712 37),Z7116,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R Z7804 u104 104),(R u91 Z541 91)⟩,⟨Z1199,Z5162,Z1199,Z1199⟩,⟨(R Z2140 u44 44),Z6752,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z683,Z4136,Z683,Z683⟩,⟨(R u91 Z1422 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,(R Z6882 u54 54),Z2371,Z2371⟩,⟨Z3188,Z7360,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7648,(R u1 Z39 1)⟩,⟨Z809,(R (R Z4768 u8 8) u72 72),Z809,Z809⟩,⟨Z1629,(R (R Z6465 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u82 Z2587 82),(R (R Z7017 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3616,(R (R Z7750 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1027 82),(R (R Z4901 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1880 37),(R (R (R Z6644 u44 44) u54 54) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2800 u120 120),Z7140,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z582,Z3875,(R (R Z7821 u44 44) u108 108),Z582⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5199,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6778,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,Z4202,Z706,Z706⟩,⟨Z1489,(R (R Z6073 u44 44) u108 108),Z1489,Z1489⟩,⟨Z2404,(R Z6909 u104 104),Z2404,Z2404⟩,⟨Z3210,Z7383,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R (R Z7668 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4794 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1653,(R (R Z6507 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2642,(R Z7035 u54 54),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z450 65),Z3691,Z7768,(R u65 Z450 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5082,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1937 101),(R Z6689 u54 54),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2864 56),(R Z7160 u54 54),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3988 u8 8) u72 72),Z7839,(R Z617 u108 108)⟩,⟨(R u27 Z1363 27),(R Z5670 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2294 37),Z6837,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),(R Z7291 u54 54),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z722,(R Z4476 u36 36),Z722,Z722⟩,⟨Z1519,(R (R Z6143 u44 44) u108 108),Z1519,Z1519⟩,⟨Z2437,(R Z6929 u54 54),Z2437,Z2437⟩,⟨Z3259,Z7429,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z139,Z3469,(R (R Z7690 u44 44) u108 108),Z139⟩,⟨(R u82 Z929 82),(R (R Z4840 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1749,Z6585,Z1749,Z1749⟩,⟨Z2676,Z7064,Z2676,Z2676⟩⟩,⟨⟨Z495,Z3757,Z7787,Z495⟩,⟨(R u21 Z1160 21),Z5135,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2067 57),(R (R Z6724 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z7196,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,(R (R Z4024 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1390 91),Z5850,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,(R Z6862 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3136 121),Z7339,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z758,Z4596,Z758,Z758⟩,⟨Z1542,Z6256,Z1542,Z1542⟩,⟨(R (R Z2482 u104 104) u108 108),Z6973,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3277,(R (R Z7454 u44 44) u108 108),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3282 56),(R (R Z7465 u54 54) u104 104),(R u1 Z5 1)⟩,⟨Z765,Z4666,Z765,Z765⟩,⟨Z1549,(R (R Z6267 u44 44) u108 108),Z1549,Z1549⟩,⟨(R u57 Z2490 57),Z6978,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3509,Z7699,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z954 27),(R (R Z4848 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,Z6596,Z1761,Z1761⟩,⟨Z2687,Z7080,Z2687,Z2687⟩⟩,⟨⟨Z504,Z3776,Z7793,Z504⟩,⟨Z1180,Z5145,Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z6729,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),(R Z7230 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,(R (R Z4038 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1395 27),Z5964,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z6867 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),Z7347,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3315 u120 120),(R Z7486 u54 54),(R u65 Z26 65)⟩,⟨Z790,(R (R Z4756 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1592 91),(R Z6338 u54 54),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2574 82),Z7004,(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3579,Z7736,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1012 u18 18),(R (R Z4874 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1847,(R (R Z6620 u54 54) u104 104),Z1847,Z1847⟩,⟨(R u101 Z2729 101),Z7128,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R (R Z7809 u54 54) u104 104),(R u91 Z554 91)⟩,⟨(R u56 Z1219 56),Z5175,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2161,(R Z6761 u54 54),Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z7251,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨(R u91 Z1427 91),(R Z6018 u54 54),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R Z6893 u104 104),Z2379,Z2379⟩,⟨Z3197,(R Z7372 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,Z7654,(R u65 Z63 65)⟩,⟨Z819,(R (R Z4777 u8 8) u72 72),Z819,Z819⟩,⟨Z1640,Z6471,Z1640,Z1640⟩,⟨Z2613,Z7022,Z2613,Z2613⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3635,(R Z7756 u54 54),(R (R Z350 u72 72) u103 103)⟩,⟨Z1032,Z5061,Z1032,Z1032⟩,⟨(R u101 Z1890 101),(R (R Z6649 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2811 56),(R Z7148 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z593,Z3882,(R (R (R Z7827 u44 44) u54 54) u108 108),Z593⟩,⟨(R Z1329 u18 18),(R Z5379 u36 36),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2219 u108 108),Z6791,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7277 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z711,Z4242,Z711,Z711⟩,⟨(R Z1499 u85 85),Z6080,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2415,Z6916,Z2415,Z2415⟩,⟨Z3237,(R Z7389 u54 54),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7673,(R u1 Z103 1)⟩,⟨(R u86 (R u82 Z914 82) 86),(R (R Z4815 u8 8) u72 72),(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,⟨Z1658,(R Z6521 u54 54),Z1658,Z1658⟩,⟨(R u56 Z2648 56),(R (R Z7046 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z471,Z3713,(R Z7774 u104 104),Z471⟩,⟨(R u86 Z1135 86),Z5113,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1959 37),Z6700,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2869 56),Z7169,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4002 u8 8) u72 72),Z7845,(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),Z5695,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6844,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,(R (R Z7300 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z729,Z4512,Z729,Z729⟩,⟨Z1530,(R Z6201 u104 104),Z1530,Z1530⟩,⟨Z2445,Z6936,Z2445,Z2445⟩,⟨Z3265,Z7438,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3293,(R (R Z7470 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z771,Z4700,Z771,Z771⟩,⟨(R u27 Z1559 27),(R Z6282 u54 54),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6983,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z177,Z3517,(R (R Z7713 u44 44) u108 108),Z177⟩,⟨(R u91 Z971 91),(R (R Z4856 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1786 u36 36),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2694 u120 120),Z7109,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z509,Z3784,(R (R (R Z7797 u44 44) u104 104) u108 108),Z509⟩,⟨Z1184,(R Z5151 u36 36),Z1184,Z1184⟩,⟨Z2112,Z6738,Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z7234,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z676,(R (R Z4046 u8 8) u72 72),Z676,Z676⟩,⟨(R u27 Z1399 27),Z5984,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z6872,Z2361,Z2361⟩,⟨Z3158,Z7353,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z7637,(R u65 Z30 65)⟩,⟨(R Z799 u8 8),(R (R Z4760 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1603,Z6450,Z1603,Z1603⟩,⟨(R u82 Z2580 82),(R Z7010 u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3598,(R Z7742 u104 104),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1016 82),(R (R Z4886 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),Z7132,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z3862,(R Z7814 u104 104),Z560⟩,⟨Z1232,Z5180,Z1232,Z1232⟩,⟨(R Z2165 u108 108),Z6768,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2956 57),(R Z7257 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z698,Z4178,Z698,Z698⟩,⟨Z1446,Z6040,Z1446,Z1446⟩,⟨Z2383,(R Z6898 u54 54),Z2383,Z2383⟩,⟨Z3201,(R Z7376 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3380,Z7658,(R u82 (R u65 Z67 65) 82)⟩,⟨Z826,(R (R Z4785 u8 8) u72 72),Z826,Z826⟩,⟨Z1646,(R Z6482 u54 54),Z1646,Z1646⟩,⟨Z2623,Z7027,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z417 1),Z3644,Z7761,(R u1 Z417 1)⟩,⟨Z1040,Z5067,Z1040,Z1040⟩,⟨(R u101 Z1898 101),(R Z6661 u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2845,(R (R Z7152 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z605,(R (R Z3974 u8 8) u72 72),(R (R (R Z7831 u44 44) u54 54) u108 108),Z605⟩,⟨(R u82 Z1347 82),(R Z5588 u36 36),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2276,Z6825,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7281,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z715,Z4304,Z715,Z715⟩,⟨Z1504,(R Z6092 u54 54),Z1504,Z1504⟩,⟨Z2427,Z6922,Z2427,Z2427⟩,⟨Z3245,(R Z7395 u54 54),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,Z7678,(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z921 82) 86),(R (R Z4826 u8 8) u72 72),(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6548,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2654 56),Z7053,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z481,Z3721,(R (R Z7778 u44 44) u108 108),Z481⟩,⟨(R u86 (R u82 Z1139 82) 86),Z5120,(R u86 (R u82 Z1139 82) 86),(R u86 (R u82 Z1139 82) 86)⟩,⟨(R u37 Z1969 37),Z6715,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),(R Z7180 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z647,(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7849 u54 54),Z647⟩,⟨(R u91 Z1382 91),Z5737,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6852,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3102 u108 108),(R Z7304 u54 54),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z742,Z4546,Z742,Z742⟩,⟨(R u86 Z1535 86),Z6218,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2455,Z6941,Z2455,Z2455⟩,⟨(R u56 Z3269 56),(R Z7445 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3300,Z7474,(R (R u1 Z18 1) u5 5)⟩,⟨Z775,Z4728,Z775,Z775⟩,⟨(R u27 Z1570 27),Z6308,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,Z6990,Z2541,Z2541⟩⟩,⟨⟨Z187,Z3550,(R (R Z7717 u44 44) u108 108),Z187⟩,⟨(R u91 Z980 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R Z6605 u104 104),Z1799,Z1799⟩,⟨(R Z2698 u120 120),Z7113,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3792,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u27 Z518 27)⟩,⟨(R Z1196 u85 85),(R Z5156 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2134,Z6747,Z2134,Z2134⟩,⟨(R u121 Z2944 121),Z7239,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,⟨(R u27 Z1403 27),(R Z5998 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R Z6878 u54 54),Z2367,Z2367⟩,⟨Z3181,Z7357,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R (R Z7645 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z804,(R (R Z4765 u8 8) u72 72),Z804,Z804⟩,⟨Z1622,Z6458,Z1622,Z1622⟩,⟨Z2584,(R Z7014 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z300,Z3613,(R Z7746 u104 104),Z300⟩,⟨Z1022,(R (R Z4891 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z6641 u44 44) u54 54) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),Z7136,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z576,Z3868,(R (R Z7818 u44 44) u108 108),Z576⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5190,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2169 u108 108),Z6774,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7267 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z702,Z4188,Z702,Z702⟩,⟨Z1470,Z6060,Z1470,Z1470⟩,⟨Z2394,Z6902,Z2394,Z2394⟩,⟨Z3207,(R (R (R Z7380 u44 44) u54 54) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3386,(R Z7663 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨Z830,(R (R (R Z4789 u8 8) u36 36) u72 72),Z830,Z830⟩,⟨Z1650,(R Z6501 u104 104),Z1650,Z1650⟩,⟨Z2632,Z7032,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z441 65),Z3670,Z7765,(R u65 Z441 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5078 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1903 101),Z6668,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7156 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3982 u8 8) u72 72),Z7836,(R Z614 u108 108)⟩,⟨Z1352,Z5636,Z1352,Z1352⟩,⟨(R u37 Z2285 37),(R (R Z6832 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R Z7287 u54 54),Z3052,Z3052⟩⟩,⟨⟨Z719,(R Z4432 u36 36),Z719,Z719⟩,⟨Z1512,(R Z6138 u104 104),Z1512,Z1512⟩,⟨(R Z2433 u103 103),Z6926,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3252,(R Z7426 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,Z7683,(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z926 82) 86),(R (R Z4836 u8 8) u72 72),(R u86 (R u82 Z926 82) 86),(R u86 (R u82 Z926 82) 86)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6570 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,(R Z7060 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z488,Z3750,Z7783,Z488⟩,⟨(R u21 Z1151 21),(R Z5128 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1973 37),Z6721,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),Z7191,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z656,(R (R Z4018 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1387 91),(R Z5774 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2330,Z2330⟩,⟨(R u57 Z3112 57),(R (R Z7336 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z754,(R Z4578 u36 36),Z754,Z754⟩,⟨Z1539,(R Z6224 u54 54),Z1539,Z1539⟩,⟨Z2465,Z6945,Z2465,Z2465⟩,⟨(R u56 Z3273 56),Z7451,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3309,Z7482,(R u65 Z22 65)⟩,⟨Z783,(R (R Z4751 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1585 91),(R (R Z6323 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,Z6997,Z2568,Z2568⟩⟩,⟨⟨Z191,Z3570,Z7728,Z191⟩,⟨Z995,(R (R (R Z4865 u8 8) u36 36) u72 72),Z995,Z995⟩,⟨(R Z1813 u103 103),(R Z6616 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2714 37),Z7119,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3835,(R (R Z7805 u54 54) u104 104),(R u91 Z544 91)⟩,⟨Z1201,Z5164,Z1201,Z1201⟩,⟨Z2148,Z6753,Z2148,Z2148⟩,⟨(R u57 Z2948 57),(R Z7245 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z684,Z4144,Z684,Z684⟩,⟨(R u91 Z1423 91),Z6005,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z6883,Z2374,Z2374⟩,⟨Z3192,(R Z7362 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7649 u54 54),(R u1 Z40 1)⟩,⟨Z810,(R (R Z4770 u8 8) u72 72),Z810,Z810⟩,⟨Z1630,(R (R Z6466 u44 44) u108 108),Z1630,Z1630⟩,⟨Z2588,(R (R Z7018 u44 44) u108 108),Z2588,Z2588⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3619,(R (R (R Z7751 u44 44) u54 54) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z1028 82),(R (R Z4902 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1882 37),(R (R Z6645 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2806,Z7141,Z2806,Z2806⟩⟩,⟨⟨(R Z588 u44 44),Z3876,(R (R Z7822 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5282,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,Z6782,Z2207,Z2207⟩,⟨(R u121 Z2980 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z707,Z4206,Z707,Z707⟩,⟨(R Z1494 u85 85),(R (R Z6074 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,(R (R Z6910 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3211,Z7384,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,(R (R Z7669 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4796 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1654,(R (R Z6508 u44 44) u108 108),Z1654,Z1654⟩,⟨Z2644,Z7036,Z2644,Z2644⟩⟩,⟨⟨Z455,Z3692,(R (R (R Z7769 u44 44) u104 104) u108 108),Z455⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5083,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1938 101),(R Z6691 u54 54),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2865 56),Z7163,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z618,(R (R Z3994 u8 8) u72 72),(R Z7840 u54 54),Z618⟩,⟨(R u27 Z1364 27),Z5674,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2296 37),Z6839,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3076 u44 44),Z7292,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z723,Z4478,Z723,Z723⟩,⟨(R Z1521 u22 22),Z6154,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2438,Z6930,Z2438,Z2438⟩,⟨Z3260,Z7430,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3470,Z7691,Z141⟩,⟨(R u82 Z933 82),(R (R Z4842 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1751,Z6586,Z1751,Z1751⟩,⟨Z2677,(R Z7065 u54 54),Z2677,Z2677⟩⟩,⟨⟨Z497,Z3760,(R Z7788 u54 54),Z497⟩,⟨(R u21 Z1162 21),Z5136,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2074 57),Z6725,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2931 121),Z7198,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,(R (R Z4026 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1391 91),Z5851,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,(R (R Z6863 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R Z7340 u54 54),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z759,Z4612,Z759,Z759⟩,⟨(R u86 Z1543 86),Z6258,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6974 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u56 Z3278 56),Z7460,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3283,(R Z7467 u104 104),(R u1 Z6 1)⟩,⟨Z766,Z4670,Z766,Z766⟩,⟨Z1553,(R (R Z6268 u44 44) u108 108),Z1553,Z1553⟩,⟨(R u57 Z2493 57),(R Z6979 u54 54),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3510,Z7701,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z964 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1762,Z6597,Z1762,Z1762⟩,⟨Z2688,Z7081,Z2688,Z2688⟩⟩,⟨⟨Z506,Z3778,(R Z7794 u54 54),Z506⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z6731,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R (R Z4040 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1396 27),Z5965,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),(R (R Z6868 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),Z7349,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3316 u120 120),(R Z7487 u54 54),(R u65 Z27 65)⟩,⟨Z793,(R (R Z4757 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1596 91),(R Z6340 u54 54),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2577 82),Z7005,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3589,Z7737,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1013 u18 18),(R (R Z4876 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1848,(R Z6628 u104 104),Z1848,Z1848⟩,⟨(R u101 Z2732 101),(R Z7129 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R Z7810 u104 104),(R u91 Z555 91)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5176,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2162,Z6762,Z2162,Z2162⟩,⟨(R u57 Z2953 57),(R Z7254 u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,⟨(R u91 Z1428 91),(R Z6020 u54 54),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R (R Z6894 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3198,(R Z7373 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3375,Z7655,(R u82 (R u65 Z64 65) 82)⟩,⟨Z822,(R (R Z4781 u8 8) u72 72),Z822,Z822⟩,⟨Z1641,Z6472,Z1641,Z1641⟩,⟨Z2616,Z7023,Z2616,Z2616⟩⟩,⟨⟨(R Z352 u103 103),Z3637,Z7757,(R Z352 u103 103)⟩,⟨Z1033,Z5064,Z1033,Z1033⟩,⟨(R u101 Z1891 101),(R (R Z6650 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2813 56),(R (R Z7149 u54 54) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z596,Z3883,(R (R Z7828 u44 44) u108 108),Z596⟩,⟨Z1330,Z5403,Z1330,Z1330⟩,⟨(R Z2220 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7278,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z712,Z4246,Z712,Z712⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨Z2418,Z6917,Z2418,Z2418⟩,⟨Z3239,(R Z7392 u54 54),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7674,(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z916 82) 86),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6523 u54 54),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2649,Z7047,Z2649,Z2649⟩⟩,⟨⟨Z472,Z3716,(R Z7775 u104 104),Z472⟩,⟨(R u86 Z1136 86),Z5115,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1960 37),(R Z6706 u54 54),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2876 56),(R Z7170 u54 54),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4004 u8 8) u72 72),(R Z7846 u54 54),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5710 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z6845 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7301,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z733,(R Z4516 u36 36),Z733,Z733⟩,⟨(R u86 Z1531 86),(R Z6202 u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2449,(R Z6938 u104 104),Z2449,Z2449⟩,⟨(R u56 Z3266 56),Z7439,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R (R (R Z7471 u44 44) u54 54) u108 108),(R u1 Z15 1)⟩,⟨Z772,Z4722,Z772,Z772⟩,⟨(R u27 Z1560 27),(R Z6284 u54 54),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z181,Z3519,(R (R Z7714 u44 44) u108 108),Z181⟩,⟨(R u91 Z973 91),(R (R Z4857 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1787 u36 36),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u120 120),(R Z7110 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z510,Z3786,(R (R (R Z7798 u44 44) u104 104) u108 108),Z510⟩,⟨Z1193,(R Z5152 u36 36),Z1193,Z1193⟩,⟨Z2117,(R (R Z6741 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R Z7235 u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z677,(R (R Z4048 u8 8) u72 72),Z677,Z677⟩,⟨(R u27 Z1400 27),Z5988,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,Z6873,Z2362,Z2362⟩,⟨Z3174,(R Z7354 u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z7638,(R u65 Z31 65)⟩,⟨(R Z801 u8 8),(R (R Z4761 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z6452,Z1606,Z1606⟩,⟨Z2581,(R Z7011 u104 104),Z2581,Z2581⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3599,(R Z7743 u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1018 82),(R (R Z4887 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6633 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2748 u85 85),Z7133,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z565,Z3863,(R (R Z7815 u54 54) u104 104),Z565⟩,⟨(R u86 Z1238 86),Z5181,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2166 u108 108),Z6769,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,Z4180,Z699,Z699⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨Z2388,Z6899,Z2388,Z2388⟩,⟨Z3203,(R (R Z7377 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u65 Z68 65)⟩,⟨(R Z827 u72 72),(R (R Z4786 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,(R Z6484 u54 54),Z1647,Z1647⟩,⟨Z2626,(R Z7028 u54 54),Z2626,Z2626⟩⟩,⟨⟨Z429,Z3645,Z7762,Z429⟩,⟨(R u21 Z1053 21),Z5071,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1899 101),(R Z6662 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R Z7153 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z608,(R (R Z3976 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),Z608⟩,⟨(R u82 Z1348 82),Z5591,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2278 37),(R Z6826 u54 54),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7282,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z716,Z4308,Z716,Z716⟩,⟨Z1506,Z6096,Z1506,Z1506⟩,⟨(R Z2429 u103 103),Z6923,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3246,(R Z7396 u54 54),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,(R Z7679 u54 54),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z922 82) 86),(R (R Z4827 u8 8) u72 72),(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6552,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,Z7056,Z2656,Z2656⟩⟩,⟨⟨Z484,Z3743,(R (R (R Z7779 u44 44) u54 54) u108 108),Z484⟩,⟨(R u86 (R u82 Z1140 82) 86),Z5124,(R u86 (R u82 Z1140 82) 86),(R u86 (R u82 Z1140 82) 86)⟩,⟨(R u37 Z1970 37),Z6716,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7181 u44 44) u108 108),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z648,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7850 u54 54),Z648⟩,⟨(R u91 Z1383 91),Z5750,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z6853 u54 54),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3103 u108 108),Z7332,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z751,Z4550,Z751,Z751⟩,⟨Z1536,(R Z6221 u54 54),Z1536,Z1536⟩,⟨(R Z2458 u44 44),Z6942,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3270,(R (R Z7446 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3302,Z7475,(R u65 Z19 65)⟩,⟨Z776,Z4730,Z776,Z776⟩,⟨(R u27 Z1571 27),(R Z6317 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2563 u18 18) u54 54),Z6992,(R (R Z2563 u18 18) u54 54),(R (R Z2563 u18 18) u54 54)⟩⟩,⟨⟨(R Z188 u72 72),Z3564,Z7719,(R Z188 u72 72)⟩,⟨(R u91 Z982 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,(R Z6606 u104 104),Z1801,Z1801⟩,⟨(R Z2699 u120 120),Z7114,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3823,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u27 Z522 27)⟩,⟨(R Z1197 u85 85),Z5158,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2135,Z6748,Z2135,Z2135⟩,⟨(R u121 Z2945 121),(R (R Z7241 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,⟨(R u27 Z1404 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,Z6880,Z2368,Z2368⟩,⟨Z3186,Z7358,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z7646,(R u1 Z36 1)⟩,⟨Z806,(R (R Z4766 u8 8) u72 72),Z806,Z806⟩,⟨Z1626,Z6459,Z1626,Z1626⟩,⟨(R u82 Z2585 82),(R Z7015 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨Z317,Z3614,(R Z7747 u104 104),Z317⟩,⟨Z1025,(R (R Z4892 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z6642 u44 44) u54 54) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u86 Z2798 86),(R Z7137 u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z577,Z3873,(R (R Z7819 u44 44) u108 108),Z577⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5191,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R Z6776 u54 54),Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R Z7269 u54 54) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z703,Z4190,Z703,Z703⟩,⟨Z1476,Z6066,Z1476,Z1476⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3208,(R (R Z7381 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3390,(R Z7665 u104 104),Z88⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4792 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1651,(R (R Z6505 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2639,Z7033,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R Z7766 u54 54),(R u65 Z443 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5079,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6680 u54 54),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7157 u44 44) u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3984 u8 8) u72 72),(R Z7837 u54 54),(R Z615 u108 108)⟩,⟨(R u82 Z1353 82),Z5656,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2290 37),Z6833,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3073 u44 44),Z7289,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z720,Z4460,Z720,Z720⟩,⟨Z1513,(R (R Z6141 u44 44) u108 108),Z1513,Z1513⟩,⟨(R Z2434 u103 103),Z6927,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3257,(R (R Z7427 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3447,(R Z7685 u54 54),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z927 82) 86),(R (R Z4838 u8 8) u72 72),(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6577,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),(R (R Z7061 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z491,Z3752,(R Z7784 u54 54),Z491⟩,⟨(R u21 Z1152 21),Z5131,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1974 37),Z6722,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2926 57),(R Z7194 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z660,(R (R Z4020 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1388 91),(R Z5776 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,(R Z6858 u104 104),Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7337,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z755,(R Z4584 u36 36),Z755,Z755⟩,⟨(R u86 Z1540 86),Z6245,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2471,Z6971,Z2471,Z2471⟩,⟨(R u56 Z3275 56),Z7452,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3311 u120 120),(R Z7483 u54 54),(R u65 Z23 65)⟩,⟨Z784,(R (R Z4752 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1586 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2570,(R Z6998 u54 54),Z2570,Z2570⟩⟩,⟨⟨(R Z192 u72 72),Z3572,(R Z7733 u104 104),(R Z192 u72 72)⟩,⟨Z1006,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1006,Z1006⟩,⟨(R Z1814 u103 103),(R (R Z6617 u54 54) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7121 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3839,(R Z7806 u104 104),(R u91 Z546 91)⟩,⟨Z1206,Z5165,Z1206,Z1206⟩,⟨Z2150,(R Z6756 u104 104),Z2150,Z2150⟩,⟨(R u57 Z2949 57),Z7246,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,(R Z4150 u36 36),Z685,Z685⟩,⟨(R u91 Z1424 91),Z6008,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,Z6886,Z2376,Z2376⟩,⟨Z3194,(R Z7367 u54 54),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z7650,(R u1 Z42 1)⟩,⟨Z813,(R (R (R Z4774 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1631,(R (R Z6467 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2594,(R (R (R Z7019 u44 44) u54 54) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R Z347 u72 72),Z3620,(R (R Z7752 u44 44) u108 108),(R Z347 u72 72)⟩,⟨(R u82 Z1029 82),(R (R Z4903 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1883 37),(R (R Z6646 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2807 56),Z7144,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R Z589 u44 44),Z3879,(R (R (R Z7824 u44 44) u54 54) u108 108),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5354,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2211,(R (R Z6786 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2981 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z708,Z4210,Z708,Z708⟩,⟨(R Z1495 u85 85),(R (R Z6075 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2409,Z6911,Z2409,Z2409⟩,⟨Z3233,(R Z7385 u54 54),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R (R (R Z7670 u44 44) u54 54) u108 108),(R u1 Z99 1)⟩,⟨(R u86 (R u82 Z910 82) 86),(R (R Z4797 u8 8) u72 72),(R u86 (R u82 Z910 82) 86),(R u86 (R u82 Z910 82) 86)⟩,⟨Z1655,Z6510,Z1655,Z1655⟩,⟨Z2645,Z7037,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3696,(R Z7770 u104 104),Z459⟩,⟨(R u86 (R u82 Z1132 82) 86),Z5085,(R u86 (R u82 Z1132 82) 86),(R u86 (R u82 Z1132 82) 86)⟩,⟨(R u101 Z1939 101),(R Z6692 u54 54),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2866 56),Z7165,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z621,(R (R Z3996 u8 8) u72 72),Z7842,Z621⟩,⟨(R u27 Z1371 27),Z5675,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2304 101),(R Z6840 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3077 u44 44),Z7296,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z724,Z4480,Z724,Z724⟩,⟨(R Z1524 u22 22),Z6162,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2439,Z6931,Z2439,Z2439⟩,⟨Z3262,Z7432,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z155,Z3472,Z7693,Z155⟩,⟨Z936,(R (R Z4844 u8 8) u72 72),Z936,Z936⟩,⟨Z1752,Z6587,Z1752,Z1752⟩,⟨Z2681,Z7070,Z2681,Z2681⟩⟩,⟨⟨Z498,Z3762,Z7789,Z498⟩,⟨(R u21 Z1163 21),Z5137,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u57 Z2076 57),Z6726,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2932 121),(R Z7199 u54 54),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,(R (R Z4028 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1392 91),Z5854,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),(R (R Z6864 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z7343,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z760,Z4614,Z760,Z760⟩,⟨(R u86 Z1544 86),(R Z6261 u104 104),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2485 u104 104),(R (R Z6975 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u56 Z3279 56),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3284 56),(R (R Z7468 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z768,Z4676,Z768,Z768⟩,⟨(R u27 Z1554 27),Z6269,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),Z6980,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z175,Z3512,(R (R (R Z7705 u44 44) u104 104) u108 108),Z175⟩,⟨(R u91 Z967 91),(R (R Z4852 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1763,Z6599,Z1763,Z1763⟩,⟨Z2689,Z7107,Z2689,Z2689⟩⟩,⟨⟨Z507,Z3780,(R Z7795 u54 54),Z507⟩,⟨Z1182,(R Z5148 u36 36),Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z6736,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7232,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,(R (R Z4042 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1397 27),Z5966,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z6870,Z2356,Z2356⟩,⟨(R u121 Z3150 121),(R Z7350 u54 54),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z7488,(R u65 Z28 65)⟩,⟨Z796,(R (R (R Z4758 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨(R u91 Z1597 91),Z6344,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,Z7008,Z2578,Z2578⟩⟩,⟨⟨Z247,Z3591,Z7740,Z247⟩,⟨Z1014,(R (R Z4882 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1854,(R (R Z6629 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u101 Z2734 101),(R (R Z7130 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R Z7811 u104 104),(R u91 Z557 91)⟩,⟨(R u86 Z1228 86),Z5177,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2163,Z6763,Z2163,Z2163⟩,⟨(R u57 Z2954 57),Z7255,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z690,Z4162,Z690,Z690⟩,⟨(R u91 Z1429 91),Z6028,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,Z6895,Z2381,Z2381⟩,⟨Z3199,(R (R Z7374 u54 54) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z7656,(R u65 Z65 65)⟩,⟨(R Z824 u72 72),(R (R Z4782 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z6478,Z1642,Z1642⟩,⟨Z2619,(R Z7024 u54 54),Z2619,Z2619⟩⟩,⟨⟨Z406,Z3641,Z7759,Z406⟩,⟨Z1034,Z5065,Z1034,Z1034⟩,⟨(R u101 Z1892 101),(R (R Z6652 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2815 56),(R Z7150 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z602,Z3886,(R (R Z7829 u44 44) u108 108),Z602⟩,⟨(R Z1331 u18 18),Z5405,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2221 u108 108),Z6823,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7279,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z713,Z4250,Z713,Z713⟩,⟨Z1501,Z6084,Z1501,Z1501⟩,⟨Z2420,Z6920,Z2420,Z2420⟩,⟨Z3240,Z7393,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R Z7675 u54 54),(R u65 Z115 65)⟩,⟨(R u82 Z918 82),(R (R Z4819 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6538 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2651,Z7049,Z2651,Z2651⟩⟩,⟨⟨Z475,Z3718,(R (R Z7776 u44 44) u108 108),Z475⟩,⟨(R u86 Z1137 86),Z5116,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1961 37),(R Z6708 u54 54),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2877 56),Z7172,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4006 u8 8) u72 72),(R Z7847 u54 54),(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),Z5735,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6847,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,Z7302,Z3100,Z3100⟩⟩,⟨⟨Z738,Z4526,Z738,Z738⟩,⟨Z1533,(R (R Z6205 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2450,(R (R Z6939 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3267,Z7440,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3296,(R (R Z7472 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z773,Z4724,Z773,Z773⟩,⟨(R u27 Z1565 27),Z6304,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),Z6986,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z182,Z3524,(R (R (R Z7715 u44 44) u54 54) u108 108),Z182⟩,⟨(R u91 Z977 91),(R (R Z4858 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1788 u36 36),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2696 u120 120),(R (R Z7111 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z511,Z3787,(R (R (R Z7799 u44 44) u104 104) u108 108),Z511⟩,⟨Z1194,(R Z5154 u36 36),Z1194,Z1194⟩,⟨Z2122,Z6742,Z2122,Z2122⟩,⟨(R u121 Z2942 121),Z7236,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z678,Z4052,Z678,Z678⟩,⟨(R u27 Z1401 27),Z5992,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,(R Z6875 u54 54),Z2365,Z2365⟩,⟨(R Z3179 u54 54),(R (R Z7355 u44 44) u108 108),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7643,(R u65 Z32 65)⟩,⟨(R Z802 u8 8),(R (R Z4762 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1620,Z6456,Z1620,Z1620⟩,⟨(R u82 Z2582 82),(R Z7012 u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3602,(R Z7744 u104 104),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u82 Z1019 82),(R (R Z4888 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1867 u104 104),(R (R Z6636 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2786 86),(R Z7134 u54 54),(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨Z566,Z3864,(R (R Z7816 u54 54) u104 104),Z566⟩,⟨(R (R Z1252 u72 72) u120 120),Z5182,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2167 u108 108),(R (R Z6772 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,Z4182,Z700,Z700⟩,⟨(R u21 Z1449 21),Z6054,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2389,Z6900,Z2389,Z2389⟩,⟨Z3204,(R (R Z7378 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3384,(R Z7661 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z828 u72 72),(R (R Z4787 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z6488,Z1648,Z1648⟩,⟨Z2627,Z7030,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3661,(R Z7763 u54 54),(R u65 Z434 65)⟩,⟨(R u21 Z1055 21),Z5072,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1901 101),(R Z6663 u54 54),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7154 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z612,(R (R Z3978 u8 8) u72 72),Z7833,Z612⟩,⟨Z1349,Z5601,Z1349,Z1349⟩,⟨(R u37 Z2281 37),Z6827,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7284 u54 54),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z717,Z4412,Z717,Z717⟩,⟨Z1507,Z6098,Z1507,Z1507⟩,⟨(R Z2430 u103 103),(R Z6924 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3247,Z7397,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,Z7680,(R u65 Z125 65)⟩,⟨(R u82 Z923 82),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6556,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2658 56),Z7057,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z485,Z3746,(R (R Z7780 u44 44) u108 108),Z485⟩,⟨(R u86 (R Z1145 u85 85) 86),Z5125,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u37 Z1971 37),Z6719,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2916 57),Z7182,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z650,(R (R Z4014 u8 8) u72 72),Z7851,Z650⟩,⟨(R u91 Z1384 91),Z5751,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6854,Z2325,Z2325⟩,⟨Z3105,Z7333,Z3105,Z3105⟩⟩,⟨⟨Z752,(R Z4568 u36 36),Z752,Z752⟩,⟨(R u86 Z1537 86),(R Z6222 u54 54),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R Z2461 u44 44),(R Z6943 u54 54),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3271,Z7447,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3303,(R Z7476 u54 54),(R u65 Z20 65)⟩,⟨Z777,(R (R Z4733 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1580 91),(R (R Z6321 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2564 u18 18) u54 54),(R Z6993 u104 104),(R (R Z2564 u18 18) u54 54),(R (R Z2564 u18 18) u54 54)⟩⟩,⟨⟨(R Z189 u72 72),Z3566,(R Z7720 u54 54),(R Z189 u72 72)⟩,⟨Z985,(R (R (R Z4862 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1811,(R Z6610 u104 104),Z1811,Z1811⟩,⟨Z2700,(R Z7115 u54 54),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R Z7803 u104 104),(R u27 Z531 27)⟩,⟨(R Z1198 u85 85),Z5159,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2137,Z6749,Z2137,Z2137⟩,⟨Z2946,Z7242,Z2946,Z2946⟩⟩,⟨⟨Z682,Z4128,Z682,Z682⟩,⟨(R u91 Z1421 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2369,(R Z6881 u54 54),Z2369,Z2369⟩,⟨Z3187,(R Z7359 u54 54),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7647,(R u1 Z37 1)⟩,⟨Z807,(R (R Z4767 u8 8) u72 72),Z807,Z807⟩,⟨Z1628,Z6460,Z1628,Z1628⟩,⟨(R u82 Z2586 82),(R (R Z7016 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3615,(R (R Z7748 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1026 82),(R (R Z4895 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1879 37),(R (R (R Z6643 u44 44) u54 54) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u86 Z2799 86),(R (R Z7138 u44 44) u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z579,Z3874,(R (R (R Z7820 u44 44) u54 54) u108 108),Z579⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5192,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z6777,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7271 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z704,Z4198,Z704,Z704⟩,⟨Z1483,(R Z6070 u104 104),Z1483,Z1483⟩,⟨Z2403,Z6906,Z2403,Z2403⟩,⟨Z3209,(R (R Z7382 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3407,(R (R Z7667 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1652,(R (R Z6506 u44 44) u108 108),Z1652,Z1652⟩,⟨Z2641,(R Z7034 u54 54),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R Z7767 u54 54),(R u65 Z447 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5081,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1936 101),Z6684,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2858 u103 103),Z7159,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3986 u8 8) u72 72),Z7838,(R Z616 u108 108)⟩,⟨Z1356,(R Z5665 u36 36),Z1356,Z1356⟩,⟨(R u37 Z2291 37),(R Z6836 u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,(R Z7290 u54 54),Z3074,Z3074⟩⟩,⟨⟨Z721,Z4470,Z721,Z721⟩,⟨Z1516,(R (R Z6142 u44 44) u108 108),Z1516,Z1516⟩,⟨Z2435,Z6928,Z2435,Z2435⟩,⟨Z3258,Z7428,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,Z7688,(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z928 82) 86),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u86 (R u82 Z928 82) 86),(R u86 (R u82 Z928 82) 86)⟩,⟨(R Z1737 u38 38),Z6582,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2675,Z7062,Z2675,Z2675⟩⟩,⟨⟨Z492,Z3756,Z7786,Z492⟩,⟨Z1158,Z5132,Z1158,Z1158⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6723 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,(R (R Z4022 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1389 91),(R Z5780 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R (R Z6860 u54 54) u104 104),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7338,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z757,Z4594,Z757,Z757⟩,⟨(R u86 Z1541 86),Z6252,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2477,Z6972,Z2477,Z2477⟩,⟨Z3276,(R Z7453 u104 104),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3312 u120 120),Z7484,(R u65 Z24 65)⟩,⟨Z787,(R (R Z4754 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1590 91),Z6325,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2571 82),Z6999,(R u82 Z2571 82),(R u82 Z2571 82)⟩⟩,⟨⟨(R Z193 u72 72),Z3574,(R (R Z7734 u44 44) u108 108),(R Z193 u72 72)⟩,⟨Z1008,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1008,Z1008⟩,⟨Z1815,(R (R Z6618 u54 54) u104 104),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7122,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3840,(R Z7807 u104 104),(R u91 Z548 91)⟩,⟨(R u56 Z1208 56),Z5171,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2152,(R (R Z6757 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2950 57),(R Z7249 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z686,(R Z4152 u36 36),Z686,Z686⟩,⟨(R u91 Z1425 91),Z6009,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,Z6889,Z2377,Z2377⟩,⟨Z3195,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R Z7652 u104 104),(R u1 Z44 1)⟩,⟨Z815,(R (R Z4775 u8 8) u72 72),Z815,Z815⟩,⟨Z1632,(R (R Z6468 u44 44) u108 108),Z1632,Z1632⟩,⟨Z2600,(R (R Z7020 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3632,(R (R Z7753 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R u82 Z1030 82),(R Z4911 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1885 37),(R (R Z6647 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2808 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3880,(R (R Z7825 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2214,Z6788,Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R (R (R Z7275 u44 44) u54 54) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z709,Z4226,Z709,Z709⟩,⟨Z1496,(R (R Z6076 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2411,Z6913,Z2411,Z2411⟩,⟨Z3234,Z7386,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,(R (R Z7671 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u82 Z911 82),(R (R Z4798 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1656,Z6512,Z1656,Z1656⟩,⟨Z2646,Z7041,Z2646,Z2646⟩⟩,⟨⟨Z462,Z3708,(R Z7771 u104 104),Z462⟩,⟨(R u86 (R u82 Z1133 82) 86),Z5106,(R u86 (R u82 Z1133 82) 86),(R u86 (R u82 Z1133 82) 86)⟩,⟨(R u101 Z1940 101),Z6694,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2867 56),(R Z7167 u54 54),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z630,(R (R Z3998 u8 8) u72 72),(R Z7843 u54 54),Z630⟩,⟨(R u27 Z1374 27),Z5677,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2307 101),(R (R Z6841 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3089,Z7297,Z3089,Z3089⟩⟩,⟨⟨Z726,Z4502,Z726,Z726⟩,⟨(R Z1526 u22 22),Z6186,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2443,Z6934,Z2443,Z2443⟩,⟨Z3263,Z7434,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3475,Z7695,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z941 27),(R (R Z4846 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,Z6588,Z1759,Z1759⟩,⟨Z2682,Z7071,Z2682,Z2682⟩⟩,⟨⟨Z499,Z3763,Z7790,Z499⟩,⟨(R u21 Z1164 21),(R Z5138 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6727,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7227,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,(R (R Z4030 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1393 91),Z5860,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),(R (R Z6865 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),Z7344,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z761,Z4616,Z761,Z761⟩,⟨Z1545,(R Z6262 u104 104),Z1545,Z1545⟩,⟨(R (R Z2486 u104 104) u108 108),Z6976,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3280,(R Z7462 u104 104),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37999 ok37999)
