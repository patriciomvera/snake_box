import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s40318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 122058944790596) (lf 57349)) (node (lf 4228259887) (lf 131954483134528) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097415308) (lf 1144008873956327454) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007723) (lf 1112519960179884058) (lf 1007723) (lf 1007723))) (node (node (lf 7379454317793297612932) (lf 3293515) (lf 891820483728162884) (lf 7379454317793297612932)) (node (lf 1515671) (lf 837761899331797032) (lf 1515671) (lf 1515671)) (node (lf 1549304248956256280) (lf 9371954888128416448552) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 141303419347121) (lf 135805256138832) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 7895918115857467949080) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 900825490267832366) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 990866690986868744) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 94569274826792) (lf 12819095707) (lf 12819095707)) (node (lf 680003) (lf 9297915703657241051164) (lf 680003) (lf 680003)) (node (lf 1099005867797004484) (lf 1080990368634028116) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 9445881521099733975230) (lf 8707908114877520871436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3359023) (lf 15972810832) (lf 1597603)) (node (lf 167130062790696) (lf 1035944475614822484) (lf 167130062790696) (lf 167130062790696)) (node (lf 22549241934) (lf 837764099965665320) (lf 22549241934) (lf 22549241934)) (node (lf 139104127639725) (lf 974928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707908) (lf 3342685) (lf 9445723865418042146884) (lf 918828892453707908)) (node (lf 8120639541) (lf 136350985748600) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 954865387127341114) (lf 16846119067) (lf 16846119067)) (node (lf 2056439) (lf 6936606350433440595976) (lf 2056439) (lf 2056439))) (node (node (lf 1677910025) (lf 117660831580246) (lf 1677910025) (lf 1677910025)) (node (lf 9298023808194401697948) (lf 7896017195049270280216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 8265096210403906191418) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 9445777875628221857800) (lf 2072701) (lf 2072701))) (node (node (lf 11745435815) (lf 1144021519011135528) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 6862999529118679597084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 9298276029010826690656) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002353) (lf 7231916395095520575514) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 140753461313646) (lf 1543577607)) (node (lf 132503030833297) (lf 1135030264486920288) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241820741) (lf 8412553059507934543912) (lf 6241820741) (lf 6241820741)) (node (lf 69826438324271) (lf 15972810803) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316510998665) (lf 3342697) (lf 9445804931310846591046) (lf 97316510998665)) (node (lf 16711622809) (lf 131954281414720) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977949) (lf 126457260376166) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389566549) (lf 8781343808202534502408) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194837147) (lf 963877532842246168) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 1144024266716463128) (lf 12953575599) (lf 12953575599)) (node (lf 17181712606) (lf 9150548936441364922432) (lf 17181712606) (lf 17181712606)) (node (lf 139105067049149) (lf 7231916387398939181068) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7046832169) (lf 1008901980485607470) (lf 7046832169) (lf 7046832169)) (node (lf 128106595147913) (lf 1135017067730141212) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598295080) (lf 882803942382665736) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 141303956250817) (lf 999883785980477466) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 8191345257408394657840) (lf 9740061028098481635332)) (node (lf 1532083) (lf 1144052856904466556) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 131954818482216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773452463) (lf 990899682174271556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670931) (lf 3252619) (lf 8781650099156684619868) (lf 14295670931)) (node (lf 35738222026781) (lf 1117015862554853472) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1035951071141085280) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 7231970428395444469768) (lf 974951) (lf 974951))) (node (node (lf 12684861595) (lf 1026927927893983260) (lf 12684861595) (lf 12684861595)) (node (lf 106115691421873) (lf 9372062965723380514840) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852597349) (lf 1144031966519083094) (lf 7852597349) (lf 7852597349)) (node (lf 9445872510601273245884) (lf 891789697402585100) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 19998916654) (lf 109964250529850) (lf 19998916654) (lf 19998916654)) (node (lf 1679555) (lf 9371972895929856196636) (lf 1679555) (lf 1679555)) (node (lf 128108474212521) (lf 135799081926668) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211529) (lf 127555160834096) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 140750642741316) (lf 548871)) (node (lf 11879702695) (lf 116561655914580) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 8264979101420431556638) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 12617932860) (lf 16040943843) (lf 16040943843))) (node (node (lf 147336437276676) (lf 3244369) (lf 8707755023276515573828) (lf 147336437276676)) (node (lf 1466519) (lf 131952670801960) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 1135039058768003112) (lf 8255152219) (lf 8255152219)) (node (lf 1153054011731837104) (lf 135805658841168) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838725143) (lf 3211649) (lf 5838725143) (lf 5838725143)) (node (lf 106115557138605) (lf 8264898033328603856920) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 1080987067548958766) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 1152996279988125704) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 878307491728326696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 109962706780188) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 8412724221582542372950) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841401) (lf 9445804899425009385484) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 73733) (lf 3211569) (lf 129757136912476) (lf 73733)) (node (lf 132503030849709) (lf 1008923977362178134) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1008900885806055464) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 16577691740) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353873) (lf 3318163) (lf 8781695121958818873412) (lf 11745353873)) (node (lf 3825541145) (lf 864790094165835828) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 131953878990906) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056403) (lf 8117197971152999383048) (lf 2056403) (lf 2056403))) (node (node (lf 101165338640520) (lf 126456924602470) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 7896044216647034552344) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 8486511182484352008250) (lf 6510338129) (lf 6510338129)) (node (lf 70926889361469) (lf 8559982881516640485388) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503515811) (lf 107215270019136) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511682) (lf 8264979100320919928860) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266394310) (lf 1117024664285020260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969569) (lf 8707655920994969059354) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 8191237171017337569328) (lf 10134560903)) (node (lf 132504104607889) (lf 1117018065000661092) (lf 132504104607889) (lf 132504104607889)) (node (lf 134705007206597) (lf 900825489865179176) (lf 134705007206597) (lf 134705007206597)) (node (lf 13503584176538449985582) (lf 882803945067020336) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5570256915) (lf 3260781) (lf 1071977664975962192) (lf 5570256915)) (node (lf 4228341787) (lf 123158725263456) (lf 4228341787) (lf 4228341787)) (node (lf 123709890928845) (lf 139651399909502) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114405) (lf 108860778528776) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 131954482806808) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 9298113859841822457880) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 9371954901322555981888) (lf 15772459235) (lf 15772459235)) (node (lf 141304224653533) (lf 8707655913298387664908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 97318121824393) (lf 1135014320159031342) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044945627757707400) (lf 9371900838335818137628) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608659625) (lf 1044933528968298504) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506747171700928) (lf 8560280126788628873242) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 8781695110963702595632) (lf 92919001325703)) (node (lf 4094107701) (lf 954848892573876252) (lf 4094107701) (lf 4094107701)) (node (lf 9076798001593970114710) (lf 7896161319033439420456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8855513644349823500462) (lf 1044942877702815812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147957893) (lf 3449251) (lf 9445777922907221852254) (lf 12147957893)) (node (lf 68723570860061) (lf 138554572406908) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 1144037462198173792) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023655) (lf 8560136001704948105224) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197728441) (lf 8412426952121298173980) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 1035953272043389028) (lf 7852564549) (lf 7852564549)) (node (lf 115457138711704186634616894) (lf 8781541968785162420236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103915728511117) (lf 131954483085370) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 1135039057962696732) (lf 1794255) (lf 1794255)) (node (lf 136904835670185) (lf 1112518859728715788) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178765) (lf 107764756545596) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 127556637229126) (lf 1204357)) (node (lf 16040452263) (lf 126457260564582) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1080980469405351966) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399517284) (lf 13154312260) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95117487743109) (lf 3162451) (lf 1044942872669454404) (lf 95117487743109)) (node (lf 1368215) (lf 102266125287482) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 131953073684526) (lf 14967087323) (lf 14967087323)) (node (lf 1007715) (lf 1112511168515915868) (lf 1007715) (lf 1007715))) (node (node (lf 14429659287) (lf 107213659177000) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472877) (lf 954857689203769368) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 9150422829054728552500) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 8781641045777941495816) (lf 16980599003) (lf 16980599003))) (node (node (lf 160532187643908) (lf 1008898681950724136) (lf 160532187643908) (lf 160532187643908)) (node (lf 1459212463387459588) (lf 1026915283510263836) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 108203214782563847118798886) (lf 9150621006130030886998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808577) (lf 108861986488346) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 565253) (lf 3375413) (lf 129757271130206) (lf 565253)) (node (lf 106114751783057) (lf 1117010368419266646) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150867) (lf 1144008874627416104) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 15570108467) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115996806) (lf 3359079) (lf 1062958370958999622) (lf 95668115996806)) (node (lf 12416622761) (lf 109963646206010) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 1008911881190768704) (lf 68725987057693) (lf 68725987057693)) (node (lf 1728691) (lf 8781280757807751200776) (lf 1728691) (lf 1728691))) (node (node (lf 32437673615379) (lf 138551552508028) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523358271) (lf 9150422813661565763608) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 9150611983537613340730) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419772) (lf 108861046964236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8486285992611741450374) (lf 125357413204068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 9150422815860589019164) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870067985174806694) (lf 1144050660901109880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358772929) (lf 882790194729222170) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1368199) (lf 3195197) (lf 8191246178216592326704) (lf 1368199)) (node (lf 8855301943827497320592) (lf 1117019164512288870) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098999269653364932) (lf 1080969474959999016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192090799) (lf 990888683031461936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1728659) (lf 3211631) (lf 1071978764487606352) (lf 1728659)) (node (lf 138001394393243) (lf 1008922874427998292) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510330736797) (lf 1117009267364134996) (lf 121510330736797) (lf 121510330736797)) (node (lf 16980549845) (lf 127552476479496) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 878294296783290396) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9150548914451132366872) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 1144046259633373248) (lf 15772442787) (lf 15772442787)) (node (lf 139104664527037) (lf 8781496932788888633356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128105521225897) (lf 963877534721294388) (lf 128105521225897) (lf 128105521225897)) (node (lf 647235) (lf 8486511165991677591580) (lf 647235) (lf 647235)) (node (lf 136904835915977) (lf 12013633548) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482761497348356702400) (lf 8707908122574102265882) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 8560172059089269456956) (lf 110512261111941)) (node (lf 16443220149) (lf 1116978479159509020) (lf 16443220149) (lf 16443220149)) (node (lf 8120967255) (lf 8265105207707556298792) (lf 8120967255) (lf 8120967255)) (node (lf 132507192107241) (lf 108863664291910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670941) (lf 3219847) (lf 14295670941) (lf 14295670941)) (node (lf 68723570810909) (lf 6862891440528599253016) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 139654084264062) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943288) (lf 8191237149027105013768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 878307491057238046) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545776) (lf 7084306414808068325404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681093) (lf 131956832010342) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985919) (lf 1062926485121794060) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 103365905588364) (lf 109964250579008) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925339) (lf 774711505487986718) (lf 1925339) (lf 1925339)) (node (lf 9150634525732254580904) (lf 12013748250) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293453) (lf 122058407919676) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 14764703824) (lf 1335431)) (node (lf 35737416622121) (lf 139651400097918) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827023) (lf 1080987066475216926) (lf 1827023) (lf 1827023)) (node (lf 200119438647396) (lf 13288529990) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 774704907479523460) (lf 3490139) (lf 8191345268403510935620) (lf 774704907479523460)) (node (lf 1515577) (lf 117659288076374) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 131953476337716) (lf 14967070931) (lf 14967070931)) (node (lf 2056437) (lf 1112516666208354398) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 107214867136570) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971869) (lf 1135001674298916888) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 1080987067951611956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 8781650052977196253192) (lf 17114816699) (lf 17114816699))) (node (node (lf 3154452519) (lf 131952670171176) (lf 3154452519) (lf 3154452519)) (node (lf 125907840344261) (lf 7822203199355556839452) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643271) (lf 9298194964217533874272) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889394241) (lf 127553684439066) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1155205) (lf 3359031) (lf 130857453863016) (lf 1155205)) (node (lf 97318390276241) (lf 1035951072684589152) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569875) (lf 1080962877890134056) (lf 14698569875) (lf 14698569875)) (node (lf 9298240007368015970476) (lf 15838576691) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113261375897734) (lf 3539303) (lf 8781641079862801956934) (lf 113261375897734)) (node (lf 12953526425) (lf 131953878761530) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 116561655726164) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131109) (lf 693629114774667272) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426366930962) (lf 878304192119652376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228243487) (lf 1080969473886257176) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 1144024269400817728) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224768221) (lf 127552744914956) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 57727649128487) (lf 138551552737404) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466154191170060422) (lf 954873082634993692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 12013600776) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224686305) (lf 8191246166121964421146) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3408193) (lf 999895880608383024) (lf 1122313)) (node (lf 434227) (lf 138554572824700) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 963880282695057448) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735727) (lf 891820490371940420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147957907) (lf 3482023) (lf 1153049056546455632) (lf 12147957907)) (node (lf 1126003273486450842) (lf 131955757809750) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 131955758039126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443416757) (lf 7231916385199915925512) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 954870333855924252) (lf 51131384569869) (lf 51131384569869)) (node (lf 70922862567473) (lf 8486511163792654336024) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806341) (lf 1008923977697722454) (lf 6778806341) (lf 6778806341)) (node (lf 9445872513900345131196) (lf 8191237151226128269324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1044936280432255142) (lf 1116999922052169780) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876611) (lf 9371954881531346681884) (lf 876611) (lf 876611)) (node (lf 132506789388489) (lf 1112497969007476748) (lf 132506789388489) (lf 132506789388489)) (node (lf 3318163) (lf 108863462883376) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 8707755018878469062716) (lf 110512261243017)) (node (lf 93696104730989123072213014) (lf 1008893187614048286) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510256153) (lf 8486511172588747358248) (lf 6510256153) (lf 6510256153)) (node (lf 132507192074417) (lf 1112519963132674118) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250788484) (lf 3441021) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106115557187757) (lf 8264843990133075312664) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424395685918) (lf 6862999539014284247086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445854497302812360888) (lf 891787498379329544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1288063580369010710) (lf 131951999082526) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1153027620096901296) (lf 8412471988117571960860) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134706081079493) (lf 1144050658216755320) (lf 134706081079493) (lf 134706081079493)) (node (lf 140204578824383) (lf 8781641047976964751372) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 129754989961356) (lf 1008913531800387648) (lf 129754989961356) (lf 129754989961356)) (node (lf 13758931085) (lf 954857689606422558) (lf 13758931085) (lf 13758931085)) (node (lf 7449976939) (lf 98416626106394) (lf 7449976939) (lf 7449976939)) (node (lf 3195163) (lf 140750105870396) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 127556503011396) (lf 155653)) (node (lf 7449485359) (lf 1116999922857476160) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 6862999530218191224862) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 11811577904) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399558) (lf 3342667) (lf 8117459212916736180292) (lf 7379454317793767399558)) (node (lf 2023609) (lf 864783497096069160) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 1080989266169593896) (lf 1794139) (lf 1794139)) (node (lf 141303419314353) (lf 129754385449040) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 9150296712871999160344) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 1080969475362652206) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 999873890375827464) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966579355) (lf 107213927809064) (lf 14966579355) (lf 14966579355)) (node (lf 811075) (lf 810742501396086812) (lf 811075) (lf 811075)) (node (lf 1099008066820260036) (lf 1117024663211278420) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9445881518900173848766) (lf 8781695091172493295628) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 873787397950718084) (lf 3440943) (lf 17180917840) (lf 873787397950718084)) (node (lf 97318524526761) (lf 131955624009812) (lf 97318524526761) (lf 97318524526761)) (node (lf 184724396580942) (lf 864785697729937448) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091621) (lf 2023504) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671497351) (lf 3162463) (lf 8560289157077627813956) (lf 10671497351)) (node (lf 4362543145) (lf 138550009004156) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 963872586382098490) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023651) (lf 7231754255613330292744) (lf 2023651) (lf 2023651))) (node (node (lf 3825410057) (lf 123154966773827) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401632412) (lf 8264952076524132401176) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338141) (lf 1080980471284400186) (lf 6510338141) (lf 6510338141)) (node (lf 70926889607277) (lf 8781713103371979554824) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11342766215) (lf 107214062059566) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 9150395794262824747036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 9372063005305799114848) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002337) (lf 792718202181648410) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7305793455477668479024) (lf 2617319431)) (node (lf 106114751733905) (lf 1144037463741677664) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785989) (lf 8486340035802906968104) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438291503) (lf 15973376110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96766755176584) (lf 3178861) (lf 999920069864292432) (lf 96766755176584)) (node (lf 9150449853405299277976) (lf 1116998270368809024) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766869) (lf 16107765932) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566517) (lf 96766150443016) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776339) (lf 1008913529116033048) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575583) (lf 7896161310237346398232) (lf 12953575583) (lf 12953575583)) (node (lf 17181712604) (lf 8486511185782886891584) (lf 17181712604) (lf 17181712604)) (node (lf 141304224719085) (lf 792710505600253964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825541129) (lf 1035935128356700206) (lf 3825541129) (lf 3825541129)) (node (lf 128106595131529) (lf 8412670146501176623132) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404901) (lf 891811141637423112) (lf 132506789404901) (lf 132506789404901)) (node (lf 141303956119745) (lf 1044919782925271066) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052934) (lf 3195205) (lf 8560280138883256778800) (lf 1188972293469052934)) (node (lf 1466531) (lf 837753103238774808) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 1117002670025932840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773255855) (lf 1112510067393658948) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10537345157) (lf 3375481) (lf 9445732885811436437596) (lf 10537345157)) (node (lf 68723839311931) (lf 1135030261064368224) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701915) (lf 131956429127776) (lf 69825498701915) (lf 69825498701915)) (node (lf 974935) (lf 7305757404690416893960) (lf 974935) (lf 974935))) (node (node (lf 14832345243) (lf 1035935127148740636) (lf 14832345243) (lf 14832345243)) (node (lf 141300197744829) (lf 7822131141761518780444) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258181) (lf 131956429357152) (lf 7047258181) (lf 7047258181)) (node (lf 2089087) (lf 8191246158425383026700) (lf 2089087) (lf 2089087))) (node (node (lf 19999309870) (lf 963877535123947578) (lf 19999309870) (lf 19999309870)) (node (lf 1794253) (lf 1080990364875931676) (lf 1794253) (lf 1794253)) (node (lf 136905372803273) (lf 990890333708189708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227913) (lf 129754184122416) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 13288210502) (lf 548883)) (node (lf 12819243183) (lf 117661167542358) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8486340030305348829214) (lf 6375989319) (lf 6375989319)) (node (lf 16846282987) (lf 16577429564) (lf 16846282987) (lf 16846282987))) (node (node (lf 17985282052) (lf 3260753) (lf 8781541999571487998020) (lf 17985282052)) (node (lf 1564839) (lf 1134999474738790440) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 9298275998224501112872) (lf 6241869851) (lf 6241869851)) (node (lf 1153054011731804336) (lf 140754065293392) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10268893331) (lf 107212585435160) (lf 10268893331) (lf 10268893331)) (node (lf 106115557138589) (lf 1080956279746527256) (lf 106115557138589) (lf 106115557138589)) (node (lf 122610245099679) (lf 9298167915131978907694) (lf 122610245099679) (lf 122610245099679)) (node (lf 8255135803) (lf 8191345235418162102280) (lf 8255135803) (lf 8255135803))) (node (node (lf 15235080355) (lf 109964250382376) (lf 15235080355) (lf 15235080355)) (node (lf 1859779) (lf 954857689472204828) (lf 1859779) (lf 1859779)) (node (lf 57731273252903) (lf 8486511197877514797142) (lf 57731273252903) (lf 57731273252903)) (node (lf 70927023841377) (lf 96767358402586) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 130856648556636) (lf 4630585349)) (node (lf 106114751783081) (lf 1026938375871692886) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 1026915284315570216) (lf 6107603027) (lf 6107603027)) (node (lf 132507057627309) (lf 14898937907) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892837521) (lf 3514795) (lf 990900775847329862) (lf 13892837521)) (node (lf 8120639529) (lf 1008905282241953844) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 1135009372222488634) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056371) (lf 8190984947447971807240) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 16107307075) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 8264979098121896673304) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 1080987068354265146) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366109) (lf 96766418878476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745419399) (lf 13423370412) (lf 11745419399) (lf 11745419399)) (node (lf 12027664488512300269574) (lf 8412553052910864777244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 1117024664419237990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969537) (lf 8781442897289941483546) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8560172052492199690288) (lf 11208302727)) (node (lf 7084346957107568115856) (lf 1135032463510175844) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804037) (lf 7822284270745919422504) (lf 14832804037) (lf 14832804037)) (node (lf 13503584176538181550126) (lf 1112497971423395888) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10109185075051814371347) (lf 3309933) (lf 1153042459476590672) (lf 10109185075051814371347)) (node (lf 8254873627) (lf 125357748519012) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218709) (lf 963886880033259604) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114389) (lf 9127460872) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983952629915) (lf 1116999920173121560) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 9371900836136794882072) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 1080990367291850816) (lf 15369789603) (lf 15369789603)) (node (lf 141304224653501) (lf 8781442889593360089100) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 128104984289447) (lf 1144021519413788718) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044945627757707400) (lf 8265105201110486532124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 1112516660436992008) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506747171569856) (lf 8781641055673546145818) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 7305793462074738245692) (lf 110511187370119)) (node (lf 11363716799950966136882) (lf 1008892088102420508) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510272597) (lf 8265096200508301541416) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762365821102) (lf 1112516664463523908) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295441541) (lf 3473785) (lf 8781713150650979549278) (lf 14295441541)) (node (lf 35738221977629) (lf 1135043455203901560) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 1035953270164340836) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023639) (lf 8781496930589865377800) (lf 2023639) (lf 2023639))) (node (node (lf 12684861581) (lf 1135014318951071772) (lf 12684861581) (lf 12684861581)) (node (lf 141300197728433) (lf 1080950782456741916) (lf 141300197728433) (lf 141300197728433)) (node (lf 107598678076773038304280644) (lf 131956697792612) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711701987074490430) (lf 990868890010124300) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 130304812916909) (lf 1116999922454822970) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 1144046257217454108) (lf 1925327) (lf 1925327)) (node (lf 9150666052579048063176) (lf 1071955127001006092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195149) (lf 108864268189756) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 129755660517446) (lf 1335429)) (node (lf 16040583343) (lf 16107765955) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 9150548917749667250206) (lf 16040714439) (lf 16040714439)) (node (lf 200118431989860) (lf 16577495108) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 95118293082253) (lf 3211609) (lf 1062957271447371844) (lf 95118293082253)) (node (lf 2023591) (lf 105564660170816) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 837768498280611892) (lf 14832853203) (lf 14832853203)) (node (lf 1007667) (lf 1112516666074136668) (lf 1007667) (lf 1007667))) (node (node (lf 10671546515) (lf 11543904323) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472861) (lf 963864888458526744) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699514015) (lf 9297996781644673400884) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980598971) (lf 9445723832432693313544) (lf 16980598971) (lf 16980598971))) (node (node (lf 160535408869380) (lf 1008913530189774888) (lf 160535408869380) (lf 160535408869380)) (node (lf 1459221259480481796) (lf 131952939335708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214755541699262988326) (lf 9150612004428334268512) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023611969) (lf 10335420442) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 130856782774366) (lf 9463472261)) (node (lf 132504104607919) (lf 1135024766928781398) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 6862972514117985091624) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368016167116) (lf 15570722920) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113260302041222) (lf 3408231) (lf 1071965570347958342) (lf 113260302041222)) (node (lf 12416622745) (lf 963872584503050298) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 1116998272247857216) (lf 68725718556701) (lf 68725718556701)) (node (lf 9224480056518695862450) (lf 9445363544462503018504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707987) (lf 139651064135806) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 9297996766251510611992) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313297) (lf 9150620990736868098106) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658288700) (lf 9395896332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 126456924831846) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 9297996768450533867548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 1144052859924365436) (lf 1908841) (lf 1908841)) (node (lf 141304224751857) (lf 8560172040397571784730) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1630343) (lf 3277117) (lf 8707755012281399296048) (lf 1630343)) (node (lf 8855301943827497287824) (lf 1135033563021803622) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 9150449844055423057960) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 882808893070671932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3285391) (lf 1153043558988234832) (lf 10403111059)) (node (lf 855787295844221082) (lf 1135023663994601556) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 1135023665873649748) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549813) (lf 129751499767816) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 878300893853155356) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581121) (lf 9298122867041077215256) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1008922878186094676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104664395965) (lf 7305793435686459179020) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128104984289417) (lf 1008913530995081268) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 1080987066340999196) (lf 745551) (lf 745551)) (node (lf 136904835915945) (lf 9396215820) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 9445804907121590779930) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 9445615774628938547260) (lf 92919001391241)) (node (lf 1098981675520925874) (lf 1134992877669023772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510272537) (lf 8486466136592473571368) (lf 6510272537) (lf 6510272537)) (node (lf 141303419363565) (lf 1112510067527876678) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810733705035399300) (lf 3375485) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11658900736126696767516) (lf 7084252369413516525592) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658228184424664186958) (lf 1135043457082949752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141303956283625) (lf 8560172030501967134728) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282651873420) (lf 109964250300446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 900812294920142876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081112293) (lf 1117019164847833190) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358887647) (lf 1071933684510752780) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 129754989985965) (lf 954870336271843392) (lf 129754989985965) (lf 129754989985965)) (node (lf 1053962173398220994) (lf 6862945487022662680606) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579047833768) (lf 10335739930) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326221) (lf 127555966140476) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 14898937936) (lf 1597575)) (node (lf 1369129474381430824) (lf 963886881576763476) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1958095) (lf 9150611968144450551838) (lf 1958095) (lf 1958095)) (node (lf 132507057873125) (lf 16577511494) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 918820095555379332) (lf 3178845) (lf 8560280149878373056580) (lf 918820095555379332)) (node (lf 4362543157) (lf 123156846215264) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 1135006073687605300) (lf 16846151899) (lf 16846151899)) (node (lf 2007267) (lf 1112518865902731368) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 107215269789760) (lf 14429642887) (lf 14429642887)) (node (lf 139100905906333) (lf 6862972505321892069400) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 9298167918430513791028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 9445732839631948070920) (lf 16846250171) (lf 16846250171))) (node (node (lf 6912548903) (lf 131954482937896) (lf 6912548903) (lf 6912548903)) (node (lf 125908377215173) (lf 8264925057125391384604) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643239) (lf 1117024664016584800) (lf 128108608643239) (lf 128108608643239)) (node (lf 70926620958785) (lf 129752707727386) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 140753058660456) (lf 13221601413)) (node (lf 132503030833321) (lf 131956428505155) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 7084387486198430908456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 15839158380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 3211625) (lf 8560289158177139441734) (lf 9731940489)) (node (lf 16711688377) (lf 954868683783176256) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 117661167353942) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131093) (lf 8117261021547782684680) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426501148690) (lf 878307490654584856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523341871) (lf 963880281621315608) (lf 8523341871) (lf 8523341871)) (node (lf 15101313244) (lf 7896161332227578953792) (lf 15101313244) (lf 15101313244)) (node (lf 141304224768189) (lf 129751768203276) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 57727112241161) (lf 139651064365182) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 1008916278163537948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 16577003528) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304224686273) (lf 8560181047596826542106) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 1044931877553176624) (lf 9740061028098481635332)) (node (lf 483379) (lf 139654084452478) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 1008916278968844328) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773485287) (lf 1112497972765573188) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14295441555) (lf 3391859) (lf 1153051255569743952) (lf 14295441555)) (node (lf 1126004372998078618) (lf 1144031962760986710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 1117010366875762774) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9298276040562678857908) (lf 792708306576998408) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279072875734867994) (lf 963877533110681628) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 96718788228421268288241712) (lf 1080987066072563736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 64328745951333) (lf 1035945575461994582) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513900345000124) (lf 8560172032700990390284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044931881915957384) (lf 1135014320561684532) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 876635) (lf 8486529180390187106332) (lf 876635) (lf 876635)) (node (lf 132506789388457) (lf 76971183071244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 11811815472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 8560280145480326545468) (lf 6198790635083801870468)) (node (lf 1515699) (lf 1144001176435408926) (lf 1515699) (lf 1515699)) (node (lf 8120868889) (lf 1080987067146305576) (lf 8120868889) (lf 8120868889)) (node (lf 141303419363505) (lf 120958292295760) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 954862087519223940) (lf 3473789) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106115557187741) (lf 6641539518842936737816) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025195735) (lf 8264979110216524578862) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284664) (lf 8117459179931387346952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613777399830) (lf 1116999920575774750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 8486258964412544385052) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 8265105231896812109908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 140203773386943) (lf 8560289126291302236172) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1062952877965025420) (lf 1026927930309902400) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906611405) (lf 963864888861179934) (lf 15906611405) (lf 15906611405)) (node (lf 7315742819) (lf 1112511164086730778) (lf 7315742819) (lf 7315742819)) (node (lf 3277083) (lf 108864805060676) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 129755526299716) (lf 548869)) (node (lf 7449600047) (lf 1135014321366990912) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 8264952079822667284510) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 12013928496) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793767399556) (lf 3178833) (lf 8191246189211708604484) (lf 7379454317793767399556)) (node (lf 1564851) (lf 109962438246440) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 1080990365681238056) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731837160) (lf 135805524607056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563219) (lf 3441023) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021037) (lf 6862945483724127797272) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862863) (lf 1144024268192858158) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389615675) (lf 1044909887320621064) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579351) (lf 878297596123529256) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 837764099160358940) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 1135039061720793172) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9408965512754617893054) (lf 9445777877827245113356) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3506479) (lf 122060555403356) (lf 1089541)) (node (lf 106114751783085) (lf 1117009268907638868) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580942) (lf 109962706878504) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823949) (lf 14765416540) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745239175) (lf 3211615) (lf 8781650085962545086532) (lf 11745239175)) (node (lf 4362543129) (lf 139649520631934) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1008908582655885370) (lf 1810525) (lf 1810525)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 10268893321) (lf 123158389719136) (lf 10268893321) (lf 10268893321)) (node (lf 9298010295745849426076) (lf 9150395792063801491480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051153) (lf 8265105217603160948794) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 84671790792716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15503532199) (lf 107214464712756) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 900822190524940316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 9372081019704308629600) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304359002305) (lf 8117360110635189665818) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 882802289357127728) (lf 4764803079)) (node (lf 132504104607913) (lf 1035953271707844708) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804051) (lf 1080966176425066536) (lf 14832804051) (lf 14832804051)) (node (lf 13503584176538450182222) (lf 16577839214) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 3195245) (lf 1044956066809086032) (lf 1204243)) (node (lf 1531963) (lf 1135012668878323776) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 136352865026168) (lf 121510733455517) (lf 121510733455517)) (node (lf 7852564533) (lf 103363220307976) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194820755) (lf 1026927927625547800) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114341567) (lf 8265096191712208519192) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 1080987068756918336) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719069) (lf 8191147079233580695564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7046766601) (lf 131954482987054) (lf 7046766601) (lf 7046766601)) (node (lf 127556839325892) (lf 9150539909450900865052) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835916005) (lf 98415418146824) (lf 136904835916005) (lf 136904835916005)) (node (lf 141303419248833) (lf 1062934181703188506) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1188972293469052932) (lf 3227973) (lf 8560289146082511536176) (lf 1188972293469052932)) (node (lf 1466515) (lf 756690508969213980) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1135017068535447592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017742) (lf 999906881429028932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147990681) (lf 3408249) (lf 8781695135152958406748) (lf 12147990681)) (node (lf 33539064504349) (lf 1144037460319125600) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 1117015864433901664) (lf 53332690034719) (lf 53332690034719)) (node (lf 2040055) (lf 8117414143935113560072) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 131951864864796) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 7895918118056491204636) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 1117015866312949856) (lf 7852630117) (lf 7852630117)) (node (lf 70927023726687) (lf 8560181039900245147660) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 163834346553390) (lf 1008913531397734458) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925325) (lf 9150620974244193681436) (lf 1925325) (lf 1925325)) (node (lf 136905372803241) (lf 1112511163147206668) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293449) (lf 130853695766576) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1161964988953313284) (lf 3195173) (lf 120959567364166) (lf 1161964988953313284)) (node (lf 131404458762415) (lf 123158725681248) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 9150422816960100646942) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764565946594) (lf 13153894451) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 17985404941) (lf 3293521) (lf 990899676335702084) (lf 17985404941)) (node (lf 1564823) (lf 95669055520814) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 9372080988917983051816) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011597586608) (lf 999920069864292403) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10671562903) (lf 107212853870620) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 837764098891923480) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612319) (lf 8264979113515059462196) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 8560280116893024223240) (lf 17114833147) (lf 17114833147))) (node (node (lf 124256760676515) (lf 954870334661230632) (lf 124256760676515) (lf 124256760676515)) (node (lf 1613893) (lf 963864888726962204) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1080987070233313366) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023841345) (lf 103364428267546) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 106501) (lf 3309873) (lf 140752253354076) (lf 106501)) (node (lf 97318524493969) (lf 1035945575126450262) (lf 97318524493969) (lf 97318524493969)) (node (lf 6107586579) (lf 131952939434024) (lf 6107586579) (lf 6107586579)) (node (lf 139104127590605) (lf 14899634270) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968593) (lf 3457381) (lf 999907975236288582) (lf 13892968593)) (node (lf 8120639513) (lf 131953476108340) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 1144016571477246010) (lf 68725987057749) (lf 68725987057749)) (node (lf 1859795) (lf 8559919828922833928200) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 16107724944) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592303) (lf 8412553050711841521688) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 9150593969139103825978) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 103363488743436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503581351) (lf 123156845822019) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 8486340029205837201436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 1135039062928752742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358904033) (lf 7231970438291049119770) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 8781532981377116962864) (lf 13355786375)) (node (lf 8855301943827497320616) (lf 1144039662764933220) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 7896071247040891846696) (lf 16443482325) (lf 16443482325)) (node (lf 132507192090855) (lf 98418102501424) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237139) (lf 3342701) (lf 1044957166320730192) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 16107765904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 1008922876307046484) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114357) (lf 120955406614536) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983818403986) (lf 1135014318682636312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 8265105198911463276568) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 1117024661869101120) (lf 15772475619) (lf 15772475619)) (node (lf 141304224522429) (lf 7231970430594467725324) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 128104447402121) (lf 878307492533633076) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 9371909845535072895004) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404873) (lf 1071955126732570632) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770506746634698944) (lf 8560289133987883630618) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 84122371432581) (lf 3162439) (lf 8117450201319434911804) (lf 84122371432581)) (node (lf 12685090997) (lf 1026906486611935260) (lf 12685090997) (lf 12685090997)) (node (lf 8120885333) (lf 1080980470076440616) (lf 8120885333) (lf 8120885333)) (node (lf 9372026984762097385646) (lf 1071964475467087940) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295670937) (lf 3539321) (lf 8781713156148537688168) (lf 14295670937)) (node (lf 68723839311925) (lf 1144050654458658936) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 1117018063457157220) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 882780299124572168) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 1144021518205829148) (lf 14832345229) (lf 14832345229)) (node (lf 141300197695665) (lf 9371657643955939688476) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132963) (lf 1117018065336205412) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985967) (lf 999876089399083020) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 130304007577741) (lf 1135014320964337722) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 9298275991627431346204) (lf 1794243) (lf 1794243)) (node (lf 9150666052579048063144) (lf 1112519959240359948) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244301) (lf 12617121852) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 130855172161606) (lf 1597573)) (node (lf 1071961176731410598) (lf 136352865214584) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695943) (lf 8412724190796216795166) (lf 1695943) (lf 1695943)) (node (lf 200119438647402) (lf 13288128563) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 112711552868493) (lf 3227993) (lf 1071964470836330564) (lf 112711552868493)) (node (lf 2023575) (lf 13423181968) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 864790096044884020) (lf 16846135515) (lf 16846135515)) (node (lf 111830139851395718072385586) (lf 1062970470351863900) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 13087637648) (lf 14429642899) (lf 14429642899)) (node (lf 103915996946589) (lf 1008900884732313624) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 8265006135112823734324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 8560289124092278980616) (lf 17114816747) (lf 17114816747))) (node (node (lf 160535408967684) (lf 1026927928699289640) (lf 160535408967684) (lf 160535408967684)) (node (lf 11953940565910645915652) (lf 1116987276057837596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563297027211302) (lf 1080990369439334496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70926889590881) (lf 120956614574106) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122437) (lf 3424565) (lf 140752387571806) (lf 1122437)) (node (lf 132503030849681) (lf 1144031966183538774) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 6862999535715749363752) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167084) (lf 15570231400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113261375783046) (lf 3424615) (lf 8191345269503022563398) (lf 113261375783046)) (node (lf 16711622837) (lf 1008908580776837178) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1135012670757371968) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007157) (lf 84671522357256) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033204142098) (lf 878287699444989976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341791) (lf 7896071238244798824472) (lf 4228341791) (lf 4228341791)) (node (lf 8657838161) (lf 1135039059975962682) (lf 8657838161) (lf 8657838161)) (node (lf 114852565098911132447113276) (lf 120955675049996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751782921) (lf 16107724972) (lf 2751782921) (lf 2751782921)) (node (lf 7896134315035445444742) (lf 7896071240443822080028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1466487) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751841) (lf 891797393983979546) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8781541988576371720240) (lf 13355901063)) (node (lf 8855301943827363070096) (lf 1144040762276560998) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376054855) (lf 9298023796645367906344) (lf 6376054855) (lf 6376054855)) (node (lf 132507192058031) (lf 1112496872717058108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3309935) (lf 1062977062656868432) (lf 14161240211)) (node (lf 1126004373065261234) (lf 1008923973939626070) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 1144030865128407124) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547861) (lf 130851011411976) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 878307490923020316) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738356260913) (lf 9371909843336049639448) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 131955624050772) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 882782498147827724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 128105521160329) (lf 1035935128759353396) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 9150593952646429409308) (lf 876623) (lf 876623)) (node (lf 128108608430249) (lf 16577036300) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195139) (lf 103365904662576) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 8117459208518689669180) (lf 110511187435657)) (node (lf 466983) (lf 94568604368926) (lf 466983) (lf 466983)) (node (lf 8120885273) (lf 1080981569588084776) (lf 8120885273) (lf 8120885273)) (node (lf 132507192107185) (lf 1112511167039520838) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954848893111255172) (lf 3391869) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11658900734477227950108) (lf 900805697581842456) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 105784551419033653416149022) (lf 1144050656337707128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956185273) (lf 8707745983091911983112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 963877533244899358) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 7822176177757792567324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 136355549610104) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358887615) (lf 1152998479011381260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 129754184654988) (lf 963877535526600768) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832738501) (lf 8264898036627138740254) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 16577151002) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391763) (lf 129754989428796) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 15570108496) (lf 1335443)) (node (lf 167129056133160) (lf 1008922877850550356) (lf 167129056133160) (lf 167129056133160)) (node (lf 184724396580942) (lf 1135039058096914462) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091627) (lf 655411) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891648401540) (lf 3195229) (lf 8707854102468317904964) (lf 918828891648401540)) (node (lf 3825639465) (lf 125355869470820) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 864793394579767354) (lf 14967070875) (lf 14967070875)) (node (lf 2007251) (lf 76974940848136) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 13423370384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084401006900703232156) (lf 7895990173451506008088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 8265006138411358617658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8707908112678497615880) (lf 16846119099) (lf 16846119099))) (node (node (lf 6912598055) (lf 1116999921246863400) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172896167502018) (lf 1080959578549895196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777095) (lf 1135039062526099552) (lf 131407277777095) (lf 131407277777095)) (node (lf 14167680482238421467200) (lf 130852219371546) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 1613957) (lf 3424567) (lf 130857722298476) (lf 1613957)) (node (lf 106114751766673) (lf 131956429316192) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 900822191330246696) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 15838666860) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879456909) (lf 3228009) (lf 8707863110767084290118) (lf 11879456909)) (node (lf 12416524441) (lf 963875883037933632) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 123158725492832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131061) (lf 8191047997842755108872) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421711769747) (lf 109964250251288) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341855) (lf 1008916277895102488) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 1080980471687053376) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067180253) (lf 130851279847436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3825606697) (lf 878307492130979886) (lf 3825606697) (lf 3825606697)) (node (lf 128106595147973) (lf 1026930676673052700) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760168) (lf 846775145363636232) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141304224555201) (lf 8707755000186771390490) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 1062946276331094064) (lf 1188963496369373188)) (node (lf 417811) (lf 1135043458626453624) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 1026930677478359080) (lf 118211661586583) (lf 118211661586583)) (node (lf 131407411994799) (lf 107764152664132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147990675) (lf 3506547) (lf 8560289170271767347292) (lf 12147990675)) (node (lf 1548349) (lf 1026943870007279712) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 1144031964640034902) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 991351) (lf 8117360100739585015816) (lf 991351) (lf 991351))) (node (node (lf 1279072875734867980) (lf 1008892084880957468) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 11806492703664705601592) (lf 9150593950447406153752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930430971973) (lf 131955758268502) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513899808129212) (lf 8707745985290935238668) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1044936279962468488) (lf 1144021519816441908) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1486246157188972610) (lf 1080989265364287516) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835899593) (lf 98415686582284) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 120958090969136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379382255801213173892) (lf 3244363) (lf 8781641074365243818044) (lf 7379382255801213173892)) (node (lf 1564857) (lf 94569275457576) (lf 1564857) (lf 1564857)) (node (lf 8120967193) (lf 9150593959243499175976) (lf 8120967193) (lf 8120967193)) (node (lf 141303419347177) (lf 122057803939920) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087519273092) (lf 3539325) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 139101174472891) (lf 6862900447727854010392) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862875) (lf 8486340039101441851438) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933496) (lf 8191246156226359771144) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288081174635470870) (lf 1135014319085289502) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 1080956280014962716) (lf 565315) (lf 565315)) (node (lf 1099008067021611234) (lf 9150548947436481200212) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881521099734106334) (lf 8707863078881247084556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1433647) (lf 1035935129564659776) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1008900885134966814) (lf 14832738445) (lf 14832738445)) (node (lf 893035) (lf 1062947928685772826) (lf 893035) (lf 893035)) (node (lf 3293467) (lf 13153992772) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 130855037943876) (lf 155655)) (node (lf 11142328850567662002214) (lf 1144021520621748288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 9150395795362336374814) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 11812134960) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3211601) (lf 8560181070686570725444) (lf 1155085)) (node (lf 1466535) (lf 1008898685172187176) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 1117024660258488360) (lf 6241869907) (lf 6241869907)) (node (lf 1085498367919587504) (lf 130853897093200) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838659603) (lf 3539327) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021021) (lf 7895963151853741735960) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 8486511175887282241582) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833435) (lf 1071931485487497224) (lf 8523833435) (lf 8523833435))) (node (node (lf 14966841503) (lf 878304193193394216) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 864785696924631068) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1144046260975550548) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 8781713105571002810380) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3178801) (lf 127558113624156) (lf 872488965)) (node (lf 97318524526737) (lf 1135023667417153620) (lf 97318524526737) (lf 97318524526737)) (node (lf 22549364817) (lf 954857690277511208) (lf 22549364817) (lf 22549364817)) (node (lf 132507057823917) (lf 14764925020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892722823) (lf 3277151) (lf 9445732872617296904260) (lf 13892722823)) (node (lf 8120705081) (lf 131953073455150) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 1035930180420157498) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056419) (lf 630578719991365640) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 125357412974692) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 900822190256504856) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329693) (lf 9150548933142830039098) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492541) (lf 6493947545257412608012) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11745419427) (lf 107214867365946) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 7822257242551085383708) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1080990369707769956) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969585) (lf 8191147086930162090010) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1122439) (lf 3391803) (lf 8117450194722365145136) (lf 1122439)) (node (lf 132503030800529) (lf 131956697751652) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916741) (lf 9150422822457658785832) (lf 14295916741) (lf 14295916741)) (node (lf 13503516619794991923246) (lf 17181335680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 3244397) (lf 1062970465587003472) (lf 1812127763)) (node (lf 4094124059) (lf 1144019868133081152) (lf 4094124059) (lf 4094124059)) (node (lf 139103053766813) (lf 138551888281724) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980582645) (lf 107761266884616) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 1035935126880305176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 9150539907251877609496) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 9298167925027583557696) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719037) (lf 8560081960708442816524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 57727649128457) (lf 1116999921649516590) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514207752328) (lf 9298113862040845713436) (lf 110514207752328) (lf 110514207752328)) (node (lf 128108608659657) (lf 135798813491208) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171700960) (lf 1153006175592775706) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 8781650074967428808752) (lf 84122371432583)) (node (lf 1482805) (lf 94568470151196) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1144024267790204968) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762366017710) (lf 1112511166905303108) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295474329) (lf 3424633) (lf 9445777921807710224476) (lf 14295474329)) (node (lf 68723570860085) (lf 1135032460087623780) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1135030262943416416) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089207) (lf 8191201120230085984264) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 131954482839580) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 8264852999531353325596) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 1135030264822464608) (lf 7315693637) (lf 7315693637)) (node (lf 115457138711704186634747966) (lf 8707754992490189996044) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 19999309882) (lf 1035935129162006586) (lf 19999309882) (lf 19999309882)) (node (lf 1695939) (lf 1117024659453181980) (lf 1695939) (lf 1695939)) (node (lf 132506789159081) (lf 1112516660705427468) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326217) (lf 140749300564016) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 122059079008326) (lf 1106053)) (node (lf 16040468655) (lf 125357748936804) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 7896161313535881281566) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 13154803780) (lf 1941613) (lf 1941613))) (node (node (lf 147336437276676) (lf 3342673) (lf 999906875724660804) (lf 147336437276676)) (node (lf 2023615) (lf 98967590404148) (lf 2023615) (lf 2023615)) (node (lf 104576584825608357357961242) (lf 109962841129006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007733) (lf 999920071542030428) (lf 1007733) (lf 1007733))) (node (node (lf 10268893319) (lf 107212988088350) (lf 10268893319) (lf 10268893319)) (node (lf 106115557073053) (lf 864785696656195608) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579599) (lf 8486340042399976734772) (lf 140202699579599) (lf 140202699579599)) (node (lf 16980599019) (lf 8707854069482969071624) (lf 16980599019) (lf 16980599019))) (node (node (lf 6778429481) (lf 963877533915988008) (lf 6778429481) (lf 6778429481)) (node (lf 1459221260487139394) (lf 1008900885000749084) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 61029808136231) (lf 9150593984532266614870) (lf 61029808136231) (lf 61029808136231)) (node (lf 70927023808609) (lf 107762474844186) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 127558247841886) (lf 4630618117)) (node (lf 132503030849705) (lf 131955758227542) (lf 132503030849705) (lf 132503030849705)) (node (lf 102157552558725185994768402) (lf 1116987276863143976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104127590573) (lf 14899142750) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892968607) (lf 3539301) (lf 1044943972181082182) (lf 13892968607)) (node (lf 12953526453) (lf 864793392700719162) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 109964049088576) (lf 53332555767837) (lf 53332555767837)) (node (lf 1859763) (lf 8707493781512778776584) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 136352529252472) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 8486340027006813945880) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 9298167921729048674362) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419804) (lf 107761535320076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15503515783) (lf 123158389948512) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1080966175619760156) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 1135043461646352504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904001) (lf 8560136011600552755226) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1237127) (lf 3178813) (lf 891809488611885104) (lf 1237127)) (node (lf 8855234388183685070992) (lf 131956831969382) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416773) (lf 8265006128515753967656) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735787) (lf 135801497845808) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3162479) (lf 1062971565098647632) (lf 1269907)) (node (lf 105016045559963) (lf 138551888052348) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218653) (lf 1026937274816561236) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 122054918258696) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952621714) (lf 1144021517937393688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 1080981568514342936) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 1135039060378615872) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527069) (lf 8560136003903971360780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101716705222793) (lf 109964250480692) (lf 101716705222793) (lf 101716705222793)) (node (lf 127556839309448) (lf 8412724189696705167388) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789404841) (lf 9395658764) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482770504547611443392) (lf 8707863086577828479002) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 8191237177614407335996) (lf 92919001325701)) (node (lf 16443187381) (lf 131951865495580) (lf 16443187381) (lf 16443187381)) (node (lf 5839167513) (lf 9150539916047970631720) (lf 5839167513) (lf 5839167513)) (node (lf 9372022478413690945710) (lf 1112519962998456388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12147990661) (lf 3187075) (lf 9445795942803289505896) (lf 12147990661)) (node (lf 68723839311901) (lf 1144052853481914492) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 136355549380728) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658034793) (lf 8117450172732132589576) (lf 8658034793) (lf 8658034793))) (node (node (lf 14832607389) (lf 107213927727134) (lf 14832607389) (lf 14832607389)) (node (lf 869299194305118384) (lf 6862945485923151052828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 1135032463845720164) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358985951) (lf 1044912086343876620) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 130304812884109) (lf 1144021520219095098) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 9372062967922403770396) (lf 1925315) (lf 1925315)) (node (lf 8855486620552901755048) (lf 10335182874) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260685) (lf 120958896275516) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 140750776959046) (lf 1204359)) (node (lf 1450033) (lf 138551888470140) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 8486511167091189219358) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517284) (lf 13289021510) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 112711552966797) (lf 3277145) (lf 1153029265336959044) (lf 112711552966797)) (node (lf 9076653869361316282518) (lf 116559776448596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 1008905284121002036) (lf 14832853147) (lf 14832853147)) (node (lf 2023669) (lf 1112518865097424988) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 107214464483380) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 1116987275789402136) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 8265105214304626065460) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 8707863076682223829000) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368103) (lf 1035935127954047016) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1135001674567352348) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777123) (lf 9150621011627589025888) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590849) (lf 122056126218266) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 129757942218856) (lf 13221568645)) (node (lf 106114751766697) (lf 1026943873429831776) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 7084360464600666636328) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 16577790056) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113261375897744) (lf 3457383) (lf 8707854103567829532742) (lf 113261375897744)) (node (lf 12953526441) (lf 1026922979286351930) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 1144019870012129344) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389599349) (lf 6493947543058389352456) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501156891) (lf 878294296514854936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341883) (lf 8265006119719660945432) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 9298276008120105762874) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768237) (lf 122055186694156) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 26940786663433) (lf 136352529481848) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 9150449837458353291292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 1112466082901360648) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751809) (lf 8117459189826991996954) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 990888681219424304) (lf 13356032135)) (node (lf 1466419) (lf 136355549569144) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 9371810772940340330536) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735759) (lf 1062952878165819452) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10537345171) (lf 3342703) (lf 1071984262045827152) (lf 10537345171)) (node (lf 9224227824150620029082) (lf 1035945571703898198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 1008923975818674262) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443547829) (lf 140746616209416) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 109964250284060) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222010417) (lf 8412724187497681911832) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258211) (lf 1135023667752697940) (lf 7047258211) (lf 7047258211)) (node (lf 9445872513900345131228) (lf 8117450174931155845132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828759099802173576) (lf 131954483036212) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745539) (lf 9298167905236374257692) (lf 745539) (lf 745539)) (node (lf 136905372803301) (lf 882803942651101196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3252619) (lf 107763951239216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 8191246184813662093372) (lf 110512261177481)) (node (lf 516135) (lf 963857191340261406) (lf 516135) (lf 516135)) (node (lf 8120967253) (lf 9150548923247225389096) (lf 8120967253) (lf 8120967253)) (node (lf 141303419363561) (lf 1112518863621029958) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087519273106) (lf 3416479) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106115557187765) (lf 7895909108658213191704) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 1144052855360962684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284712) (lf 8781532959386884407304) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 1153027620231119024) (lf 8264898035527627112476) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134705812644037) (lf 138554572865660) (lf 134705812644037) (lf 134705812644037)) (node (lf 140204578824415) (lf 8707854071681992327180) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1062952877965025420) (lf 1008911876090257472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 9150341752166807830558) (lf 15906480325) (lf 15906480325)) (node (lf 1925227) (lf 882803943590625306) (lf 1925227) (lf 1925227)) (node (lf 3162395) (lf 130854501072956) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597587) (lf 3326251) (lf 15838576720) (lf 1597587)) (node (lf 167130062790702) (lf 1026937276360065108) (lf 167130062790702) (lf 167130062790702)) (node (lf 184724396580942) (lf 783720904437121064) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 1466448) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828892453732493) (lf 3277149) (lf 8781641078763290329156) (lf 918828892453732493)) (node (lf 3825639449) (lf 16107536528) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 109963646435386) (lf 14698569883) (lf 14698569883)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 116561319952468) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697964) (lf 6862999526919656341528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371950412022486253726) (lf 1080969476167958586) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8781695088973470040072) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11342766243) (lf 1135014319756378152) (lf 11342766243) (lf 11342766243)) (node (lf 7822338331541218279556) (lf 9150368772665060474908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 1144046261780856928) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002361) (lf 140747824168986) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3473719) (lf 140753327095916) (lf 1105927)) (node (lf 132504104607917) (lf 1117015865977405536) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995625029) (lf 8264979106917989695528) (lf 51132995625029) (lf 51132995625029)) (node (lf 1957999) (lf 16577822828) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 3309929) (lf 8781650087062056714310) (lf 11879456905)) (node (lf 16711622825) (lf 1026926277821235264) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 125357748748388) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566565) (lf 8707556831907562078216) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 954870333587488792) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 1117002668952191000) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668572) (lf 1080981571198697536) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067180221) (lf 140746884644876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288670217) (lf 109964250431534) (lf 3288670217) (lf 3288670217)) (node (lf 110514274869385) (lf 1117002669220626460) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598311464) (lf 1112492471180820488) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 141303956250849) (lf 990876586591518746) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 1071953475720052784) (lf 1188972292462395396)) (node (lf 1482931) (lf 1144050657881211000) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 1035937876733116456) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773485231) (lf 135802840023108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474323) (lf 3539315) (lf 8707863122861712195676) (lf 14295474323)) (node (lf 35738222026805) (lf 131956428898400) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 1026943871886327904) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040503) (lf 8781442887394336833544) (lf 1040503) (lf 1040503))) (node (node (lf 10537361549) (lf 1008913529384468508) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705568816) (lf 9298275989428408090648) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315726437) (lf 1117010368754810966) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 8781532961585907662860) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1044936280432255112) (lf 878307492936286266) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695949) (lf 9150611967044938924060) (lf 1695949) (lf 1695949)) (node (lf 136904835899561) (lf 76973800554508) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178761) (lf 122057602613296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454313395251101828) (lf 3260747) (lf 8707863105269526151228) (lf 7379454313395251101828)) (node (lf 1515687) (lf 810740301567524904) (lf 1515687) (lf 1515687)) (node (lf 1549291054145634328) (lf 9298167911833444024360) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507057856689) (lf 127555362160720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 103916399665325) (lf 7822131139562495524888) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195679) (lf 9150422825756193669166) (lf 123710025195679) (lf 123710025195679)) (node (lf 1153058410315186360) (lf 8707754990291166740488) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671579287) (lf 1144021518340046878) (lf 10671579287) (lf 10671579287)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 1062977070778040516) (lf 9150593983432754987092) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 9445881521099734106302) (lf 8781650055176219508748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288719399) (lf 131954280783936) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 131952939352094) (lf 15906480269) (lf 15906480269)) (node (lf 909419) (lf 1071955127940530202) (lf 909419) (lf 909419)) (node (lf 3375389) (lf 120959433146436) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p40318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49661fa902a905b22a44169257837e08728fbc8c3119623bc45487f70fe247da925d24f011548ee925923aa4ab1cb40ac861522320232929c3e124a309941318022a49f446430a524d816a1954566524b87ea101c924c52f204945a60139168a48f16741de83b6a48b022c921c7f1248322a440e81e2a477101c8005239880e0fdc1fd923b248248e41fb852107ca0f8c1ef923d0ce61dcc566851b015219aa920c3fb07ee14bc850c535214148e61fd83f7080e48e491d5169838e45a291fc8a9105948e61fb840507ca0f7c91c923d0ce61dcc33283af1ff548f62049006a47714bc84c523987ee102429083e307be145491bc773200d48d644788a1083e0f4c25b50e3a46648d4294852f21c548d691990cb0a46434a919c52b0a6a14c4861523187fe0282917c1d5024e0202916c03d07ea112c1cf522b833643c2914c8a91195489e1fc80a08a3b0af409445198a3a0fa428c52258cae193c1f95223822a118a41cc6e7069620e23c0c6e70f01488618287130eb109ce13082ff04e50b4e13082d2a43f1b2c07d521d9e5605547ee521b811648663f98855111e1082441c88307b9485e4318886a42b00bc909c08b2423107c907c7f310aa223a906c2b501e50b4e1a482d2908b0d141b846fb8dca1bea3ffc84512021ffc0ad4c6b8dca31aa905c8e10fc51bfe37282bb0bc61bfa904c6e50dfd481e47888c4a26b1b9489a51a9a35209aa902c2c1226947f62f291fca4070d143d78376859b096c09682cca403096c16651ff90ae23fe48088fea3fb1b9415f86f8a3f70a341bb51f9a3d6022a8fbc089000604d2431c8f110c547d688d87e8a3db0df401791ed011131ae2f48c6aa3e704648f8c43108c947be1be808b23db0e448f5c7f310aa21aa8f4c8a311de221242ec85d10be23f241ac8e91069479e4808844a3cb173c8ee51e38a8a15aa8f0c1551d69477e36980faa3bb06942d651db8ada1aca8dcd1b904d5469e37282bf234d476637285df0df1475e37291a6a397096c19a812d0dba0ab408091caa3ab0d0c1bb51d38dca0afc36385e50df14746354875aa39f0d3c33451cd856e0d141228370a39705ec8b8c27922e2202241bc62703f11f6e3ed883684d7096413551c98dce1c343be51c7848207d28e2c2610e320b6a8e1c6290eb9470642d88e791d2239a8dfc6cf0eb546f62ec868ca3771c343ac51b9906623928dbc2410d1946d61638f96a3671b4c3ad51b18fb6217245bc8d9116d46be37286c9235609fc37c51ad8dca1b3415a86f8a357151c2d651a990b220ce47b883290731c643c047dd8fba20e413c48b1920222c28d3c6c70df11aae3558296a34b0c2c07c510d84c244328d1c2610dce1c6435951a184be09ca886c7192219467e2fe8614a33b1c343bf519b962e11dc5884761892e05223aec7610d321d728cccb71186e0b9461d519784c21c4c16c51958dd604442188462968f1b943648b46a3271b3c3af91918d4e15f28c7c26105a5447e372918e98a71b443af4c4d865a312e1af8279223e215a5b0c6e516c1161637481a90a9e16aa2bfcc53189a11b462543798afe1a6c2c2437586f209f41ba4c5798ae313c3c78c52a31f0afc36586fca31b09f414581dca31735346d7878d1b6146260678148a30f00ec04d51858daa15ea8c1c7b1068a1e028c0c0e722ff00e404d517d86da0d9414b48bf90d216f43ecc7d9117d45ee463917991c221928bbc28b06e145d61fe803902da026a8b9c2bb0dfd224e43188f11125441e01d91069047081c13c882322e323a441e43b7870e0eda63bc6e518d531be01d83f9013931ae15f86fe91770f542af86130b82231447888ba96bb1a64354845096a3044409441df834a16ba0edc1db04fe077a5a3c2bf0df92d165a28b4716a211ac5ae4c6985821bfa5b0c2c10df92d365a68c7718fa11ac6374b4d969a31c42368c6a969b11c423b8c68968b2d545a6846d16892d56238847716852d2e5b08b5508da2d2a8b7c1ad0a8e16aa8b6c6c90ded45ae0169169811608748b3c7eb11e220a28b2c0b3016a01fc03e8119069a0af48875163a2be45864778814a2bf0df43f48861072210f4047815109b945761be855d00560e4a3ebc08b0fda1f5c4328392a2b7157430951598fde455e469889ea2ab0df42b38392a2a70df42b38031072545460e28192a29f180c0c681a9034e19a28a6c029038a017a8a5c7d91039452630183f2a28f00c41be8393032a45164348811915220428a1c4990d6545064788816a27f12741f95117805a445c045513d806244ee0df9139808a017a89bc5ff0406078a89ac6c70df544ce01881c12263158c0c9512f8032004c896c1d300fd44ae03f807d22530af40ec512785720dda892c8f711b521b6477886ca24717f4309512184f220c488fc9011071447640a88ef0fd11e8e1a8870d0f45446e47787f6a233232c45487f0a22f064c3f6880f91c2203a88ac55f0c25444e25686c10e651e8e37385070f461e02071c0d701c6008a888c4170cd9443e37481a5052d44361a582daa2170d2c38c82d6a213106c05c510787f20e82882c2b90251440e3738661220306b42d84dab9b5616dc64350ff834a16aa87ec23921f7024c0fd50f98222118a87bc1d103960a5a6c8c6e10dc6364287ac32b065a33fa879c29b05be0d6a878c5450b212c9614d82a51649) (q (ReplayFast.packedGroup 6 0x47da91ec40d080a40828add15b0e4242c491e92ed880a102c80d52df8aaa184a962c093175d456e858915b0e42103420584052036100c9629020a2b71c8420584052036101479983f5081a101410b840320424b7c33b84051ffa0f54017808b0fe222a4465915b20394b7e3b992dea5d7006c1f952e9884e4b9e25b92e5913a221a971c18324e54b8646288f1110d4b7e3e687c705760dbc0c382130a360fc433552c5a506061496252dd805e4b6e936808aa16342c47f552cd87ea4b323f1c8c311de20540f1406591c21f8c031c0650002018a96cc1fd22d14b5e0ac92d5888247b2969c28d06dd4b361c292cd09a94b46224844325754b3e1c2803d07494b362248443258d47ce37591f2a5971f343e382bb06dd4b264778860a53b068410a42d584c20b52858d0b1201548f61fe84912479457602380bb016942c68ae90b120261cb480650b1880e42c48075299817645d2860c047006602ec03f50b1881242c48ae87212532061494e83fd080643049629016a58f4aec1f952c5892214dc3b984d50a2a47c637591f0a583463c38f52bb8c1618243595299a16245743909299253b1c9c809529988064a649419016a5331024860c49107fa430429b923d82da136a858d0b107aa48f4806528ba5160b1c943c81b0ff604da858d0b1258148ee157836ea163402c809915d0e4e42c4204849108064a1c7989017202a48ec94a85370ee61fa494c8514a1630fd4858900b07a2101c7b190bd210a48e601785670fad42c61fa83d5253a48e48588f612576420291cd29d2026457439383f507ca48e295dc08d0fe222a4465928d8ace184a91cc409250e3cc480a923b02ea023491c87f1257622a440e928ca58707f40ba80b8a583402c203900ea57f4af4859840f21594af62048407217d4aee20183d51ff6405c8ad8773202219dc33552b98406087a95bc491250646ec28d52b5803e0fca959c11f01e94ac634d86a70ebd4abe3b9866aa55b1b1c3af52ab8e260b52954c38b0d65016e08f805a90a323c442852a785720dba952c527097147de1e991f6a5170f5494552a3a2c2230a950c1fd03c545768ae900aa53f060c93d529da53a060c7c881531e614a76798815102b2054c806927b1f214a6e16382f28fe721543f9529780560e4294ac153011945768ae8feaa5271dcc24883fd02da14dc26b92970a294576203915d201d49e633b876d0cd545768ae929324f2405a935c81511de209a91cc3d32472230a8aed15d02ea100c1e9926b1d9248ec461804711de205494680b501763cc40a991f6a5274a4c94a489d91e2227294ad15d02ea0f4c935923b201a230c0ab9238a527457494a929324d60ff43b98403092214dc28a88c3253323bc3fb86eb092206140ba83d324760b1c09b815109ae4a5e2228464a52b404c93b8f30a527102480a515da2ba3faa940c6eb08c9457693c8403250e021c8ae9280a4c323144789260a52323248ab84b8a51f06fc110515d881249e42038403202e404c935900f202a1dcc46188c5118e232447788f111c2234c40a888710ca227c8ae851b250b1484213515d8806101c8078409202a1dcc942900d1c360f4c1f683e307e212747c88157097610f494680b90cd619bc00780510cee40448d5915d074a3fea946c3d503fa4a2e16381e4a513011c061528389221dcc9415287880e102420183d5202e403c80a923d0ee64034942c491250714dc28d52819e6249f4764527f8a66109a93ec047017602ca93dc0cf0ec149e61ea90130c2a2314478888724e949de013924aa4eb14d42135273819e49c624e8148a4df227c469888b084d49b63f98855111e109a935c3d50c2a404a934c0270115499e21392658442498e91f888ca4c3221c213524b87aa492a92fc6eb0dce147a92ec6eb0dce145292dc2870d5e16aa92cc02b0ac6071445fc8bf072545c604487e90fd623bc47887f70fc204d4003805e917745c41fa852f117614d481651718a6a22ec8044d79804e017a45dc8bb22e235e291ed01324aa3cc28b8c52f22e148ee0c18f90a34b469407a517187ea10148064d79917610147fd47fb91a61fea45dd171247635e445d8409247a14bc92c523d87ea14841f183df0ee6146c926852f24b6054c91e525b83063e52926c52f1fdd48f61e983df07c614843b9851b02ea48f291bc67b0cd545c691d84090a420f8c1ef924d246e146a082c137027204148b8817ca49b35e491d88bb07a605d40c18f8f1fd2054c91ec08d0fd248e647787f71c4f0b1c09b4d799af20fd41fe8f2e9af334141fc8d398a5e3ffa682c52f1e69340601b8080995f1cec3a386b2968301341df83b691771484204923b247214bc20383e307be48f43b9851b0a2a06140c3925d00a6021c29083e507be496c5a08401200a1d3445d866f03fa083c7eb8c67838245aa45dce0f0dd6169c14b83690f961f34376867b1fae070445d4b418dd6014c04382dd0f0e0f941ef83f51c4e389492f85a7075e0a5c926829906d202a4335867b01863f746808b4106761dac47f8cae968334e410c8c6700e60afc5a0847d1af132be14c808705ba215c1ae81f5195d34066828d0106621dac8ffd1ff06b9497e1fa805307ca0f7c1db866f077e07f41078ecd22d23f7292dd25b07ea400a92ec3e507be19dc2ce8664a4b70f7c2009247204d48f6204852f247a) (ReplayFast.packedGroup 6 0x236a474c4050841238620d90b091bf182c93c48dd806a48ba46cc6e12455234e23e8b54919f1b8487845938dc2164a2cac6e10b291646370859087230df41c8439586fa0e521c7c37d071d0e4e1be83928de31b7437847698dbe1da23b5c6df0ed51d9e36f876687530dfc1d443ad86fe0eb21d5c37f075522f619590f2915b098495548a391464afa455c419251d228e20292bc90bf104c9234855882e4a0a426c85f10991fd647487f4903f215440f481390aa204a420c8f110810036478800c901b23c4406448f9156123a401c8ab1005226646c88ac86af23dc1ab40cb91ee032a44bc8f711e9211e47b8846900323dc400482192022082402c9011009225646988969123238445e488191c22252438c8e110e110be477842e907b23bc41e47d391de1f4a43fc8ef119d21f647788a28d2b237c34a487b91ba1a52247c899091d10be448842e87bb21fc1ee487990fa0f72420c87b07b920fe44083dc907b21e41ee4279908209e241dc83f04f11fd641e82788fab20ec13c40cb8fea032a006c7d500191f4e3e9800ca5f700dc1d052058dca481237fc7c10dfd477637491dca3cb1ba48f25223886e488a8cec6e72339476615f91d8a35f17148d751ab8dd246aa8e6c7af2399460e373918298d31b94634516d8dca45b28b9c6e522e545be374916e83bf1ba40ef43bb870e0eea1d9c38707651df6373877c964b0a9c59242db84c20b6a16cc26105b11e1637387848eff1b9c3bf443b871210ea37ec6e50df91be637286f88def1b9437b439f870a0e7a3c1c6e70f0516b637485aca2031ba488045b18dd216c22d4c6e90b5143fe37490fe8b571ba42d545af8dd216ba1dcc38707710ed61c383b48aa70e2c2a9439d870a0e721d2c38507490e8e1c283a287430e141d0418d84c6063287cc6eb21f11186375846088d31bac23444638dd6118a233c6eb08cd496e20d92fa8d4b1a9492d51d38f66474a5a3c5df168d364636e8d90a20f0e148835325887a135a453c8d3114d4c8e43187e0a6431fac3f0523986fa48e298fc41307e54bd624a92f4a63b11541ee83ab10f623c4437531b87be0fa426b48d584120a5a454c8a911a94c662b785770d654c5e1c283cd07414c563b28648a627106c988c20f0cd14c3e024930e8fd723c43f5808aa61f012c14b530d8bf21922985c7210aaa1862984c02d01114c1e1c99305a2f6184a981c033013548b61c2922c8fcf21543f340858dde3592041c083001e0212980c6cf0eb14bfe39684b8a5fb01146bc512584f21a54892883aa5170f4c94552fb80a2084405a52f9856203ca97bc17f052d4bd624986b28faf00bc3eb52bfa57e102c20690d0a5e7075414b52f19e66054c7c947fda2961ff2421c27910be210a956c7cd255a1f3a3fcc8f10ff14bbe80c81571f254bb62fa85f30a8e16c2964c3c70bdd4a3e24e8183251d4ade7968fef02aa3e3294fc7e1253723c43f5507387120fca836d06d0e4a41ca885c26122154a5e4fc8a070f1e280a44fc89f11a6219a949c49109ad4a4623c84baa51f0524939c017016548f638b8780a2e31cb430a5167804e071c04591670441323601391709917322c63f878f191920569648814a2b7011c01a807aa1631dd4109866a9f8f3f1c0ac81571e493f1e79a81531f29268e4c189a90432268a405c3d507a61cb440548db8d4e182c2d6866e9193024c48d42d784c20b5a462c1f7135122d635992bb07160fca232c6eb07121192432c27f0429214e47488b4905f4a3c42a882e903b10c4359481787fa00e40b688ca90174a4430a47f7843a20a4478881703c5196e3fe83d1915220740f3405ba162101402d8fec86af236c34a405ba162102c202901b2162101402d901e86ab00e40af80cf01f50bd60fe82c5017206de00b814e820b0b1c7e3405b87a242c420283d507a6406439686151186231446488ef11e2234c3fb87e110a6227c02d817503063e4c0ab8e2680b742c4202840d20420f4480c865b042e100c1e981050972016c29082f3058a0b1c7c9849d0296146c0a78773002e0dd43ae80b3012632d2082c15102ae49cc7c9405ba1621014206902106b2408c3b983d12032196c20183d3097612e421e85210a3612742028f9306aa0d5c201927d1d96011470e8e2108160f4c01c82c705ea041409c8267036e0314001805b01f1196e858840507a2196a3cec8ab1015196e1ea901f2032495479943d187a221942a0886521620f4432d879c921311d45da48cb83e6028232dc40507aa407c81187270c2a230c477881503ce124416282c71f26060c32d4865a1620f4420584050a6e406a3ced2ed0a6e232a1e8d0b122b60f4232dc16702950f4620584052036101480f8491247a085c1ba840d080a100c1ea902320421c9c1ac8615118a231c46488f111c2234c414890910ca214c32d81831f2610141fe840307a2087c0fe929b22ba054476584d7087a112c94b8ffc8cb712441fe927d0a363b2c3b1879d0dda124428d8221043e06cc0e381fd203a02e400d83f3244a196c6a785ed0d9e4ada91ed2ed119710141ea901f20463ccc3938615119622a43f8808d02a2054c94f8f92a3ef0e141e1922ca2b742c4202901f2162456c20584052036103420284031c46408494181852525456e85892ed21620f548ad8615247a1014201928302ea060c7998f9302a6))) (q (ReplayFast.packedGroup 6 0x79aa6acfeb29aa3cb2a6bc3dd22ae12d2a6acfed293a009ca63808aa9a74f44a68c6e50bd94f4631e86370e1e4f42a67c575270d53360fe80b6a98f4a6ca6394cb910e107aa64c6070c0a112422186b2a98f01143f487ed10da482c02e84730755531641e8884a98717f42af86130326530640988cca97f221420e54bd805252ee9f588e929731f9c44740cb81961f52a5bc1c5222d52d63a484d4a96722b40a754b190e222229dec6030cea083c20d925b277a18daa57d20f011152b620c8516a9574ee495d54a98c26529e88c808aa94b009ca51c8e92943483c045549f89162102a4ec4051fd5526e1c3854b0a8e008c1dc83b70822488aa2fc38728bd52662d08296a92f10441db54958176461a99ec02b2679524e301866aa9231374387860ca91f0fa40559188a6a700ec9a9548d8dae4682a45d435044604348ad5489901e064a8a2d1450725521e30781f2a90b0f3488342d78e260b5a899c0312265520e2fe9344a28b45140c954818666208aa3fc213016d51f62aa9386a78310349e0547b91aa51e60c280b2a8ef151c3595369a6d21f82a3ac1c500c551ce24d8499288951c642188eca8df069c0c6546d8062159c1ca546b90e221e2959c02b0722017421e92b2a6a7033c9a98354a8d317f442054678a8e06a40c653dd87864f72a32c7730cc9518e93e834d22b9518620c818724f9517e20992c6a7db05349f6814891df105402683b711de0ed2a2ec3fd02ce026aa2dc2a10de151661488214a8af20541c9541ba8361d82a2ac4db09ae1b4438786b2a8a71c641a5877ea8a30d240a6544f8832060c93e544d912e1cc2a25c0c1289307b404e54478942127ca22541787f20e1405e8183093a02cc05b83f3002e082ca0b814ea88b15c42bc86b2a4f302f493c544388d60eaaa20c2c5029950fe0d4854f031950f62b393f6a8770efc9165435808e02fc46a89012869458e2ff916303cd50e601a844b264e03d407d86d7024e4682a1bc297286b049c8ad54338232119a449c391112611fa979c1cd25e550c6367857ca85f1234a16c40f1079235605988d5016950ae1a382d4a85308441098296a84f11149e95425830a061c14b48d5869a2352a11c4372501508624183f2a83f058c067814ca83b10641f9541b830250661f9814d282f1c6c16a541581a2116c21d541384fa0622a08c5ff03c5503e20d80b2a81b013c0288296a65b103499652f783024bdaa05c0cf27de4622a04d3d307e5501e093930ea80b4aec89f54038cd6170c33754018bfa079c88e808ca7ff147c28b93fd8ee6150a9f0c38727c14fee0928296a7f3015c14b53f78bf2184a9fac3fb0e9e113426e53f3805e02243f6917927014fc6301913ea7df13740a693ed869222b29f5c1c522714fa61df803d08964f9e07a80fb021a4f961598128a7c74f54044536b8aaa4daa858c41321610b2e01c80a085930b241659124a26744cc408886927014f86301931ea7bf1d2489a53bb8d9a4eea9eec3f70aea4bea9ecc45527b14f6e07986d901e94f66206858907514f5e017856323f14f568f58392a7a7181c9e8c6050d654cce079933301e94f3e2c38668a79b1c8425a53cb88aa0eaa9e4c6ef0a56363a9e3d2f50d66181c1f953c58aea4c9a9dbc027276d4f0e1c283f707e54f062ff8840a77f1ab423153bda35619a2941c603082619c494153bb856a1bea9dcc0d108754ea60df93a925f94ede220839110d61fcc93440fd8322099c07bc0fd002203da94fc1bf1af349a494f8d78a3f347e41c953b5804e07149c093231af14ece1fb85710af20e6c97a84dd0c3e0fca9d8c49f0d654ebe94d9268a0e70fec319873d8e9e1cf497a90730d654eb61a388aca75744f49d4d29f24d14e9e20d927ca74b115462c53a3a28244da9d0c3fb273f1d24319539d805a023c9cdd11d226d4e663f4808ea72f161c1d653958fa21f3c3868784a7270d2c38c8784a3b715cc8ed53918a8e16aa9c7c3df07d618da9c6c1fd04394e2e2188462a713180c33a8636a70f180c3388636a6c712149b153858fe602229c1c86d10c14e062b1839290e713d44538872a6ff0fdc2bc863b0da20e929bec6d10eb54dee43687dea6f30fdc33f85750c6d4dde015917926794dd60f98098a6e700e407d53718ee614529b7c29726db044c08b8022a6d71c8430b5369901a064a9b3c7250c314d962ce83b2a6c7148c25b513f882e44fa9b0c39f26bf1b542be535d8aaa10f41d2535b809a008a9acc7250c294d5e2aa8192a6ab4c8c1c9535381ea4d4636b934f856646829a6c3df01354d2e41e88c2a60f0df42b39306a68b4d140f15349a61e01ea9a3c1e32546184a9a2c81f1105461e1fc9186a6870fc4332534182aa023299fc02f267b11041c8533b891604da99cc4470d654cde36485c50a8e15f299ac3c307454cbe88d848b265e04d2999c6d923414cc688d848b02724cbe005883ca65b16241d6532b858a079a994c02701114c9e1fa803d08960e9295fc02f07214af687b8252a55717f441e528f877a48b2941c59d0cd149e610780b6a48f104c1da4c9184063242917c1fd245717f40f15165882a014c05c514f805a022a879c59f036143c638c834b05a942c62ce83b696ab014c42f49018392073c14b48f7882a014c05948f587ea4bea478c3e9229d22fe1be88be91df011c8b248db8d42) (q (ReplayFast.packedGroup 6 0x2f4a8a5331858e17fc998560da5ca12e2b05c5d906f158260f4816b007202f404c560787de008ab02c20f2a29580ea6d8420aa73083ca9c5601a9b6109aaffc4cb01f557f60078098abf700642c283b6a7d700a49f555f9881a572a46bc81f11ad52e602683b6a6f7151c2d45139a972017a32dc32d10450f66022913926f64cb2179c72905e50f5e1eb800b07b204e4163865a82730b1c0ab8138abef0ff40b39302abeb014c85855f382c24b8aaf8c0cd024a03e2af7c155026957b68ac808cabd71064059464b882a223444288a910fa13dc279817508a602e41dd81fd0b0e192aab7c5252add57a621088bb084d53b61f194ecabcf00dc1d155e58e5a17e492755e384b60cd44214593833615142c955e186221d72aefc41b00a6168c1db55dd8812108a95ac4a105a24ad2aedc60307f6540c91e83f2abb317f4163883f2baf452caa3515580624554434914b2452159c2fe91472a8e185c13382c50e420c92439c3ff03de027a1d5c04508aa21cc1d555d5890a4bfaa66d11b22c204dc0f081752999574e2fe95d188464b8430955cf80560e42ae6c3c325f518761fd83f10c3a1372ae5c045075957260df805eab8f15c42bc92f509a94c960a89324a70b046423148a189724e1445055c581aa10eaab0d561011d570e1b3824cab831d2c31a54b5892214dca5a55bf91ee140c56455bdaac20232a40d48103cd4fe602a93f8ab770fe41cf520fa41e23a2adcc183029d109629a8424985f1bbc61755b780760e92adac0430fb956ce00e801301f156c6672847b199956be2959030a4234844044531f870e4c7aad6c545224956ae029841507694d962099364ab530ae41b955a782224a02ad2c28d04fa04a2ad1d20b1112109a95ad2b502995356a6a805cab43222420f559f837e018aaced16103c1566e1fa83a4ab3308f41ba559787ea565601b83a480cb01943f655938eaa1d4c2bd559182de03daac7c4cb0da21d5aac6c50706a21e0aac5c3fd02e20282a4bd281292e118a075c6dd055a04043fa40db81d6036c0114c9580f2179c1e64c93955a2b0416f8ab8970f324c64a8b8305be2e1a64acc9305c20b9464a4cab8a52107a64ec59d00a6118c1dd4c93970a324c1758c9c9937562c65a8c9b05be32aaac5d58b193a0b9c64a558b85c60bb4649535580564d54ac3410b821e042c0115589a42e107aac3c02b00b95616017808aa6e7097c1329372ab071d3426c55818382320aabfc5670abe3d6a2aec55d072555f63399506aaf7070410e55798ada4bd29f1c02f27c555de08a8022aaeb0fc41f486770b2e19a292cc5a3077535961be92589abf0fc41f486e90dce19ba6acc11300452cfe2b38f80967b1c0ca898733112e240a59dcb3b1ab22cf42388b3e9ab311d42398d649677356459d847d1abd313610c8199189955ce2af8c5caae314a4ab7c4070849516e90b8420a3df0fc41f186730c65363e35e945a97c716e45f14d7fa3ce23ca6bec02f23dd35ee37486e70cc92d1602a83b691a72d144698d7b08e611bc6bf4d7b9afa11e46c748d388f6234c23a8d7aaadb171c8d5556ba61e0202ab4cc611ad616ec6ba55678bf2102441e52378ee648da27cc17508a613e2a62d4c5084555964458422aac71fa40455561a2b212daaafc88708415576203955baaae55664439552aaaf1214203884089bf1fb494d9179110e0e4420f843d0a42136626c83e309bd55561a68214aaa714bc20f5551a28248aa08bc117021a01f2894c07d00fe0684894447f88aa11faa25c0332895493e927808eaa9f00dc1df88eeaa9b1104aa5c391113e12daaa4c3ff22fd551e2fe81e6aa8b01141d555438a5e5506220841f2a7f485c1c8553d805e0222a9dc07d00fe0434480534d80664d348ae5539883602d2a9bc60f03e954d69728422a8970ffca2555338836457231ec7830efa09f434c86fa8c6b18d41f2863caa6306b42d5552f8e1a54b62809182aa57177c0ec55298a02460c35490f8aa4f008c92881a7052d1c3e387871107e554961608128aa470cec3b355218b6a233a0f2c20303c9547e242883eaa3b0f0402690b0aa370e141fa83f2a23f2d1c88f83a2a95300b42af94a88faf0df43eb55198e124802a8bc6c109661ccaa8ac053082a02d2a89c7030ecd54467ff950f8e4a40128cec7a1069e19648ce550d8f1a35ce198835c9adb1a6434e850108c60a343c04d698ca61e0a631c32f06b9317e6b48c6318be16d462e4d699ada16ec2dc8d689adb35cc2db8d6caa17101c20e91e909e554261ea88890841541e3018638aa0b1c343c052a5890a4a92a81c491082e0fcaa80c675083619a2a7fc409084153f62c48874a2231dcc88854fb8aaa16f2a7cd4f7265921d62de87d910e953dea5888e8a5274a4c1c683c6a9eb0d443c254f38bee1c8431c54f188764f4aa28d451231153be24894aca9db0fc431b54eb87e2135aa74c04f22f9539e29b9370a9cb00e40b680a0a9c7113c99c54e182be4622a6ad4b9083d527624b814ca52753547f6949d1fd63fa47ea8fed25260dfc20f888529be3fbc05e918718de057c0f68f8d1fea122c95554df817a45d2949c5210a5e14a47f78ff102da112c9495371882e4dc2a6ad4d51d89537620f94db910e4a6c8a7532ba28217f4420848326560532a6cc155091612da097d141253617f4420808d025e) (ReplayFast.packedGroup 6 0x5544558df0aeff056480c577dad1a05caa3cc04f28f15dee245815509715de60c181b7836e4422bbbc3e307e218e2bbac05111a95dce10580b6aee31ba43758053077518761fd86350c3a18eabb7c409084947ae04791eb07215ba60178153058e5ba4047576d8916121475e576b8812101c870576983d65d9e3aa8634aecb3b5c2998eccaec710242029014aec34104bafc52d20655d76292853320695d6e81c97598ac65bea6acc071017e5454105820911ee10541c38047006a5c0c8ad9251024e50d4b8886a58dd20eea038c0bf2a2a082c47b84152d0e011c0e981cf1ab201c41db83b50d4a04648874d59839e074c05f95150416082447b8415070e5a1c023925111de5c441dd86e90b0a3562babc047006a0f1403f575583d65922ba9d41120554f1e1fd93c6aea30fec31983f109a92bbe1ef8aeeae9f1034aa2574d8d0210641078603255d5d2e06793ecae93101cba3c48d107950b624285ff28594cb6022932cae8b122c2428fc0ae87106402380bf28f544b602380bf006a44b2ba0c25f04c20c92b9fc26504c20532b9ec0b302fe2352b9dc02f24355ce62208d7cae6f10640c180b3044e02e29d8c4a127615cd620396eaae67060c93d5731a5365c82b97c3912e5b485c213572b880e550ab94c3e32e4f0fc431d5725a94255bab91c3d503cd5c86443956eac3b49ec0b1961cae3f1024b6744818dde1202447c81f111d5c761e783b6ae37106405c571987be0fac31d57178d321a9c2c057158c0a16aab89c7651b3d5c463758119052d5c3e18f813f064d5c363a59504a9a31ba4a68570b8b3a5402b84c24f04a20adc0ee53fba7f64d2243fc87f11094c562079314ae0f56a412a4d59808e24040388d58ae0b1b3c2c05703824a456ab80c3932dff485cab756e38ac65b8ab7ec0bf016947a61ea91e8adf700c48a2533182ae4cc2626c2a31899526e351949aa7d34fa491651f582aa47d242ec79710b90eae20583aaa6a74d4cadb551f880e547aa0bc419282d04e62458138aa03083ca8056f980624e02b7bc029270110be1c0842eadb30ffcb6c56f5868656a2af8c0352be1598e1989662acb70cdcb2d45938b6e164a92cc41324b14d3605d934caa330cdca8c5279883649e246cc5b711b14c169828392ade710640c3834f017153961fe94e4ace70c34b3956f18f6a4812addc03b2b7556de1fc95b6addf04448f852238dd6488a8ecc6c923b12bbe1f5863895db17fc0f34ac795da2b1c3cb8aeeadd75bac210564987f65922b76c497263d5bae90b8392add31fc41e8c5ff07a15b9e2968422adcb1d54b6d56e387265b8690b94feaa7b121427a51e9890a1494320956f23d213da8e7d1cf0cc943fe2a385c921fd4c9695f93252a79489e01d9226a4f7058c93d56df877e4beaac3c0452b0d5b7620295caadb7125c0b484dcadb307bc04e56d782d64c0ab6ac6030cd15b4e16086fa917f162445f56d1806e0f0c89656cf805e550ab66c55527115b2e20883f2920b2414a9156c9901e2062b63d5b510ae0d72b62c4072d87516c8a956c1883e5afea348886ad7b11049b156bb87f6135ab5cc0d90045538687b8254a6ef4ddc3f654b78ac652da954c3892551506e008801528354fbe1fe816d019e125c9f794e0ad6f00acaa156b582be033c95956b3817a54e2b58c15f25c55abe2aa95d2ad3700a4b4d56ad83b62a22b55c0292d5306fc89c52c78d961bda25fc385088612fc96356a78bfa5a960f181fd2a295a8e94d88872bd15a861bf8485081620f2b4fc6690cce0d44305969d8a0e1e02b4dc1c529854c5e01e9316ad330fdc9675697a4162224aa95695808a4f2ab49c0450fd221b49e55691896e101ca9a5559a5365562b47c037077e0e7aaa8d551110d5a36067814ead1710c42305689890a50b2b43c047017e54e2b42c1932d071554993466d860a4eb2333c66d07d6199aaeac5252ace226caea5681819e051a9e5c40b279559fe2c083f70af9198e32f866307e559f63828732a56f1b141354fc79f8e4adab3dc6b90b7659e615586f0acef1cccb3488f8aceb1b0c135485d854e1adc171870506ba21743984c778bca31dab39c2af2ce31b4c8d0566f8f6e0aec89a566d899e150ab35c6c70ded59a641a826aaccf1c149005665869e1e0ab31c78d0ed31c0c3b456618642597e1a382daacbb0d1c33555ef8e66225c47251f5891657bc8fa808c872b155421e8394acb71c243b456598aaa4f8ab2ac6cd2ca9595e1a18372acab0ad437e5653856a1b348d05651862e1372b27c6810e9618e2b26d2e10c29592e1a3918eac931d5431c5647a2f221e2b22c3870712569ab21c925004559063cf9134908b0aec3d58844ac7f0d3403e807f022e049c0d08296ac7b1b2c5b0563b89160b1c09c87fd03c958e615e8296ac6f0c3c1ba520fa41e0232b1ad263043d58ce29794dcac63148428d562f82ce0282b16c07d0bce01eab15c0272c53022c94d888729fd589e3a986b2ab6b0104ada562580a6008ab11c4db09ae0fcc3a98741088a4aa2b10c15f22fd533624582c72999587e1f7866eac3b0604067941885e70d6417941e58bfe079289cc045227223a2b0dc0c32a2958660c68022ac2f0874414923f228222340f183d5084158562ff864711ae078a325c053111a192c45483db0c89584e026807eac23114c1dd560f841e)))) (q (q (ReplayFast.packedGroup 6 0xb1c0a9959d27314c9694d88632649613602983b4a3d700bc26a84db087a05448f546458dbe1b84322584b892e05a426d579382c6125ca054e7382c65e4a3a9d7711ce515762ae87531fc5612622a8cba80cb06fc032914e8ea748e43a9455d8ea600bc2ae91f8b08f05bcbdb455d8aba611ac22c3df07d2106498d984509b9611e2b3901eb08307f48b552dd8a6a4b72c17c1bf18c15de6a50982eab3f1274bbc455da60a1572925c16309b115763a9855d1afa00bc04587ed24164a6c44394ff207a109cc2084792a3a567c7694e27880e14a490a455d8ea6611c017808b0fda45e42ae929b110e1fa488d921b1afa53fc21383d3080e492c21e84ad0e42109c29085352072409c817903b09b221540a8816302de05d47cc8e271fe5611e3a9802f01161fb48bc83930ac640dac22c74d0a81610e0a98ff4af6705bcbd9558382de560ac20c8e920255fa606697e885fb0cfc17e88acb07f0abc549583da5ee45925eec5bb17b960ee3678582b0471024c11583988125ceac1bc86d2db960d6202973ab067536c4745831855e0a5a2e7c5cf0d0d60bea7f842121d7101c875582d80a610541db982baa2a06b4aaa582984da03dac13c8612679609616381e4b04717e432358218812550ac0fc45302ea54f2a5fc52f297d6076940851eb03714bcbe49819881252fab60c37d2d815afeb5f956ea96352c49e55817a5c21072a62c52f09165312a41c48b2905605629796c0b027080cc08c5ff2689603e2c48a4eb01b2104468580b8e4a467ac04c72d02ae12e2c03d20b22796016a7f887f90fe1922c01c8892ae160060d081d8afff0d041b857f7868208523a9c7532fed5ff639685fd0c2d5feeb348848aff30e4c8bdd17b0c2d5fdebd2901eafeb033401157f386b2408abf7d38b16a15b0e21890f901e54ae689b926b2571510e2e383ba8a2f148428b53078bf2103441e4edf8ace06fcb7d4e778f8a0dd2566c455141521ee1a287828ea72b3473b94432fde1d4c76f802b10f60f54983487bad865fba247c48f10f53b7ebde8edead8b0b145764753afde510c3a996c51fbd2296aab88a52a79516e0b68b508ea75fcc015841b2fde510c1c6945b00a65dc4bf2845b2fea38143a94d658b0e3592a2dd45b1fb15fd6ac38fdca99b055ca6657f3a8863b0a3a9c3fd09221d4c226945eafe31c6c16c57efa8863f8abf6c2c715d91d4e1fe849128be5f44a72875303e55f961da83bb0b3a0f3abf1c5a70775510e9829442ab0f1104297972ea8ab23a444388632b9e2224905888510da1014aa2846f2b0d510ebf197e529fe40f4a219013084e5154bf5c52f2051510ebf28405008a44f420f87e10fbe218c43694432b9d5fa60678188afcb222490581bf00c6221c43195cf101a5f9499e9028afcb047c21e81bf00565f92bf3c02b080a550aa2ac38707fa38ec71f8421084e101c29090310922540c3049275207e4dc422d816d28a92d4691180fb01ea0acc5a857e582da03f2bf1d3051da55f86b588eb4afbf14bc21357dd8a4a3b3abedc59d07755f6639697d78bf21852beac53709a95f4e3bb871eafa30ff40b684dcaf9f19841dd4e77a60a39dabe6d67b2f9722dc47556178a061502742c3571166236273bcacd01863abc0158f49037e44e47b395151bd307f4b0b4acd959a37a4bd28e849bd32b3473b8de8af7b17e4aa04e77a60a5dc473b80bb080a5ef40188e97aa863a5a6f4cacd1bd25dc4a2d8dd8959b5e9480f930515995f262459566af8f11d451757c588a203e2a2cc28d28b15f0e24295d4af83122c9a257a78ee614dc3e757a58bfa55060189306a9971234aec544f81765ef2566d7a501765e9c5669013080a513c818852900625ef4aa09028a89f101471d80330176011c1be8419289e5184a3c915d1f364bcc03d9175205214bc2458127052e084481e93c129955efe0189542af7b00cc1fe9303013a5eee0b881f2ac7f1084931d26304392b36b1f868701760e341e28accaf7305ac04c563f88360e341e280330176011cb1f891d24a15ede01a8125019a03d2bdad4ff27474e8c44357b38e9a14dc26c5217a42e5be2bd8c589169d5ebe14581888fab07fc10087d4af5b05840a657ab821a0a5aa2dd153080a516a08ec125019a04720a1c1831e6d044e0898142af5305bc26b57a7af4a10548ae8047070e00cc92880bb11de0f04bd390370062158c1c991791112109c297917520515e9e0fe87e2af4b4c1479d57a3881253fc2c39509911a22a45a75305a2a600c42b391792a124c12bd0c48b2bb15e7e90b9570a93304640c448dd87822374a4c83b6af3b0d1c10a57858a76358a5a7c5ff2f092b6656c8075169d5e6e0c3821322c95dc620a9770af3348a489152738832060c939814eaf2f488c01156518bfa064ca608616a7df0d540af83fd092e5394b2893eeaf2b005c1fe81670ec2028c04d562f87fa58bab18c213030e44223f1c5fd0fc54a362fc888711a25774946864881a7034c0a7528d8ec658c23f1c7e325195e4e24b84dcaf2305940f9578fa4025e3642387d4af17033c0af80f4af131274b465787a8aa0fcaaaac8f72aaa5452bc2c2030c8d050e1a48143031158fe02380bb006649f4b1f915caf07057cb4056ed87fa5bb2b85c6032e15587624b961ca83f125ca0f4251841602dc1a18250adfb011cb7e578182a2) (q (ReplayFast.packedGroup 6 0x515ca08440387f602fc0e9915b024e5c0c33f96fd041600d46ac80472d0e5344a1a86af24a244041f785ed27be18ca1e8c6a303190e3e1c78047006a0f9c928944b00e20e3405f820904160f446ea811687a300d41f39251039e074c111822f20590e3e023803507ce494420c83eb07d20f7c2018d59289601c405f968701620f440e9867f071e456cb818ceb049e094c09384672fd206240f596f500463cf444a8031317522561be88610bfe20f423fcf37090a3cd21e8d44b071a5d5c0d980712eb23ce21c7c047017e02c420c83eb07d20f7c6ac944b00e25a1c0e9867f22b65c0c675975504a6047c0c497932dea507c0b19899087a1d24162855509b614841c7886707a222547bf847f1ed10f461e88868a86f149479b4ced8812101c7bf4ceb808e02fc10580b10686094a615cceb185616e467653fb8c7218d43028580a3a31a748e852d7a85a221271fc88f2edd224e22a83a8822f5c0ca1b40719ab201c4449820b0412045c91c838d017e0f140e9970322b6049c71d8e3f052d1876017929b10c602241c9839102a21872350c6070efd01c608b838d0d4201c4bad502d87ce4e3c57786cf0b021a8c2a597f5052d1a86449838d205a1a8496b975703d6011c05f84190166060ca3c820b03fa00bc1c696870cfe09541b393fb0aaa0e4c434886b22961fccba9808f2f0205546fa9434a5af011c05f84190166060c449820b0412045c1c6968707f612443aa91eb0a064b5c1e2838707765c541f952d78eaa0fec0f5802f017e0f0433f98a12eaa1554303839305b621ac3f9808f02a20c9426e80ed22b51a861c69757205a106405f94791126082c350988f25ae50d2350c67f022e0f0481680bf1126082c8ad965931065c1cb43820b0412106405f947922b6049c35096590efe1244a4595a12c8a1452a45c0bf22b6049c33f96870a425624a455883883202fca3c8e1f1c4650d2a45d6872ec6522aac4c3fb0c5e133cc41548b806a0fec33f8047017e02cc105802f2b120e4c2aa94d10c66522c1f79250acb312441fd8537316d40b61c697571126082c08b802f071a0df405f9687078219fc451970322b6049cc5e81eb04aa0dac2a0965927f615541c9886122f21aac444902cb17b082c10486a1006a011c05f968705aa62f4067941f317e623cb9e92d79c524b5c70558bf87d202bc0a758bd831202cc1f39251052e39146fa96e91c1559661fd87552cb156861fd83f30c4247aa449c0bf2a2a0e3408b975b017e456c08f8047016a10641ef9515247200bcb4395a1203e40f480990310a521154449843d088240a4c228ff52f265ba47cd55a1817e456c0938047016a1064a8a838d2eae5c0c23383e7006a49441f583e907be100c0588117005e5a1c33f824f04a607ac1a183730312033c01198bb10d221ac8a587f3011e0544ad0814d2d8a4082c5dc3930722155421e863329a210ec3a1873725ee062c35955a1819e0544ba5814d0c664e4c2aa85dd07261f1c8bc85212b415d6e0e983c4a05b1074bae90252dce40b26b0c10d031122fe2b1903d117e404a08bc0bf022e356cc5e4125824a01f26adc2231529045e02380bf016202d420c84032a2a44b41be9687317a06cc0e781c903be5d6cc5d812b006a045c233818906a25d64808902f091a11542ff93451ab6190c6b058bda25a0e34bab58bbaeb238dc71992f71f3162e63aa984ab16f1d248f55441a8822bb2b13c50308c51d063a09626b0c71b9437486970d46618a355d019203650b481046a18d421aaac5ac61f09a962ce22280d101e935d66ba8d710b72318209bc13707b6079ac21d8431f3562c69bb808eb15f0c5407c44818a6a1202c56cff502b240a2c55c2fb029d18762aa843d0c3962a6a9381ab052d596631a97772cb2136ac53c153011d62961639722b147594c07c58a18cfe18d431b938904aa093c302966f220217b2c4fcff90a5a3fc29fdc03529a218d43a896732cde0c4c2f681ad313e114435893fab13f00d4bdb80fb04ca0a5ac4ec1eb0c6a1d449e8589b8e524a92c4cc3fb283e49ec1a4976905aa22b43038632a98f1014a6355c183d65702c4bc3f109b959660a89658b12b40a40aa8f9ab1270c0407d572dae5a0e4a8f0d1e11d995d9e33f9766a80f1d5430e4083806a01fca038082b123619c970976eb11f389496b8e08b08b05bcc22588dae861064140827d2869622e0b09188b1131ba437285f2aeaf02fc6ac9756b10f10640c180b2b10b43dc1275883b10217b4880838b0a9a0fcac40d1350df61b2c26e587f86ce094ac3ed17d04a561ee081805cb063097cc1858799c4e40bac36c68330d961de1b593bab0eb1bd4a1258738fe2452c9175871858e551ac37c7b5277561b61b5824cb0d7128c1f95869a85a05649cc58678e4e5f5ac32c8a92ff32234a7f4e018ace5fe25a2c59d26ca2d1433291cf08c61aa43c04dff9bfe380414b58638b0617c26e5c6a90ead37266e58dc9052d61869fc845f0775617e3738666b0bb121425a585b8b0e608ac2cc3db09693b9e2428ee6b0af101420e5855910e481cbeb51f98aaa47e2c29c6e50dce1f3ab67c2ed151d1dd620296ce841b1a0c209859d0eea2d1410690f68eeb1a0c3ba553faa7e1082b09c3c12c256146b9c8f00abcb0564af247758826167485885f3168a015c37a8297041b08343ba8666b09f) (ReplayFast.packedGroup 6 0x1d540b781eb07f619fcbb397552eee2bbc2b6857307de137422293c699c312740c18148969b02f456bc3ff03da00e404e4901858a23560c1978887b300a41ec48c1819e5eb2453c5f9245220448a58617032a22961738aec914706cc0304881af7a3ff21ecc1c507b121d61bf84850c1b51acb4a448187fa517424b816728350eae43a95f8817f152430640af890a0eaa038c0cf26550096b4380251c8a01c424080bf008e5b440129771015e10244408dd91bce16244518de508325bf40fe961491475dc46ec80bf008e5b44a1a8de6890300dc05f80472da20e1401286a30d2e0a4c2404881804a5dc470d80af110240b401680bf008e01c4b6880251d321064b7e81fd248922060578071017e011c01296d1286a38da240d44b230e15f40c695b701be008a057ce23004901c601280711c25009603880472d0e009405781251cd902be01280bf2d0e1204057954f202921e60168837a94255c2240c0252d0e62348199687017e009405780472da262342409021074e228c79e9039289614a41ee903c9027057c8c34481b11a0094b43903309025a1c1d3988d114614a4a6e4481804a5a1c81043dd8bfa157cae840af804a01c4b439006804b01c402380bf015e04941ee8e59070e545492881fd004a00cc9228dd687bb01c40238125017e0dfc206803524a2494c1f396fd03fa17fc1ee8dd722ea026c730815f2f8237da1eec1fd03bf00b49224125870a00dc92840af80e202fcb438d59006a62340579175289622fc09288a31ff6461c0a8815f2016077c85a90bd1f7241dc125c48b07ae57620efc1df216e41e47de88132add077e7c8900d1fd612341eb95d4824b02bca2580bf22ea6234023812507f2461cb6896d702be077c1259249081a0f7424090df20fe5774409d33111091206206837f083a221c44292072f924fdc2af90dc87bb3f347e795dd0abe345a125c0bf008e5b44206837f289650d481b85f91ae1077e206837f1fda077c8678fc12f42430a0efcfed081a0dfc7c994cb203d073e8c3803500fa039cadd4125815e512c05f9175311a00d46ac8071008e5a1c0e7812528f23ff49a680b102d650cc0ef9003225a074c8ad8ceb01ca039c34185d90bc64014125906f3122429a125c53b1699073e0af8125269902be057988d1ab25a1c0e78f63005a228c90d90ac839f02bc6ac8f31039e103cb0141cf815e356480540afb11a073c79b988d0902073c7cb901b005a02bc92490252bba0554a5740afb11a120405f804712025b440e7902f0b124c9c2aa988d005a02bc0d981930b7a204c46041cf890224041ee81cf286a10341bf901927b217fc242946a839f240424083dd0b12138405f80472da23564b43844b264e4dec05781cf11025234af8846715ad02be9938047017e456cb81812711aa220405780b10412082c08b40af817e06241a180af19d620dc12543dd817e011cb68840d06fe40747cc848d0a5211542ff887907ba4d1443888a71bf9220602380bf089605bc25497b711a912a622598448903240405f80472da2621c2408f371e7250d47994481808e02fc01a80cf070a008ca45915b024e5c0c46a811f2da25a1c2c29887081a0dfc6ac88a51d2a53e429d902f0b12406c7158e2f204a00b42ff92492c2a365420e8d8b18f2338411f88871112115c6a1929b10822204626808f09521202452c0bf008e5b44b438385006a033c0118585310e3564a45915b2e06049c74a88d51a4202c40ba94f90a7622942c49435203211542918d8a914b10341bf901d204e14a422a85ff114953e61ef844b308a5e4a480c07112023cba0efc5b30b120f140ef548b8392073c01a8047017e033c97b973d01620f9c1f498bf0416008c8c4818d02c21a9c16a5479817e011c09280b5083202c401a8d592a7606241e281d32e052406038802d1ffa103490d4125806a356402380bf0412082c08b81d312020f140924ad788aa2b5a9dfc585031a4efc1dd54578a92183434c857c9ae355c444388852aae5d1c81395f71f3133063778d9a83bf01fc0ef8d7104763302a1ad3df27b149162ff9244a7bf21c4c01502d8812486c00094f89857157c6154f69934a063c4d84e978d521d6266fcc971852063c66f488f911e10725a6d0e308aa2d346c44d8d88aa363274ac11108cd395e2a08d9e9bfb0ea432184f29a2f4b849fb48bf83d25ee21c7c1fd22b901c6bd28071071e5a1c81e40d7912216f2038d7bd071e3564038838d2d0e5d5c01881b3117e40da038c38f203e00c405f807122ea0e3c02384091a2e3a5c06b4d17881245d401a838d04be1ac434f92531d2a1144b6b844106aa395c1c88dfd2662218206bc0bf03a6456c093970322ea00d4023974311aa14ec1ef83e701364604b6b815101ae057c6908d170161348610595269a2f02fc0e9970322ea0e3c0c483491a2e437c924907f1f9e11041638d209a2f00c47b44b4d88aa2d340c78d169ed340a429284852a9901c6b4380711ed23cf2448c89111113da60388f331bc60e3c0388f3a9bdb1064a3c4deb80625b8a6f1d6e122a5356e43096f888070e2c1f083ef0c725c1431b438f871e5bf405f8d59071a100cbab83c51ab5100eb7e820b03fa512c03880bf03a619fcb8180311bd6504444a88190aaa45e4a688403072250d42208de29bd75bf410596871bda37aca1a48958062))) (q (ReplayFast.packedGroup 6 0x550c7128e27242a38b429a96591c8d2ade0128db9111e383c01580bd2a72390c204954322ea3892559d2391c7600946dc970b296e38ca531c0251b72223c70792391c76018472186032a02161cb6e8257a75e21ba083ce05004a36e44478e0f04ca003c01f80531c2e0184721820f0836041c6e892391c76180c33a86690b0e5b7443788772536218c3f3932902a24aca083ce0500a6385c0308405007e003c0128db9111e383c6da80bd1b1638ec015837d0d5e1a7c12b826122a6159c3f196fb0b06218455b8333036a070c43687d31046041caa2488f870a00946dc826304ca223c71684070a52107c442886d2d2a506c70b488f804a09ec1448129070a1ac41309435017a00ec63791a91b1649440f48df11c76014c7048e1725020b1c2028a631566551c239888ea86b00946dc8dd1004e50d40298dd71c2d50d61c2826304ca4f7aa0dc05327bf00f4011488187ee0ef4440537387f64f829adc0530072008a9a6c20f0836180c33a8668a65b009c909532b84c609941c3935aa60f05b49b95163870e01348b15273817645fa8d4c49d24e522f614d82df235222f2964c0470249494e01c9245825203ca8c0c1ef2461458e01a9250a25b03d415980faa2330fec9e8874f0c6942f60298415070e61341db92230b42586285ac573278d3ee62048fb90841429e8a7911927ed41be99384911f7b515ca8d4d2180a610541c38d209f73221c90390b49ec707142de4ee79dce3b926b8c053082a0e1c1e78d21b09a57ecbcb4ceba1f20eea596c0092acd22fe8be87ce914f155421e83a285a3033c16897ac9147089c8b24815a45e459228bd4a7216908d647b823522c912a62a685aa87571b5c3594061804a0dfc1d580bd22ea00e445f8d8b00c23b2c7668ec51da61cb4beb88c3285a5f24bf08ece80c30eac01c80bd1b1622fc8ba840d06fe145c40980611fea40a46b88f9a80c30eac05e851710260fe401c88bf22ea10341bf83a7004a085c2fc84a900c2205430a86130e5a15549499106902b48a4446955280c317e440983f9070a01148ba840d06fe3fbc7ca8fbd00520b1caec841915da120c40c914b22c20fcc9058871111a230cbf8974f083a184c2398555165a0182254d01909523fb2355cff32f423e6228bc6ab075600e405e8d8b117e45d4206837f0a2e40147fa9029102a3e6c9989826902b17fc8ba90292d62033c0af90bd2061145e35583ab007202f445f91750a2e2054bec8de31fd1205605e91750a2e0dfc46192292f922234ab788152d62378c7c748159bc6400228bcde31ffd12a6bd08f92875700941d58ecb30663a7223fc72d0a5e3ee21d5c3ab08fe52941ec901c88ff0eac79c932d10e222244748f32875711fca528e231c3e11fc01383ab06fe18fc28b906f0952407c80c8815260e558a40ac4850916406caf98f928a2f17fc7118e1f004e00f4206837f1fda145c80f83f70aea0e949938447089e4064bbf93d330d2023c80d87e90832205441e45179fda009c28b95e52031145e7f6844b264e0fd4bc98555114d11fe7998dd51ba20eac206837f0c7e17fc4518f3b0a2e12a479a847f3029228e6ea8dd1007a0dfc1fb867f0aea0e94993843d088e113c79a852f27a618cc43a87211e6e429ca6b481589064f0a28bcf2d081a0dfc40a8f350e5a5f5c461922910da5f24a169307111a5d3c7928f370906107422981830832145a40acf2d0bfe112c99383f52f2615547928613058e348446143ab8d562054a528f3907563cba40ac6ab102a33ac451447f9e6a11fc24595f31e4933aea528f35081a0dfc2ff8ceb2be653147924ceb9e6a11fc79b88412e41228e35594a5102a3cd47978f2d081a0dfc99e886910c2452c998942d15da3c944808f36902b44b43558815294a37446ea8ceb1e75205689686ab004a529402283a71e5a3cec79783fb0056205479282c715da20648a5920b22f221c444695cf07265b74ba7976f0aaa161c2378f3f11463d8a40ad41f2f260b1421e8aed102a573a896c6ab2c565ef479746ab9c461aaa85ed17f2a3e0f8c8a59440a16b4c9c2aa93f6a15b536ca7f50a7890610649e1507f82de1372453d2f1011a229c3f850798ae655e26b8c5ff1ae12cb68c383f92b6e46040788b2d031e2c7a83bc453277141be1fb803d0aea19fc1d28447313940b61fb838502de1d54916844b264e4ecc7e7c3e909b93f361fb9316895305bc225932707ea15bc2bb84a925ea5244a8d4fc5807222fa7decdf720493ee6c2a841c9ec71a0c9644e61830602e2717c41928f538ae24e8183295937f61fd98b89bef4f7cb4a4dd7a98e022a6cac7490c69350e24897d4845b02e411680b2910315d41ce42f5830648ac17a95468d57220435580bd29be00e445f8fed1a86362e1ff94489a8710341bf90c70bfe350c6b88fc49a8717fc206837f2d62033c0af90cf22fe12141f18883029a207cb624d21a2c22bb2355cffd1a8634843558f329ae3122c1638883103e2bb26acd77d25c51aae80c803106fe18fc6ac815102aa3e4c97186ab2ac5356601898b09a873ff44408d211a8605bc6ac81eb0eaa5d04675901d0757158c2c481c50755356602280311ee210341bf808b0bfe1fc43f4914b0fa620f45768133058a507c7e24d4380623fb480f83fb1e665ba47c98497283e058c162974b22c534860128eca99d7) (q (ReplayFast.packedGroup 6 0x104c64e44c982de588a25fc4c9097d0b2612d82c8a7670e149d9464b881e192ababc71507e55d4e0df9116a4db00b493692eaa96314a4a5848dd809a237291bc417246d500694d88872fbd24064809400ae9f111c95d574baa6a12da973c423087a4b9aba3c1c11ba1485e90b8420ae8700c42b1972cab9300a4ae450b58ada42d244fc393113e12e2ba0c03b1bfd5cfe01394c6ae4702f42ae420d877a0832128d539009e083c33c825131094ef6a9c8053277953a6a9c925b29d15c86015913d0fc21f7c905886310da22241c8954508d6107ab8dc85f001e37faa6ac40529a95c56356857cae0f19948e7923cae0b00f46ff5703a2da4b1c96752d9a5b25452b7ec503271532e665c8cc508da32eab7ad3bb01e55b8e3778cc4adc319641a7877eadaf0064009807e845f08bc94e56d5a3165b54b68c7912da15b563c48d4eada31e5c6d956cb8f121e3c6a356c585121ac4231569184560adcbff4b3f8ac62cfab43c22f30014fbe22593ee8cbb19740d684a885a312841685625adbe0efc026949b29f152c6a58841eac3302ecafb5439806e033c0b1844b28725286a5096daabf3149424296909117222cab755d9ab6e489c31784dca79b56dc319843d27995756bbb84daaba315242be55b5ad06448aad0c4170cde19a43b9868c87d7181c1f5804d2d1e50d421883b4ab1312741c396ca859707bc165557da992546aabcc047310d558e35984470875555e0b5917eaa9b621c0c191a900a25e7405b553b8306146aa3bc49909360fc420b87730ce655f431b86650e8651daa80c387070a0f1448e52d1a5a2506aa7cd6df26be5a3aa7bc5092f9d536e1dd865515bd532e0aa9328a98b1024aa94a8b9702024c54554b587f652d2a57c0472e3552b60d4854f0b5952860b780cf3126507aa48c7c10bae1be2a45c2bb0d921f0c37d547b8bae45b2742c6e10a8a3a12a3ccaef0cd551ae358869f08a151265f58be70f1e2f4a087c10d021e02caa20d0e315aa2b842368ad0a86b5114b6f51f389224dc48f98854a8370e141fa9502a75f02d41a680b2a6b7141427e83f2a60f0fec3a4957ca5d7055404452b38d961bea40fc81f03cd4abe8a0972310814a260538e5ca4d753dcb6e5253867e1c7a097d29b011600140975245805a52a41ea921a9c8f014c20a83b69c87106c97591089c77105c957426384c609941c396249c5b180c1fd95029c4b076403d4e17804a1572704d5b510ad2aae55a8aab05ce2b8a6ffc3f70aea0ef41d04dd1a26e080c554d26b0439041e0df92fc814f2aa471d8dff014e041c10b8e090186545413d828703ae37448a7929b110e2aa447492b303ea29f2704c107042e2aa42ae92c91c1d37fe6e89873229d37460538dd09b9b01bc03480229b93106c8849289016d370e4438dc1a282504226fc02f27c6022c0a884de9b730fdc2ba8632993305040b94abf87a6552a554caa9014e374455f8e0f1c4e35f4716843d0882389460fc3fb02de1d5424884dc957f029c6e8802d01164a6c44394ff1c86180c1c283f7014e3744045929b110e53fc7219571084e38b429795031c492aa6704810715520d6472380a71ba236e4046929b110e085c55f97df1c492afe142827b06de098412f874903e2326a554c0a7020e085c60f8aa9006a030a554cc1f1c12041c10b828504f60dbc143825f15522a4c3178abf006a075c9294c1f84c6099460f8c99004536e6130815902a63894a0f8df09933029c0838217050a09ec1b78047018607c45494c1f814e041c10b828504f60dbc0f889a8958b275c557c2df13d1029e0538033020e085c142827b04c2097c557804701764944b6c8919122e0dbc48d82df1c112abe70b8e0f153a041a053ce17020e2abc05381ef1c1e2a7610b855c814f2abc053827b050e041c10b81d71c2e1abc34f825f14fa2a3c0c78a9d0b0600e4b6c4aaf9c12041c0538db904f60a1c10b81d704c2097c55781bf14fe0b7c5404aaf820e029c6dc8217050a09ec1b7828703ae06fc54140a7814e024c048898184f60a2412f8265248904c61308265028e5cfc05183ed24a1029e131826500722b1401180a5014e028c70b8107155e0ffc1318265158a008c01f8053193200a413d8287042e075c0df805f0fc21f7c4068c1f17e2098c1328aaf24622b1401180531c2e09ec1438107042e075c61283c904c230844c0803f07fe0a14144819304061f4c2aa8131270e057c6ff4c9984f60a1c10b81d7050a0a246e08dc32266372464c96fb183e155410193871b99326613d8289050a0a1c8998dc9080a3264338842127464c1a64cc4050062097c9ad8393031e32629adc86910c2452c4369137075a37342c396d4958b09ec1438107042e075c70b82850512097c5628dc12266260c4d58dc91ed217644da4ac5837e260a557c27b050e041c10b81d71c2e098c132855d1b8206fc014898322724d6c72c4aa984c2097c5548aaf05ce2b12983c1bf1b994ace0df8dc2a4a72a0c0c78aa89c2f36d470b80471b71385e6da8029020e06fc89c80531c2d38ce225930689770f6c25d4e0585ce551a565c567159536d61c2803b24a12ade013921a956700cc9954a6383d25392060ca63018245d2531c27b0512097c132816d24a5223e239841e820f38140128db9111e383c0158107156e374491c8a631c76385c5598e430812) (ReplayFast.packedGroup 6 0x1f143de8c910c1e359ca7282b301da0544c7c8f2701d25c8c04c4d67b1da521a648c1511f8e625c6ab866b192252349d04d5787be3f3a2d7c1510d2e0d0cc7b98cd31da36a407683752d0216bc7e384d929d64c6c3a487bb0cd632460fb8d571ace3e746488f8a9acf054c7958c911e79355e7ea8c911fed16be2d7838727ca0134c7a4d53a0523fd40ab8f9a959f14a49244ab1956212bc2598d669563354c2588d568b5f36a434b834331ce63b41ba98f7319a16bc1598129056652340a8968101da1364c7c8ab100ea019c0398acf0cee6372567d65531ae317ca5685ad07165ae2558c15122fe0f7c1f28a7b0cd63a5433b8a77078a3fc456782e9156163e6a4695b68b5f054407698e709b236a434b83432d0263b41ba98cd056616bca4698fb2b6e63e479358fb82a203b426c82b32a924684b29807500e61a6c3e385b10cfa317cc6b58f98566523407682b32342594c34e869b0f8e569c2d8868731f201d403985f0b1f314640a884d914e663e22d7c15101da639c6d4869706865a04c6698ed056616bac7cca7721864c1486f45af82a213641ba948d2b6e3c9c2ae81d70b5e6376b2987c68b5f1f0433e98d7079216ba793cfe91e4e3ffa2d7c5af18bd3c9e0ab8f8e95a355a42fa98d694e705445688a7295b73f540ac81571e4d29ee1ef83e30a3529dec6e8adb14f6139c53b4adb89d213ac56d469785661a5cc1858f7b1da0acc1a0836ea81f503c10a58f585664684b5c869b031963ce013984eb1e30d0c0c441ab868206acc1858ef8f122f62c76c2b331855f8e02b84132fc52ec65f4878917d52ea6c5f98cc974f2e9c5d88477175163ae0a98f8e8d2f1a5c8d05843b0863ceac74c385078d639e1599670b1cb1f048d658e380c23b22c70cf3d00c23cc2c4bc3e5312d637e9788fecb1bb2b9456a84f114f1636e28f8540b1b31becb3787c309b141b6c6c906d1fe96366394872721392f065dc8bc1095a2eeac6bcff31f32055c8134be397ce2f8c5be54f18c725ddca7858d580d604a2c69c3df07d2634626e8542b19f10ec38f86b2b19b1b9c1a29830b1970d0437481ad3061632603a91049b5736ac52b58c796e616ec5df4be597ca16dc5bf58c3804a04a2c5fc1a9318536ae2dd899a9b530acc19f98bf2341320e6418dab1b51631625984b11439630e0d796b895a312cc2588ad0979b11b44904bcb92b62564236896896db0cfc16a4b6596ca2db45e584f117b12db627584e917992d965b38b6509ce2db2c60c46b124162fe34c82d495a729cc53584ad14d129ce5398ad3095e2b8ac5ecb8f172e12b45c556b981d25ae20cfc1a3033d553e05d954eaa6354c41dd552b857e54aac5dc659042962e630583f2b16f0f0c02381cea523122c948977ab16b14c4392977a9a2f345ca7f58b1aade2224905914caf4b1254249974fa88a4c9a980c41726015a961fe94c9316a56da980c491070a0ff40b693270896576426b97d10a6e1c3c9805639afd24fa29ead1cf2a094b7e01593d524d14a4e37b916d0d8e18ca8a4c20324553ba601980bb013901f620d804724b601f403f93af021e58e20cfc19f00453b8e38a877c957f110455f95429b7f0df4a164dbd883645223f1c0bd316e17f410b8fed31621f8c771837f2f4a4b7c770848307f200ec94983a1073e1b540308eeb070a36fc6de841b2e9e0fca3f1cfed017a54540fe8ee90fc63b82774c0532d663bac05e951503fa62c42fe81e322c2585446185870c26391c2af83bd1dd14b7e41e886111865a945a68ff5042e454c77083f925264b7c88356a5907e452c05e96a4b16f2b5c7fa58b188121014775960f1dc553ae1f294eab1430aecc4058938d7a363ca26d44d11c9623e0148829101a0642c46d88d20c606fc786588d8382071476e58858ace157c84d5383a706454ac01d8032005620e22795b6a3231a648c8586b8a96063268dcd1b05be351ac2ac5032865613635686a7094545460149150b08b17f4bff8616b04f0b1c7c75819871a159cc0190369c0300c47004875881621d2c0ac6990d4e160a5afc021031a1ab4353855130d52d4e356869b08a12d265af8b4908da2d4a6d3c10d190b141c0c44c839b4e320c2da8c849b4f16ec2dc8da6b007157c2b190048763488c01183b10236119a165c16b059560068c782d5019e1284a0c41d7851609f40eb57ff903e2332a60c1932982448aa04c38528e65022bfac44f27a15f86a3994ecafab0714bac57cf8c06105c9e157c1ae62453abdcc03d288a0e82bd6c027106d3586ad28d60aacf559cc0c579787d24ecabcac1ef0126594c07b54d5808a5352b6ad2bb28355b46109910885970ffc16547fda6761ff40f051b98e0a1cc46bf920085630ac4b384c4b8dc20a8c0cd8c4a99bb171c9c84bfd8d7a46e46c74bfb97f6335c5fe84f119d12fee66e8bfb09ce300266ec4e909d633728c5d6d523165b446a8578984fe0a440945625806e589289dc029227550d61fb9434af0300dc1df804d01015d9e0df81c11dd15b563b196d4ad971e44b65543987ea50e2badc2a518c5100e1c28402ab8307acbb3485d865621729a9c15f26a54f061bf93c091df098c477549185765242a28c0cf28a1505624c9414aa9f4b24aa7411d8d025702024c04902395bf60079794ac470464b7e5423822a508a70fc0a71c3d3a0e0538e82993b))))) (q (q (q (ReplayFast.packedGroup 6 0x62fa2cdc1fb04e2036407482f7061a097c2f694d13062166c0d48a772c0e633cb2298be94ef0fb4011454f83f60c2c17b830d0566097c53b80ed312e4f945b18a8d07da124c24a849121f2460c07480d904e2636457187c506c617ac03c98d50bda5344011854f14f117ae2fa910f0bd52b8e53b8ae3151b07ec1868a7701da0c2c26e83e127ca355c1598b9f0a6e03a406c8b7b24be011c5d380b882ef2a345518a91154229d45528a7d0d6e1e240bb4ba78682549a5cfc1fb061a29dc076830b16c64f946ab98970a821ec43e283630f862e7437494d100f217aa5cec1fb04e2036407482f7061a0acc12f818b11ba3a54c674b6381b22d8a5bdc34317312d8e15981fb061a0c2c53b80ed16c61bacb2280e905ee507c18493e51aae01b4c768b9d31e23a542a0804d0f8a0d8ca938b7a973b14dc28183770d1a0d045bdcae5153d2d8e9f28b63004a0acc0fd8a7701da4f941848b7b0dca0a4c14786e92b2e0ddc538853703b2320c74c8e811cd6389c6f34b6394ee2d8c1a293e505661ec45ccc02506ed2d8e0fd827116c52dee019958a96cb0ddc346828b03b255a25b1c1fb061a0c2c53b80ed27ca355cc4b82f70566097c53c80e903160d0c1b198db15c712442a0418b8716097cc18930f0316008a53cd2f5319d29de0fd830b061a03b426c406d83f60c24185806d01da501a036c1fb06160c249f28a7914ee01b253cc033246129de0fd830d05ee0c24b9488c080db07ec185830914ee299c53b81fb061a0c2403698cd16f6097c15997192e520c2c9f28a7916c618d4124807300ce01d45728341319660c41bb83b70dd61a8c372867d16ca5c8c74c4a7784be0acc0fd830d06125c64b94806d319a0bdc9f28b7b14f218d416e8b9931ca1dd453b807300ea317cc658ae494ef07ec186830900da63345bd825f05665c64b948a7914ed2ad60c696b894f30d0cb888515031129de0fd830d05ee0c2403698cd27ca0b745bd8b990c6a63943078b6314f229dcc18836321c529de3758a771bca3a440aa8dfa94f32b8c53c833515692e66b8c86350c1e0acc33f867d06ee0ca41a1834116c62b949dd90e315c52b9603380b895c729e45718ae1156a2b9409686b70f1246e25bdc1fb061a0c2431a87c50a852dd653387759f322e64813406d81d201b20d1c2932ee901b60768b6703f60c241859407061a18d403682490cfe0dac0d1854314e6409a0d1c06d03f60c2418580ed280e0c3431a82490cea0dac2a18a731ffe40ac6f5901880db03b45ba82b303f60c34184863505160ddc5bd806d16ce0c2ca039231034601d4149825f261e19f43e0972916d65c6417b98bf1182317c1db8b89204e2e647e18fbb1e521dd47d94b9982aa3ce25bdc2cb01852dd60fd830d06122dacb8c82b301d203645b4c05116d12b4e74f81c51e8d29ce5398ad296d30a2c1498b6896d70f841f7863a96d3549c05a4b6787ee0e925b1d71914f65c9c28d4a6d8a3251020d1c1fb061a0c2431a9719051606840d180b500e629b2538c7c506ed29b612282b306ee19f40ed41fbb1da0acc0fd828b06dd255e23b892e859b0cd4166476989d60cf43b445af85d259f20fdc1fb0b6659540fd98ed0b5e16cc15981d89197255c01145af83f6232c07285af31da4d446b38a6d14df01d40614a6994d22f945ef4a6994d22de42da8b7a94d316e42dd8bda8d2f0f9cb0f41fb856607ec36986970f6e1bea34bd8ed03f629c446580e50b5e1a5c1a1828f31ee63345378b630f7629a45b3916516d52d9e159812901da01d4033807317a652bc6e4916501724bb498d9249219929a60768a688163011c0584b63b1da0dd2534ca6b08ee29a2538c7bd06e929be2d780e517aa16bc07281fb172a03b453895990f762f9a0fdd65314de03942d798cd01da07ec5cc8bcb31de2f52538ca7114d107eeb2980ed1b526334c7b869706520d0c2d78c911196039415998dd14de2da4c7691a103f60dd435a87c70cfa076426c8ba717322d9c5ce8b6317922f140bb8b7496cf2d9c5ea8b7702ee2f625cec4ad204d2e665e38bd708ee2fb25b5c4e11d2a2d925b4cb99173611dc5cf8b9d0f824eea537cc9101ca16bc34b834331ee6334c768da91cee0dd43c387c3173a0acc0768329291a2fa45378bab16d22f845e18bdf26ea05dc5bc81d700f22ef2537c32917d21afc5f38baf16d62fac0bb8b7d03ae01cc537417784b61b740cc82ab2cf2238c47f87dd0ed2544c0bb82031f15637607685af01ca63b45c598dd172a11dc5c78e77172563d60398128b1bb2e4c3e08374aa931774b2a53758d761b045f64bef91fe596a538c47714e12f2e3ca878b17dd232e2d780e527ca2f2cc7680e926ea16bc07293e5179663b403388cb31e92eee29d8bba919703a41f088ca979703b4aa4965300ce63d4b228bca94db29b453885bb14c932460728c90b18f14947ed57238b6616b462f517f892e13526b3d8c717792f3e5ea8bcf0b762dda648cda90d2e2b461a196808b5f1a5c1a18da902a25a0407685af31da0dd43de81511ace625c1f283ef05666334c7b87c519221a5ca46917f31ea0dd43e187c531aa019c0eb8ad09acf0acc07698ed319a63dc2d783750f8a1ef464887c302a21a5c6b3948d1f9e354c1fe95a52606632403985f52ad240da7e7c3ff0c65359e15980ed31da6334c7b85af06ea) (q (ReplayFast.packedGroup 6 0xc340c580ed09b2633454a86ad292e29b20d5d3fb06f1067e47c81c900d201bc1f080231542152c1bb81d32cfd062e03686d703f60c24185830d0566097c076818b03562da407480d911f229d40cf93e500e601a40e498d115420f8401183770a9644bc2be4aa1851e073454bd86b0045072614581c906ed067e53a806d0356036407482b316d203b436b81fb07da0f8c0cf839f0b061a8c2a598311b9a0d840eb4a7583f60c34185830901da0acc036818b035623e4312854291f309142ed837705160762479c38507c218e42c148c1ad0223041a1884d84920dda312d8972c9116be91382cb06f106ae0fd8309061606ac53398c9171114f61a0823106ed14161a0823306ed06ae0fd8309061a06ac55198c9198d06ae0c580ed152a07ec184830b061a0acc28289b70a7a336c375812931a603a406c81ab1542019cb0b80b88a7b2a540fd830901da114c65c98c91541141629e81fb06120bdc1598505195230842d78cad2406092454845af83f60bdc18489a70d8201b416e87890e06545c47c88e72cf2327c2dc846d194e328cc5f83af2ad9141629e86c1096607ec18482f705ba0acc3828505185a16bc6188789152e545c47991e711fe2d922d7d203049229f2282c70504b61b7436084b3031603b403681fb06120c2c18682dd0556189419a82cd1092213447e85af0e6a1e243078a75319a54a40cb87f5021233642828cba94eb062c076806d03f60c24185830d19e233242a0854331a6625c248951b2c1518960c581fb06120b74159862517222a92312c18b03f60c24159834516ea0ddc5ff824914e914162a18541312e141427e84dd2a361894b054aa599e230041a1837704922a925c8c7050f12545c47988ff2cb613842a0453d831603b454a81fb06120bdc16e82b3184e334465082ab0e0a2e7466a87891722129429e82cd2a322fe40aa83431e7e58241bb453d908e240cb2d84e10a792e7607681fb05ee0c24650825b152a334436e818b05ba6334a948b75032e332c5fc8335059a0424bc64b9181da07ec17b830919421c1454a8cd10d6e062c16e82b30b5e23cc8f382cd02522dec5fc4a9798422a5c5f84b75868a141c3c082d131e129e6283853e8d77055479582cb1fc5062e5ce818b0f621f143c380ed152a07ec17b830d05ba29e435d88e323ce23fc5ba84b31b662e4469a4b759b0e348c38495192cb60b3409584e131e2304253ccdaf0966360a35dcb9d03161f140fd80ed061a0acc35d8a79096631b45b48d5494f31f146448b691aed1aee0fd830d01da1f1435d8b9d03161ec41b18787056604a4b3c85b916ea12cc6aa8a791b012dd63d887c503f60d8c3c380ed061a2dd46c246bb8d761adc6c24b9d8f8a07ec184830b17252e460fd830d05ba1c2416695192cb604ac27098f118392dd60fd830d05661aecb3c85b91aee36b40948a7980d629e25b4c07902512d96a8c965b02561384c78418b96ca07ec3d887c506c603b403686d706120c2c18682b3312e14dc094964903161a8c2be91f70b05062e0fd830d0616355cc4b80d901d201b436b82b304be062c97a8b9d0af92d960fd80d901d21ec43e2836301da2a5403686d706120acc0948a9f00ea01cc0338a790be635d4749818b167f1604b3f839e839b59140e64a9583f601b4aa486d729220c2466145eb935606ac647459b89c22fec2a7c3450f0106ae1a081ab2a4d07361c2838b07c253c42c14099868a1eac1bb40838c0651e2036c0ed0a9e07ec184830b061a0acc12f859b01322cfc0368ae3039a17ac1bb406d967e07ec184830b01d2020c05083e1152a166c1d1806d0486618c5cf4ab195622f0259fc0e900da2d942cd83a30beb6064c0141cd86c6150a041c0990b3607ec184830b061a020c6638ccf09662e42041c2b301d207ec04c859b0746020c2a7806d06120c2c186825f039a3d74abf8ae30a860dac1b185eb8f8617aa0e6c06d01062cfc1598a9531ea166c0368ad1049207342fa48c1ad02230497b83e907da2da204cc09916cb07ec2cd8309197d02662cd80e9074607ec041854f00da0c2418582b316ca02645ba8128973f166c0fd836104860924c1898bf0bdd2dd603990c096cb3ddc2b38f5695331f143464083952a0accc7a82b33186097c15981fb061a0bdc185830900da166c0418a9501d20e8c5c48a990a9e021c5688ffe95332b8c54c85b32ad21f145b24a9982aa021c54c8ad19c2e030a54cd0031f1e2b442f54a7186860d0405845eb94e217aa54ac59b03f60c2454a4a978e0a0b346bf85ae8107020c88241cdb0ee07ea041c6cd0b3607ec15996550df6020c1b187c10f5601cc0338a790bdd020e36686e503f60acc12f96550df60d8c0949831039a020a2cdc1fb0612166c37f98c9153d2a3654c8aa315222a6c5ba8a8d154a23cc2738bee8b37166cc64854f03f60c242a18a9695c762f45cf8ae319cd2e7e25984b119992dd63ca878b19e9166ec6481fb056604a403c806b0b362d8e1848a9695c712bc6694a9795362a8423b8a96951b2a8c5488aa10d6e59f22cdc1fb06120c2c15980e901320364094836300da1ec43e2859b14f2320c54683e907da0f8caca80b52a4e3a6c6f392391cd52a360fd83090b3629e4641830b01d202642a782f711822dd253cc1fb04e2036407482f7061a097c3749831035229dcb03871f2552) (ReplayFast.packedGroup 6 0x1024018837d040644dc2ff96153026225440c914b228216342b49179111a23441c8841d0c9210ac25384e30e0e123a23fd1751f29015602a8f8f260a3e4a02ac0cb1f1601547c8847f1d6a00a40df91391f2511fe23f8f2515cb02ecc5b405588fe3c941de91070aaa015475a951d1f26345c7ce405588fe3c941de91072b760fe402a80cb1f16391c87f85c3305d01561de83851bea37c4858813326ca104c02a83f308624c6424d846288ff032c7c5802d08fe3ad493481bf0fda482c5728f9d1dbe017c97e8f8f007e217c7c84ae581963e2c23f8eb5273649a22f9d14b226d11fe2f98f9d0bf211fcaa083c31f1d17ce016951d1f22528c7c9447f88fe3e3c7c9914f0fe24a6c914888727ee109c2aa88f5098b14bc7ca447f805a529ca1e40cb8196009475a44578bfa45c2065c0cb08ae17cca6f8f2488af3e4c20485f31e4a3e545728f9b08ae07a423f8f8c88af2eac7c785f30a963c92216c1ed0a95032e7ce85f31e4a2eac7c7803b07f20e147c98df51be202f42a5841b041e362c8c381e92a2a3e6c2fe8f8d1f220dfc20280cb0aaa56dc21e81e71f2a1cb42979883088e535c95d942083cf133426284d32599032e7c985f31e4a2eac7c7803b017a362c7cd8f9d041e54547c884050a9607a4b59803f230e032c0b68f9481970dfc7c685fd005237bc6f9872d0c2e594446181b50386458443687d3107a48ac0f39545085a0ccc22b80ca975717cc7928df51be22b947cd80bd2d361a8cbde8f991f1a3e740f48251883609425cec4092d6d2e662aa96ea95cb17cc5a68f248fd707b4a7245f3804e1fac013808b110e2e647c78b9d1f2a17cc7c98ae51f363e640138e27298e3e5c7c896592e163e7cbb78f9c97332b947cd85f31f3215d49938bbc95cb009c0458bbd24723e3c2f98f9915ca4a3c7c84ae5ae7e3e4a2f9cf93004e37d46f88bab1f22022c94d888729fe3e7420985f31f3648e47c7921b084e101c93b85211f2e1c845728f9509224b322f9cbab1f223e4c013808b2536221ca7f8f9d08261fc44088387010e37d46f886030cea4c442d194b71f1e0fdc0e281930aaa083c6de863320e6459433587211f2a2e6428685f31f2d2ef65ce8f94975752947c94ba98c0619d4baa4ba7805a4c849f54b9fad2649a225fc449097d2e765728f9297333c947ca802515ca47823ebd3dd0fae3e3a5c8c3f7286a111cb474b8987ee00f45bdcb67282a01b25bac72d11412da621e839f0b8e4b3a5b2c3cf2b552b261e68ac896c714bc9964b3f8a5e5802572c0270a5e4b6a571c2bb0df12ad615d87c325652ace1a2923c8d430fec71686a126b5052e1b99657067e052a552cae501852a861a6936e952b0d34bd54a8d8d965b4a53ac10102f129ce09f82d28237046cabb42d7860e0b5a536cee3239218e247ccc6f2f76461a460c1ef02e21d54aea4883899a114240dc4cb08a11fee2ff840d11051dd60f6938e8d47159c2fe91531c02451c43482e72bad186e6ee8ab31ce109961308265093a56e22f9c4850a4a22822f5c3cd167503060538ddd0bd639c41fc803b017a152c0308d8b013607a47438e8302a23fb493c8175102637e4163954710361fec99d80c11cf517ae01d82628b5f014c20a971c8b37105402995ab0b9a0eea0fdc1fb2fad152e05e8c6e86c7315c645878d0f2e1e646d143298f12281a186c6290f1228120fdd2292ff1074e1508bfc839b098412f8c3705ce30ea0e4c5fd295106ae0538e4c83175b141dd41778a220d4408c87810d5211a2099c85f001e0ef49b283e50c160e7c1d08431263103a619c81010fb901be099954680db15e4a04406b8a663ff2025c04b220901a6284923c80cf3f7cc638fdc809707ec034836303162a5403686d706120c2c17b830d05ba0acc12f80ed01b201bc025806b00ce4c3cc6686eb15622a3206cc38507160fbc2c085830cfa23ca037c06f01da062c0fd8a9516c501be03682b301b203a4011854b01da07ec034818b0dae63d403a8b3f00de19dcac1836306160c340bb9831156238a20bbc36b06120c2c186829315c63f742f58203205501be0c58a9503f60c343e38ba90be501a603686d7056603b4074817700d2160459f838500d62e641458ab480d307ec184806d056601bc282830b01b203a4076806903160c3435186ad07161a9c2a3854b16f607241a28023009a569c28c81aa8393097cc18930f0361067e30d95d082ef0acc037806d00d217640bb96d704920ddc145986a82ef097c15981fb05ee0c2c06c806f01d22a540c580690a0a00941bb828f11820d0c1949203033e1464b22802300ce16cc186830905ee05da0cfc25f056607ec17b830b00da036403780e9061a0c240c580ed004a0ddc14783432406136436b819f009a3a545718bfb204906ae26c8ae30b3640920cfca772c0e008c041c71f255101be0fd82f706160acc03680d904be0c3418486d7152a062c03480ed01d2009426c8377051e0a2c1a1834506820734b40806f0b5e020c0358067009a46ac6ba8775289229cc873408385162a82037c28b051e01bc0358a9680df17cc2a3806f0b060e7c1ef83e515ca19acb0992ec80df2bbc04192ed15ca584a034c06d0dae07ec184830d0566097c037807300f201a40e480ed11f203640cf839f035617240e9837714da160c31c986b2c0d29b61a181fb0616))) (q (ReplayFast.packedGroup 6 0x1a8468889eb181a34dc12c829f2cea20c457886a70e2e1c5457e8cff13c634cc691827f24052bf63d782490cb221ec344862b28392bc6b70877f19fe194c69989e38dc22bf2350c2490576480a349c7af19ea0be41248345224e143c59886ff164d1a4615d92b28a1f0d143d78249224e143c3bf86532dc21e0467a8311061e0be416e8cf106ee0a6415b86910d263364350847513c51a4e36e8af1186a300c5d08d1319f2343c68681010d6e066419c85b916fe1e5434994710de12bc635e82590dba09ac4188af118862fcc6198afd833a03a2578c6bd04d620c412c86dd15e2302c67e819901d12bc635e826b1062096436e86ed15fa066c074847d19f51a46329863f163e24e45788b3316362cbc58281990b721a845958b7f0f2a1a446c797cb0b211a86327935b012a3722287ccf505f209241a287af19e2143c15082ad163d143e67a82f904920d143d7850f174624e42a185410d421ddc3444ba388ea150c2a085010eee278c35086888a1f1c5438b87010d4e33d4188830f05f20b7412483450f5e33c41bb827f056e348c2878b7f17462eb25bfc47d16fe2cba287c249068a1ebc67a82f90e2a1a9c38b837704fe348c15b8c090a1e34a25d1c7010dda33d4188830f05f20b7412483450f5e33c457e850f16fe11f45784b7f88fa2c1458f8b330b721af43ca84b12bde1bc2287c7150e2e1b7467a831105f20b7412483450f5e33c46868c3f13ca2cac6978259033659d423a88311a4a03a467d865910f61a24287862b07e52be65bf8bdf031e2e8a57bcaf708e22be2679c01f002a03ca60bcc1718f2341c6798bd09a47194c6b485b1070e104467bc3f30c561a2267ac7af2b312bf66068c0908fa2bf2603c0312a7d2c860cd86e111b222e4af181010212063c5904c0585d23fe257dc18f15f6301c23e8c0499e706648e54cf1855e0c241b84cd98a02153a66ac6e9035a0a5a669c5d90789333e33281ad0cd533261fb97b8998f52b42d6838b0045330e30186710cc922d6222844d116932fe1fc80bb2aad32e6c42909c996f0d6495c4cb58cfa3652659c67d0e6e18ca613c03122612e0e1738b82983b309c60e4cad97fe36f254ac1a1152932a623f9896994f125438784dc994710149094ca1805e47e264fd2612245324620396e695d7366c6ce87971a892b1e3778ac715d61e345614c8f87ea5a3c22184492dbe01341df803707d212541ce932b29361aca645c6530f95317e8b692c72b35315e338950687674bd4bc3439d8dd61ba41d9401987ea124c24a9319073a11241f483f125ea16642a98019076d30de6d18da50f2e3522618c6752a0d18b697a84432576546a30fc61f0c5a0fca613cc27196a1e246594c278f221e346794c1d99ee32dc3cb8cf48c4b1d543124c11b15e03d2600c03d07ea112ca504bff89260fa485a4bfda8e65f3a5fcc4910a6e47cc26a4bf185da275a5f7cbe503de2daa5f6c6d108a12faeb69808097d31cdc3a192a88653594c878832914052f9639f875125512f86015914497b705940f49226913f18e431b87210aaa227a5ebc02f0eaa47e43194bd58a164e125e5c19d0c86233a0bdc335240205ec3ce884a97930b6c1904bc7913a2104a7984b8978b14cc7f74bc3817a362a5e0c3cf2bbd2ef621a850909452eae3d5877e95531c1416644c582d2527225ed7711c3511fe1f893f5284d10ae9d7818880ab01547c940cb8dde321a02bc0570b4e0eda02ac0cb1f1601547cc81c1098a109c446923f043a10ac23f8f8f110a2aa47ca84bd1d6a07f405d954f2a6645740588f911f3a10640ba8f9723d25a8225ecaa91f2a032c7c580551f3207042628427111a48fc10e8221065a22249058887101a227423f8f8f085637bc6f98029229a018c0218041054a064c0c887dd0aaa20c4adb843d256e0bac17684bc9553032c7c580551f3207042628427111a48fc10e81fd110a21b4443880d085611fc7c78aa91d6a00a4b424aa9aa9e54cc8ae8f911f3a10649ec8f96898b1314215847f1f1e2aa475a838501963e2c02a8f9903825a6c6e88f9b1f3a38b42948f96955314841fc80cb1bea37c4a4a8ee902e214a47cb84190922546cb5281f2912b14bcba547d78b121636101961488ff01547cc80cb22663e2a215c0551f323c948a787ed22f210acb7c8f8e88570e3402a8f991e4a453c94d888711d23e442158387005a37d46f89245243653fcaf48f9b080e3e74b6f8dbd28e63e5a215cf2500aa3e640658f8b1d6a109606192d883cf106c0f340559f2611fc792842b1f3a01547cd84251f220e1cb8d8f8f2e723e541fd858d1b79109623f8f25229e4a6c443802d00aa3e6c2158f9d0c0619c420294c72426109475a852f1f3e1f5c2538f948e0f101422a852909e911fe02a8f9b07fe10ac7ce847f1f224f842c6c42b1f3a104c02a8f9b0ce2180c2ce86650e2e032c7c5951d1d6a06fc8e7971b1f1e014cbf2843500d2142425196fb094f15549d0447f80aa3e6c1ff842b1f3a180c33880cb1f16101423f8f8f070a4f742ba8db91d6a56dc01481bf008a017c90588892aa636f42618f9488ff10140658f8b006211fcb548eb488ff00c405d954308fd10ae02a8f9b01963e2c25381bf1d6a4f747c7863f1bde37cc89b914b0fe23e4c215914f1f223c941e080bb3059129e0658dd11f15123e55491368857) (q (ReplayFast.packedGroup 6 0xe141c38e5b0b1239ba4e4c9c91379359e1c28387209a16248214cfb9a92267a67accfb122108ce00d83e7049208cc05a4bf187160e143648580955f2abc5f88385070e009467a83c91355349e50785b514292abe5f88d671aea387c1c583ef07c20f9c6c18d270c6e41cc3198d85155e291c2da85b714ae469c4cd4aaf9b06387c1c28aaf20e136165f88d7507160e1c2d48a4e9a4f24645f88d270805360e1c3838b0b520e1472d8e6b301e39ba693c38b070a160431786c91a4d360652b8a4f1aff16e44cd4d7787de0f848eb86f90d9218ca6bacbf10cea0e141c383c51425359e5f88d669a6b34d45294d6783d60e141c383c5135535564db89b30b72260a6a4c9890f2e267269aca510f2e27f2696c9f1142a1e5c50b4bf18cfe2fc40f589b49947296c52b879114012fc633f891917e20a0c14786e50dce296c52b879106e628025f8cca30cfe24641c28d2d03da3d3469a8bf11a6f08f44964bf194b234a4500965317e134d61c28ca31a5a07b47a683ef07c24a2433f838b07ce1cf43178aaf9232291c69a8a01155e295c3c88a5b0e1a43c48d98ac4955f594c36389d725521c4c5574d35846e59cc699c99b1a63063c4eb4d2d8cfe26d2651c38512320f9c1f0928907160fbc696873d00d600b4651406b80d63ffa651c385070e3fec6518ffc9a5b19fc1f783e10c7234b43194beb9a5217745f54d2d92323444693cd271a53296452b87971401349e00d83e7044a08f405a4d25947a29643ca8a569a47296c3c88a569a27296c3c68a589a2317745094137858e04da687ca151a0f11c45054cff927a11f450a4cfd87120e1c497847d08e2242cad3892097bf0fb45ef4cfb8b7224ba67cc3ed07ce591428f4cf788c225d248cd023070a0e1c48c9017306a402267ac01b07ce08a412080b492333cfc48c902298e323244ef895518160b9415889cc923300546388fe717862462679c9a905be26924d3c9a5134e0b9c4dc491998e224647f34cd981ca245a48cc3e1002a006c1f380bd016602d404e809b044a1a3c0f4891b12323fe4171893102da1d72638c385042e40242ae8c71042e0f8400a83e705963fe41ba8cd91dae02ec774927d0136246c3148a7312620b8c48c4cd9870e405c20283852e424022662c3e1002a0274187809a99775f3446c4c71870a40241c39017080a24b421080bb1112601c76b4c4788aa28ba621c385070e0f1c48e4c35870e0e141e24c339416591449e4c1b88f211ec63e4c17943a289460ac389070e11f4238893f2b4e286a608c6cf0af5255e4ab9642981b11bc4a54c0b92aa277c1748a049813106424d98b880db0fdc0364c03850247ea5d9c2df05da2eca5fbccbd197611c46624bf5892e4dca5f9c69d1d2d2f7e00f81490606053a5d6c02b2e012e8e231958925012e8666791ab0cc92dfe3db8ae296b32ff41fb83a096af03e4608965296770ef49b24b33a40e22742998725152b61649ac42bd857a2a52598c70d0d8e1e7c3ac4b2f856e09149014b2b8f121c0ca8b4b29a38224e2593c7130ebd2c869268fec963f466c23c847d19a12c6e7ee8b098a5e3f6a4e4c9c90f2e271a582c49d083254ea57ec43308a1043608683510a0e062441c941f0a7d0446088810d0a3d2bee1a18341016d2be6080832f0fb908ae1a0822b06ed2bde23c8d7c95e30464b1347f78bfa1fda4f2c4cf0f72470a16bc4d318a504fe09f834905ad211e18b82b0900f1ae4378468f860629ca0bcc12d02f220244038835108e09ac34782cc93c70adc11b836e92730cb41ad46a1855e0c241b746938d925242327d219011918ae3e295988a271ffcb33450fa7f20eea27ec6cb15c505ee096817a88cb503405c417d89c205f204ad1212ce901a612483450f5e449c67a830f19e218ac0f78091012a1a24034846509fa2aca034c7af049233d431581ef068a33c4187850f0a26024404a868d0d121964329863f06ee0aec15b82990502449c34985d900d2193c559849d09c21a844f18af912c224e460d49e388fa11c457b896116011a8635089e313ca2c846388b0908ea31f24f2cd9316ae11d46c449e3982a2bec5fa4961825a015249ccafb17ed1a866cb8c1716b1193e1a282490f5e449c232d225003e03ca034c64f00d2489498f84648d2709243d786890c9e19641a2869300d2390a349c7af04920d141bb82bb224e2cea32bc95112a6063c4b0462b868a09243d7837704fe144c061862b10f60854a57462b8cb23722289c513068a09243d783770502449c67a830f19e2195c3c0850d0c5633cc91246578cae193c3bb89e30311144e1a282490f5e449c67a830f19e21dfc67985128a1f1a4c287834504921ebc1bb8281224e33d418782f90d421c5449c81890156278e95a862b812a18ac0fa493984920d143d7850f0d26449c67a82f90a0e1ddc28989e508fa24e2350c7810a0e14443508b2b08e22ca2350c47508fa3492349c34504921ebc28783770576449c67a82f916621a4c3c085070a2234b42398d268d2733d416e834504921ebc287837705320aec67882f91a220c4469b86c3224e0c3c1358831116227ac15b8c4704fe0a0435387170e2a348c69985130c7e1ddc91288d9031202543158d310146053406191bd00220202289c7150e2e09243d7887b0a2633da287ccf506220be416e8249068a1ebc678850f0d26) (ReplayFast.packedGroup 6 0x594c1948a03061a277c3ca825b0e0a27e446483510a0e2b140bb8d690c7e19c44fa89fd1d0a421c22c90a29193277c1f68385003e25c40a788c9181625545f5c12d1f5922beb398f688fb70e145578fd68b9727c42e585dd1a51177e2e588ae83bf0e1455781df1fad172e2ec85d71a59077e2ef8353045606cc48c838b070a00541c4801b04320d643ed8fe91c26172c0ef8573234606fc7638beb002a006c2ec862701020c7c072832283bf0e1470783ef07c218cc5f786711e5e077c80345cb870a383c1ac8fe91a26172c33889cb200e175c5f781df1e5d34466888a610f262902688c7990f1a290a457cd111a511f6e48c822b0432177c1a98aaf0fb6348c4e488af1a51368e6f78a5d0f362902691cc69235a4b1c679c015003e03e23edc9190bbe005400f85cb139646b49638c6901f11b160c78a4a8b971e442e589ba8bbf0e142ef8e131c51177e1c28fe9155e24641c28dfa856311b4514422b8bbe08ac36386e507de0f841c58385002a0e241f3801f226a4eec902827b0e7a5f12115c22b0bbe0ac46d281a10c1e24641f783e107160e141c4838719e6348c8ce9103069e18dc2f695050cda211c362879b147a1404517846d1036288a362ca4914a227ac4ec854505360b7c36287da9a4724646d2822b19e6348c6d1899d0bce28526d1c7911342179c50c4d2387de0f8431b85cb14ad33ce11585df1232188c69185df1b4a0e141c486e70e1a4a248ed422b845636944c48a01130f179c4f8481b8da2206a2efc22b1b4a24644c385de9397297c3c68a5c8bbf08ac6d2891919f6266c2f1898a856308ac6d2891900360f9c15889890bbe267c6d187991336264c33889bdab1a02e22efc2b113360ac46f2430d9406281c1868a008b971e5c3c88a610c52296a158c22b1b4a246415885cb137a272c2ef89c89397246467989cb0dce387c5f24cf38f2227142f289c68b970ac41158da5155e24641f7838507ce172c7218cf30dca17945f2866b1c92080c7364cf387160e141c38cf31402281c70f867123ca2f944fe86431cdd390e1c286e71c534a245f24cf399e61e4452b8629136d33ce52d86291375172e1158da51232006c1f385cb0bbe02e45628c7114ba1e6c3c88a412b1a2982638c9191bde1e5c3c6958d14bd2b1648c8a0514061e243ca8a072b1a27e2158c22b1b4a246415889878bbe34a42f38d2c8bbf0fbc1f085e50bbe18ca158c01b07ce0ac4456834901710ac61588919155e36941158987070a2b147f4838519e637ec4ef4ac5856218a44c68ac518e126361c28fe892a3006c4a8498780360f9c0f88987131a26a44db879b0f2226bc4dd87a38f4602e2700cfe91bf70d647eb4df5a3aa02e22e5c3ef07c20f9c33886690b9218ca115c5cb056e2abc00d83e706ee08ac34b498d87de0f8431c85db16d5261e1f783e10bca177c31b495187ce02e22e5c5cb1bca266a47dc07b078d172e6d28aaf1232267c4cd86710b9626743c487951342264c1a287830a02263c90182b908ea24da2e5cda5155e266c4cf81a10c1e0fbc1f085cb0bae0aec4cb863b132a151435f856b113223ec4a88da906e1254615d82dd061e0be44a889870e0a1cd425992b3131937ce23689f29be31e544fc4def8f2e1e6451f4de792961e5c49d48af8cb21a2a3edc56b115e1f6c1354de58c52260a6d9c46d13e936a600d83e706821a5a6d2c1a11aef0e14801492986ee141434bc343017106866bb89291b4a18a44db8d771b4a18a40d085b3155e0e2c1c38da90b761a5c4d98dad8ca616a234bce1f123236cc3c88dad1bca265c6f386970d15379e15b96869bcb0e2c1c386e90b5a2f946e6c27f22ed36ce1c5838714aa47744d04dad87160e1c4fe91dd131136a63118e1f12320e2c1c38a450dd216a42d6865317ca09fc1458a4d06e21e444fd4da5870e16cc1c581a11aee24a46d28da90b52194c48c8385078a36126d4c385070e29442dd8a4519a628426d2c9291aee06842d98aaf123236945288d3514a6265c3c482b7240629526d2c38b070e16a41c5838723ba194c4ce899f0f122682494c5b307160e1c49485ad04fe48226d1c99f0f1a26826cbca4b031e267a494cd77034224a431489b2925316cc0d0891914a624a452a878d22e627f2494c1a114a635dc2d983ef07c2365c4fe86930c7601a44944d9792320e241c38799147231a49638947144211bc5168d958a0211826bbc5b303420e2c1c38a4f0b5a09fc6bb8d949aff35fc52b41a1834216cc1f783e1252606846caca570dde24626c3c6e70e1a4aa267aca030b6a27ea0d0caaf0b6633d40ed81a11b0e349c03b89270b6a24ba6c9c3ef07ce2cbc15b85050cdd361e63b8cf5834216cc1c2838719ea16dc1e28a0e99eb16cc1c28387078a262a0d0c5b303422fc467a81a10b662fc41c58385002a007c1c385810dae1b546c38d830792362603a80f89b0f2464377899c9b0716e450a44ad895a257a60ec385070e01dc1e441a1955e360c8ec86230c4e161c48c83ef07ce06846c3866f2d2230726c3c5b303b647346968077126224bc3cb891a834316cc1c2838b0b021b5cb8b8aaf03b6360c8ec86230c4e161c48c81a12a0201dc50a8a170f2e2cbc4f841a18b66076c1f7801b07ce19bc0d0968704260adc18f82db2e1e503c03b8d85942a285c3c48a189b0716cc557868a9aeb)))) (q (q (ReplayFast.packedGroup 6 0x26240c789cd01ca11ec49d4da98f46195c0d0823b1b5205c40fa4da98cae05e40d090fd123536960bc8d370f46195c6d28c77131136960b796531b2b063c4e64d49862a26a24c3c47714051e8e32b87a302f2261c50281a10eba0c6c4d4498782f2068448c8385130e0de44fd950f1971261e1c28919034241b40bc898712a627ec6a48d95131135262f489f0930f0e1448c81a120da1c840bc8d29130e05e448c87211a9236542e589fa9b2b063c4d48315139934de0bc8a008f471e8c48c81a1070a5442691ca4713ae063c4d7c99b18d6284a3edc389070e36523d1c6570fb6348c0d0875d0636246400d83e7136e1e6c3c889af13761e8c4da4d238fb6195c59889b8998b1b5c2c14b6b84523312598c91902f234a40d08931137b024c8e3495f9a520c541c28fe91bf6090449847db8fb6257c4de82c12412285c2f18a58937b0e141c489bd155f1b2c22849bd802a007c5ab495387160e144a9495f8fb626e24a9c6c90b051f6e32b81a10eba0c6418d86c70fb626d48e9853c8fb70e2c1c285828caf1f6c4b486572776254a32bc015003e099c07987db12d231a4b6986c912ce179432b47db8fb605e44aa89190f36150c4af47db82f2255448c801b07ce0ca43ed89690f361e444af896d12ce1e8e8ce87a28fb705e44aa8329034224641c583890dca1f6c4af879312da22be70f874116611f6e0bc895506525bc449a84cb12b20fb41f08389070e6204140928108de256a194c91907da0f8400a801f12d613743cb8969151a5bd217cc46f145d08ae52b8a5b0f1229620bcc179136a08ac0bc8d368467563c07d422b802a007c1ba822b2c6e0c246d489bc845726d40bcc01504661f6c124837502f2562c2a18919070a01ac4d7417984661f6c1248c0306ea22bc11581a112320fb41c483e7070e58dc188806917ca1a240bc8377068660742a04179862201a417c830905ba0fbc1f38299057205e433785cd1b0905e60548329155e1e244f6897d13b625344b58337020205e2557c01f07da05344b489eb12c225ea194c01f07da05344f7896d12c225fa119c015003e08cc557850505720abc1948aaf0a0a0abc15c81a1115e08cc1ba8919136e2dac4dc87891376331632c868896d7005400f8b6a955f0684457823306ea005400d83e7003e02e41a18377224e0abc0fa89b7155e26e45b5c31301e52abe48c87950f1226bc4dd89838a0e1502457c8af00360aec28283e7016922be15d850500360f9c1248df48fb70f8400a8cc5013a08fc1ba46938da203ea122c795135d08ae11587db048a0c3c48a424583421a4c8b988af047e09141928d77136e260c2dd89b0915f1a4c8b9822b0fb6246448a83090622005400f892f12621e24499886581e60ae490148458a0e20e23edc69306ea08ac11f89148d2f0e2c1c38dac8d2724b4115c22b2b3206844da82490d1908ae0d0822b061e0c2c34981a10d1a26d2349c243064a14f67b48982845735dc0d08015003e08ac1248243064a0dc48d6921f15c50dc66d58a46864b0e141bc422b845635dc00d83e7064a0dc434983770a7a1a5a349c38b070e09fc15b85ad1b010dc60d0868c864b46b415d91d7064a0cfc1bb422b834208f400f8311061200548db8a5901e62464634912714ae0d143c48a5a83bf0abc07941a183420e1480188af0fb6077c5578015003e08ac19f830d85f626f2115c30d0ce2077c557822b06822194282422b803e1f6c0ef869307de0f84557830d1c3e19c41b888af123208ac5b588450c760c3c00a801b07ce02e41a189bda24e03ca422c3ef07da0e2400d83e7108a0ddc141827f23b608544de871e96d719c40d98385002a006c1f38be5068a480c13f82b9042a02d40348b6b135e176403580812b16030a5f2cbe51a46290c3c48a409a471e3c3ca8a6097cb297452f878b147d22be3ed86931c3e077c5578309055e2dac1bb884587de0fb41c4828f068a0cfc38f91da8fb72abc1ba81de8d270c340ef822b0c52188c4574371861a387c0ef822b0dca1a4c1b8862917ca594c7b44371861a077c34986e51c3e2abc1f783e1002a007c31d837125521b2c366963701f515ae2f1891c86e30c340ef869307de0f8431d82bb155e0fb41b882f924061c7a1b8c2bb07de0fb4422925306e10c361f783e1061a18cc0ef87db155e0e242b58dcd1a4636948ed4d239a460dd26e6c385251136961f7838507ce0a3c1498d7b1cde085410189c49a470fbc1f0863905f20fb438f834506ed2fbe4a4847b144515ae1f783e10c72077c5578015003e0ae4157832986ea0c3c079430d936a077cb378aaf03be0c446e6822b036618bc1c583e7070e17b418685b129260d0467889d7031e291a186c22b036618bca6881df06222abc1f783e1071600541f3801f068a1c34678837104f60ae439e937d01f1077e0ef8a010456077c1948a0305561b7448c8d23061a36940d0860f0c52189c3388a0513f62b143ca86b712e227e44a888c92dc259944fe87190a02066c2a289df13ea15ac12d8bee865336940ef83290bc627c2194c6e506520e1471481df1b4a24641f783e10b9618ca691c1df13510ca60ef89a9155e0ca40f84bef866a2264084883a91930e2c1c3865522010ca60ef8a0103be08ac464832913992326313818f13f50ca60ef8629140a189c4fd86bf0456068448c8385070e) (q (ReplayFast.packedGroup 6 0x3d46d489eb0656195c4bd83510a0e35a413c4657870a0e240968513094a11422efc151123215146d189cb1b4a0bbc3cb83870b9625ec32b832f01da5bbc4ec85df14620a6cb3a89eb021220c441c880502f9195e1778151002a007c07d8a251b5212cc4f5832b025a144a2a2c151002a007c2a28a8d277603ea2a2c151002a007cb7a42799a6a151437081511232368c4e58da506a634a421e82ef0f2e05e41c58389094a11348d189eb04b60cac2ef80ed12960a94289812d12f631c4b11865914622724081819d04f2200c6be815c8bbf0bbc0a88015003e2764079829b2cea20c48f38aa912f6172e1a88da68a8b1b8448c89cb1b460d4c6948797070a0e242288b5d0db235b4b7089d91462272412c829b2cea0cb40ce88310fba04244bd845986a25a7211dc46f141506864a98a0082f306840bc823b02a2005400f80fb151a03ca119ca590f3228f20d0d3bb02f305e40d089190bbe08cc2e58d29136e46dc4974233937a08cc48c87970cae177c0bc8385070e34a434b8d3508b216d45258cd31a5911662ef8d768467195c11d81510466177c0bc81a112320e2c1c283871406277c36e825b0d2634a45028c0b200a1a5c35b87230e4a1e5469a89f90ffe25c4562835102ee141c31f865913ea1e044e48699033a15ec4fd8cf50a8a233c84390a3116611641ab469382f226f4501465782f2246432b8a03140e1e245028693135e05e432b8693140624645038789140a25f411d8151002a007caff4693923205e432b8a03140e1e245f68a048caf246411d82330bbe0e144e586570f2227bc1708e1f0d261b6c37790708db70e2c1c283890e82564c3748e6b149a16d452a469397da26ba32bc919139605e44be823b0d261b6c32b895e8db708ec0a88015003e1b6a349c23b02a2068400a801f0db61d72119c23b02a205e40d08919002a007c349897d0f4608cc4e547a3923205e4349897d047605440d08015003e280c5038789140a08ce38987a3046525f66a492968d2705e448c838b0712468c4be86931b46280c6f88a048d2708ec0a881a1002a007c3d1869292fb08ec0a88da52219177e11d815102f224642e585df140628143c48795140e27e46d2910d047605e42e585df140a24645018789140e06841c290050e4e1c8c392879513f21ffc4c189708fff277c09687ff0599177e48c81790b9634a411d815107c200542ef80a1013609044be83851c0125f648c85cb139608ec0a88da31b4a177c1f08015014244340bc8d29013609040d0868912fa1ddc2a0497d847605440bc83210dce387c13892a88bbf08ec0a889190b96368c4e58da5221a25f42e5823b02a205e419085de92fb08ec0a889190b96368c4e58da502f234a40d08da90bbe0c8c4be958d16d625424bec67903e9177e11d81511232172c6d189cb1b4a05e469483850bbe563433c8e008bbf0e144be879713d6177c4bd497d870a27b42ef897c9b530e2c1c4910b04e2468a6d2c3ed003e053442281489397272c3cb879114c1172e2e589bd937a2fb60d0823b02f224646d2875d062e2fb43c889a89b4b097c3698d87003e054400a8da5140e1e3c4fc84cb01ea4d3c18b89a89b4b097c3698d87003e054400a87911a92132c07a82b323422fb612f86d31b0e0c5c4dd49bd847605440bc8919002a007c1c380fb01e61b44b7789af099626f46a48beb8dce1c34598ce1f255126f64fa847113f126be11d895f82a2005400f80fb115f1b441c2838908a1177e1708bea8b9708ec0a881791232005400f8a030b96177c36dc4cb01f6246411d81791406172c2658151002a007c36d80f48f471b4c38983010eb11b6e15986d30cae46822efc38507122fb40d0875d0476177c32bc317136d177e0a88015003e03ea2e5c151002a007c6a486e70e1a387c95486d123bd08ee3d186570476172c0b796528b9708ec2e587a30cae05e40d089190bbe1e5c36d895f13711b6e48c84cf063222ba2efc23b0b961e8c32b81a112321b6c2ef84cf115f1b4c8dd8d488db70c544db45df923206840bc8d290cae24bc4de89b68477172c3d1865702f224641c285df115e26bc69486db13b226dc0b7818f047633ea36dc8af0bbe15544d786570f4624642e58da3099a1b6c0bc8d2907160e243cb879113b629848d18da516620c7a6d2c385031e267c11d89b8935f22bc2e587a30cae246426789af1b2b28f43cd8a56935f24642e588af0cae1e8c2678d490dce134c2ef838b070a0e2470f87411b2a1e6c4ec818f135e26dc11dc23b1c01365650e8a3f08f611b44a19645145135266a48a430f2228fa6a4c79b0f26297a4d7c9930f3626724a9ca5b0f2628f2457c5df115e34c40d08657130e26ac4de891c915f26bc63b89871315177e2e587a30cae068448c85df07160e1426788af307628dc3cd8a48915f0e2c1c486e512a628dc3c988af1499177e2e589190bbe292c3cb8a47149234de5078987870a0e1c2f183c48bbf24641c281a106f205e42ef45cb82f2068448c838b070a261c2c183790d9e172a4c3c7a30cae05e44fd8d371b4a281426784d313f227cc6a4898923a6261a6a4c17913f6369450286571b2a0c6c6a48f689b2b05e46d28a050cae1e8c26789f91b2a05e40d089190da6594c3ac8a030e1a1e3c5034da59a6e1e8c32b8179123226a46d28a030f2a27e426689f31b52) (ReplayFast.packedGroup 6 0x24ca096c069021203a41c2801500360e1c597815b025a0d146019637190a25ba0adc0e9021201a400a801f02b6077c901415b965e0e1400a801b070e04b6124807b0792243c33c958c821301a41c28387078e04244a4806900ea24b2084c1090096296c3ed97c6822311d44a441098132295a075c1ef018501a650980e901d6247403489aa81ff480c13f8345317503ae04c8d8512310266074804b057602644c38a192406092448e409981d20aec02583ef07ce284c61a8c6b0ba217749dd86fb0d32296c1a28099175619a4112853c81d308cc48c809514061e544fc8541012a2464501879513f203a44e682a104b2012c50385010a0e27d44b880ff13be1c1417380eb08ea24ea07fc109012a280c36e89191a52012c503838b07121c648d194532dc218fc32989c91a6a0ce40ce883b116e548423689fb0daa27ca075c0950096281c48c8a030f2a27e428089f50a0e03ac0738df281d702544b88a0301d2273415086c306162552074c04b012a281c48c838b07124eec501879513f203ac08891a301fe141c07440ff812a0e241c5804b140e04448d189df04b64eec50186b712321e544fc80eb18161b9c12f92a90e02369436e8d2902f204b44b88ac506a2172c31f86590ca6062449d89c91a6a03fc1568333033a210c29f882311fa129410b87350c1e1572096c3890716012c04a8a070222468c9dd8a0312321e544fc80eb02ea03a2088c0952776280c48c879513f203ac1f683e10db26342075c0950096281c07889f314061f6c6d940e9812a25c44ef870512aa302c166812d1092212c41a880302b612cc4f980e9127603b44e682a12ce903a619a825b0096025450389191a5205f4075404b812a24643b1827917ca08ac08887891406012c48c8789085203a419f8015003e0c341ba40e992321e244ec87030dbe0fb400d83e7003e27ac19b842906ea05ec1878969029a03a44ce82b7125103a660182e70d860a7422c89c7033203a41bb834312f60c2ebfd82cc81d3096413e82b9129659d441880e906161f7222cc29d05ce09641a088c90a0a294415c819b129659d441891e70fba0b34185c10312f628c4281818882f724643c489b6809709e404a891902221e2450187630456012c185842906e9012e157837312321e244f5896908520ddc6018343009625ec4a5810102f510a6124892e86e70abc19f82f706e505ee3818389070e0ba40bd84e109e211845184111923209e43b18be5012a281452e842908b2289c088854588f62532088c3ed07ce012c088854088b309e404a8a0512321d8c1158459049224c222cc7631c3e025450284290db2020c157837681070fbc1f6828f067e020a214c27912321d8c115842908b2179c6c24459923209e43b18458885309e448c87630852116661a8d848853267c4ed86c504f224643b1822b0bb23612194c28b04fe213213cd3bb123209e419482332916348a194ca590f1628f213cc5451a6e08cc37f827882ef28340bb8a0884f308cc8b985e513164eec0c789ce84670254500898713e1025648c80950ec61e344e58d13130e285a04ac09514c224641198da306a6297413c8a4b1a5a1f6c5198d29070a0e1c23a846d078a253451385e701da33ec17cc18f13b509e648c8353046634b4119891906a634a41c2838719a508ce04a8233142e177461a4233812a08cc52c4177802a007c54692b302ee4832119c0950466178c50b4233812a46b450b8c6b1b2e276a117c5e3258d025648c879904f2025422c822f1a2208ccb70869923fa177a117c45904f2025419482f9045e261c4648a190fb65b8434c87010e325b4c8fe898b1412283c49e8a0b13c22844151819b0d82040c371842904b60cacad6422f85f208bc52342f992321b24b6985451a26288c4a487db05f1116613c8095123225442f883290cae11646898987143111661f783e7070e1f6c422958d08b21c0436d8693235e151433446db87ce30d44c385d12d3d1a4e31f8a13131628245078a0b13c2194c360842904b63a14508465798d6286422c869923fa284a2f8c9190f32195a2efc5f10bbd195e1198c770cae177e2ef8545146d195e48c82330be3178c50645df932646b42d8c18f13a50ca61c283890d9605dc19484508a8b175c5f8422f942631ac4cd93bb1a6105de1c28389099a2aba086c38b070e28448f2898a812b24643cb835300360f9c4b48d291396025408689eb0e325b8405c410d812a24641a98797021a379c48c822f06a6272c694838b070e05dc881834f136e08a40bc801b07ce4a7405980930aba1a2c061862700ea17c20bbc3531a520f9c0bb422f93960d4c69483e70cb205de49789b70482024c552410d84b60d4c48c87971b46272c0bb809512f60cbc69482a5020204343fa817d82fa194c32c8d35033a27220bec197123234a41c583870b6234d40ce819b139233ec1a7822e82ef2464694838b070e1b843718d351462194c2d8850105161e0a086c9190f2e02544bd8101065e272c1a98d291012254432c817d2cc9025648c89cb1b460d4c694835118e2141c6b486591a6a27240ce83510a0e24643cb884513d60b8c12d8c710cb243d41c381771ad236445188095021a24643cb8c0d1449025607380f112962c944ec8103012909e648c879706a6005400f815105de15146948da3139636942ef80f327b6))) (q (ReplayFast.packedGroup 6 0x26411e89aa8b27285c03485930f5e284a2c9ca1700d205dc50686b51a1e1f045094177942605dc4c5810d0e5e28542c987870f8a1ee43d689f1142e286438186890bb616e611d85cb0b7226fa2c9c17713161cbc50a8e1f123201a450b859313e21e4450c8d870da21da2397c7bf18ed08ee03487870d6e0e2c1c283891206225c11d8a090daa11448c284a50c1e1cba2dcc09907120e1c2dc96628d130a9c03487870dda02641c48387141e349c2da88e3116223fc5e59663137e16e627084610152282c27889728b271ee41c5838723ca026412383750a86364c3aa868882ef05dc50a8731042e16e42c98a170f7224643b389f106ea150c3aa855c8ecf1e4410c8a19233a26fa2c9c177142a283c1c4838700d21e1c3e287ad2cf627c450c88e3043222c447f89bf2cc623242708a1108c22b342c945b98fc6285c03486b70f0e1f143d689f1143208643818331137e26ac464862714221bfc2dc89cf2cf20bb4c4988e32a8223fc2fc87668e6305dc50a82ab0042005400d801f0ffe1f8c50b80690f8a1eb44f88a190e62232c3b48807870a0e2436a88828e630cc438180690f0e1adc1c5838505de0d6c42d885911ce225c3788b2b0e6216cc504860f23091f8e36787e28fff05dc50a8a0f0ffe201c3fd8a16900f0aac01080150036007c03487870f8a1eb4b3d89f1143223b40c783312362273c1ad80f105de232a3ffc177142a1da6504823b88da11ec61941778a420e241c387bf02ee01a450b96f1226a24f414092810475026649687690132201c48e40998ffe0262403c92d070a0e1c1e2801500360f1cb169645100d15ee31185d90af5140612f86d30d6508fe35a88af0be10266496823f123202643d98500900f24bc5e6891e8fc70e2c1c286230b0508fe11f880712361f8c49248099b2a2802403c0990d8e201c49242b187d6305cb22847705611ae636886c707d516d635c85b50de1201e11f891b01321e4c5f589328fc71e6c497456b85060a3c1b7423f813208fc3dd892c847f026470f823f0da2361c499856b0fc62492401c6c71b0d1ffe04c87fb870a0e2440d47e381320e141c4881b047f08fc48f47b78da2361a391c9d9031e292211fc021002a006c00f823f0e46590c04c870d0dce0e2c1c48e1f0d661b1c67e4723813208fca978921125a1da4236892e847f24cc49687230ad6249404c8915047e0c4473b4769930e24722b5c91901321e3c497892d0ad608ca391c0990042005400d801f0f7a1edc4ab45b194b6190c5274505949216e452240998132141400a801b188601ec03f892d2c8a1da43df87230bc659543f198c1132616c451b47e38a0a005400d8c4300f601fc49687690bc658f448f47698ed224ba2e6c385070e17341e247dd870a0e1c33e83c48ed31da42828c430042007c00a801b2c8601ecb22847112411da628280150036310c03d9645013201fc4968385070e1f1466983c50b661da448d809912620aac28280150036310c03d892d1242249c3ee818f19b224323eec2ef0f0e1adc37888e5112e1eb44998b2b08ea247c48581d301da245a3d1c3851ace412a3cbc99d0b6a265236cc38507121b64228478b87de0f84a4686328ed314144884325861e0fbc1f0863906491cd652c89d705da2802391c6c9002a006c03f807b0bba2d8237fc38b070a33121d5c38b0712097c1d546e393520bb44d246df8dca1b9c3e44111822228ba36dc6db14ad1b76524894508ea28aa36dca4f0b6a291a282c50512590fae60b83eb08f611e451f43eb92860fac4a545f18db625042f8893e8db71b6c2f8847314391b6e514847914351b163e087af0d7f1ad4329c6bf0ca628a423e8a308d7f250c4a5847112811ad61f6838907ce0e1c2308693a502046428d465787120e1c08c84688ca711d42398a3e8be311bc23589428a0b1414a8045df9a4e28422e5c6432a45140601080150036007c28045058bce2472280ccfd2c8513a652e88071495025604a80691409012e034804b14c112ce1c583850d6a1afc35b8583149111662748a3488533cd43968f2c825b0a24096434f869e62ea041c34501050fae23b8c1486e70bac5d943398c0e32ca19bc1eb2c9d0cd61978a7486530dfc3fd430d849229ba185c0250fc50b365ed9416855b1f14194429d805e0e4a13cc78b0ed1096e18d89e484b300e4bc5424587ee533a119c6c716fd08ae21a8bd480af104c02b40698e4201a20efc3ff279906c62098b4482fb00bc8af417b87ca0faa0adc3e328ed04b61409860821356fcad540ff87ea5762074c53723e50266498806981d2246404c8069048a26da074c0e9123202640348be5068a349400a801f047e58dc678886480d3042407480ff057214140348387192a006c0108385078a17340d883c700ea15041c495a71c3e012c49986e7068a141c024829681ff0424074804b002a007c07f815b06ea04b41b982fb01e504b602580e9025a03fc084815b02ea0fb400f89ef029e25840bd896c81ff006c096817507ce03a4084806902fa03fc05c417d965e0e1400a801b070e08aa096c069021203a41c2801500360e1c096817d165e077c115c24911f5077e6d283752c6e05a453c896e82fb04b4025897f03061502096c109013203a4025812d14be253c4bf834302b6300c0c4850308ea28d20bdc04b01d258dc4dd415b8492) (q (ReplayFast.packedGroup 6 0x40041f3801b142605e433b90071ffa19f480285f9017207f41c38ffb081a0dec156842712ee221c4468841115213bc98642ad870a012c80083e70036284c0bc86830cee401c33e90050bf202e40fe8389070e068415684cb08b10ab61c2804b070e3fec803840d06f61d8cc06864883430e14025900107da007c271848d09ca25fc02a9393029d05de2d889c482231ce495440f58d8622f2041c76f25020a24954404b81ea0f841f78083009618cc0bb8e1710350256113979c80970e141c38177078a03d402580950cfa0dc2041c769010617640bb40838ed2020c0d080f5009602540bb87d114ae20243ed811081071da407a804b012a06843e44069aade36fc442404b81060be4034817700962024362428587de0e2c18488f2810703d40258177050a005400f82ad0f6e0f841f780f5050a020c36a8633136a026411e830f21f5020e07a828500960be403480830f8e1b9c1f683e1070a0e241c3845109b6039c70f92a90ede1184329408385f201a4025828501ea0fbc1f683e1070a0e2437286cb0f56020c22884db02de058c70f92c125510be607a82f914ba296414282bb0f824aca17cc0f5009629041c4838706ee28ccad382f886ef012c07a847114810be623e894c855b0fb41f080f109b61b62025c28501ea0e241c38ab502ee202417c86d9055a29744a6847514661f6c230853700950ab61428ab502ee03d41c2838701320f141e38077055a295c142817707120e1c17c86d900d214dc23080f5070a02641e283c700ee0ab4404811085f303d40bb8385070e02641e283c700ee0ab44eb80f5050a2ad40bb8385070e02641e283c700ee0ab417c83eb06ee08f44da43eb94ae01a43c38385070e0f142d981d286ef03d41428ab502ee0e141c38099078a0f1c03b82ad05f2202416e82f109e247c41bb809901ea0fbc1f08969136e201c049863315a10dde1f58475126a0ddc49b43eb931e256c1bbc18f100e1b7217cc385070e02641e283c700ee2964156c09904921f1415685d9180601a40258a4b319a0be44cf428586ee0a1407a8505095e0fac0344505901205da1bbc28501ea02643d5806906ee08f44dc43778f560aec1a28376895f141452e43eb8f620faa256c4ad144e25ac2578a40895b631425689588a8b02641f783e1049208f431c42b1802a007c07c82b124750a1614280f500961f0c0bb88090f8a2fbc52b45058a8a289a142c1770132200c14283ea89e30a0496944cba8b211a2142c0f5002a007c07c86e507de0fb412f86cd25521c7c17b82848563005400f91a4850b005400f98a284b70e241c382b1182e0fac51f846b2b4e28c2121c38b070a304211fc9fd05c2279a0d0c5dd02ed03d604c8385002a007c1c38177099603d4121823f123225f40d085e3045e0f248d68d88847f03d426581770132206c03a825b0e9208fa12dc0f50996090c14284f102ee026440d80770a0a096c41d96530a7a026404981f88a0b090c07a828530a60e2c1c48e1f195d140624284072d7d0a160bb8385070e0a141e344cf8a0a16ec2db8a5086331b3c2bd428582ee03d404c80750f660c62121c4cf04b60c4c04c8243056e15741ba828506dd133e12d83130132387c26783750ad62fa45688093107659cc29e44cf870e05dc1c2884486e31a0c2ae425b82ee005400f825b10120dc437280f30a021ce49dd437181ea05dc404831989961afa12dc17701320e141c387ff01ea132c11f40f582ee005400f88090ff603d412d88310632097c04c809306e20a0c3984371813220c4c3783190126133c18b817304b61ee442386d304be0fb4a46837110922fa4593977d030614ea424d4d11c6d096e418817730de0c643fd88090996026400a801f123203d412d88491945213642680988633007c18c8177101200543fd80f4909b179c60e457b87160e142bd4319acda1ee4418831902ee0e141c3884d1c2e0f1a426c25f07de0f845f4863705065232418c831099e05dc4048015003e22bc07c484b81320e141c383c5078e01dc2f6484986225662422c025078d20ee1c58385307520d604c831b21f520c60bb87e3802a007c3dbc80901e5132e0bb8385070e1f8c3db828904f647c4404964128d6132c329481b870e63a2404c09910070e141c387fe8fc705dc04c8385070e1f8c3ffc075078d1f8e373870d0a0233ca3b4cc3502ed1d9e1f683e70ede1452398c38b07122fa465781f88e5f4bbc7f6471982ca460235cc7c50d890a16147828517d1020e142808289e320243e7891889d729344ee818f134111662758a4308b225fa275c4eb12ee139c4ba44eb89d613c45144689890a604a2f2c3ed07ce1ad428a437786ee0252280c38b071214022e5c6b7054e513437845938d6e0a9c59486f0862b0c5487d42a381321c64878965f01522f7a13cce1f054505de5098e1f0b2605dc010827905471e9c401809484f305dc072c0e5141900864f88a0d14320084072ca1519fe28341c3847714125bbc68340218f26246401080150036007c3d98a1704f20bbc17688cb139e039449e80f108f2282213cc79312321ecc50b8279120e46c448188970e06444c504950d05460a944c5893d0bca58f213cd66304f2138427389730cae282a2c9c1770b26172c34483450f4a449c70f86b91b0d1a262c98177141a286450987bb12321e3cb378a148b97) (ReplayFast.packedGroup 6 0x12c1c2838712c6024c7fe8ffb241e3cba086c09901ca03644d9824114a2008442689970556012c0bc878706321e843dd8a4514aa59ec47691b1021a20d44b1410d93fa0cc402581790f0e35cc1af823f043219b44e140e5936a03940de802503e903960de80bb013103660e9810d01b200841f783e107160e14072823b0c72176436b858081cb03940258179070a066c33986810cfa42a43d197b52121066e072810d01b2012c0bc83ef07c20e2c1c486330dae07ec1d5870104861e2c15787c92346296450089e905c6066a121c0d907c20fbc086863303f60eac38080e505ba0c240cdc10d0336012c0bc878714ae29642e58a0083f70f841f786330dae012c0bc82830dbe0a143c5410d81b2097c025817903a61d2c5f482832ce103660e980d903f6161c025817901320fbc1c283e70e921d0c3a5810d04b62fa46c38d7b1cde614c121817684b70e1412d41fb8042005400f87fb03f5090e118856a81b30a9c0a8804b02f202641c2838701b2024c0e980e5048619f48489087241e3d6a121c2a701b2074c0108015003e07ec1f083ef0c66201c04c8093009605e43e88545061e07c20e9c19b070a012c80240d98336012c0bc8787136e26944dc86bd01b2090c6c781d311d60b7437189a711320be48f189b085f30e14c0a8b6c81b30084025817901320fbc1f08385002a007c1c3823b0c7217641e4807501b21b5407c4243870a16cc1bc824281cb090c2c3802101ca21343138d5481cb16cc010809901ca35fc11c82ad80ee076a153c7e3004109e61f783e10da21b54319421f870a0e1c1e28020833700841c283870336334c0cd860f009605e43c38a57136a1bfc4eb821f1afe20ec0e98a5913ae026416e873505e208f487d8966843f00841c285e106f107ee40480f8837b206c010419b837a0e140108387078e012c10f83851fae008404c80750096087c0cd838504f20a9c15681fb0c1e0e1c04c805b01762314025838505de3ff43278f2e855b012c0cd898c854f012c35c817884f309e402581790cee0e14025900684f3090c0258d76843f00841c28387043e00941e4421f8b0e012c0bc80990d0626d411c85ec83f707ec7fe41bd8b0e09e2088c04b02f20e141c486d1022211420cdc243033606f410f425ba8d6096a13bc04b07de0e141f38d7b1cdd087e025817905ba1e1c52b89b5062e0cea0dec04b02f21d341f6838b070a0dec1c483e71c3e1ee46578e6b1cbe497473186771cce39bc29283a88337090c2c38021009605e43c38279109a087c1b882f9055a0ddc0de847104860be4010884d0c1e012c0bc8787054e0fac47188b111fe066c4ca899f130a233c0cb8277069e544c4d0419b833623642c885fb268d06f62c3824304f20dc417c82ad043e008442682dd009605e43c38a49133a280c4db88d9037a1c8c45c82ff236227ac195835c86ef090c20183771339100e02581790f0e100c238c9fb19762622201c19d009605e43c38219054e26542da97cb119d0dc610f80210b0e090c13c884d05ba012c0bc878706e207f420189b7135226e44d185928807008404c8385070e100c05d83c688070264120953687d7012c0bc878709d212cc378437186e2012c1c28ffc86e318fc1f5421f8042161c1218279109a02640258179070a09243d783710cee11c410f82ad208a190c1f5cdc307d5087e1a9804b070a087c84a83eb110e223494d923f229e08840df8402843f0d4c321821f1b8220a2238c9bb061213aa201c04b01320e147af80bb1ded0fae0258385070e53fc210840521150dc602581790f5e026412483530c1e0fbc1c283e7070e421c3439091209619bc20281fd2c6a108219dc1d313ad09e642580208487161c01086db099e21343cb423b809605e41f783e1070a18ec31b92890ce619f45f48d751cd5068602581790e960e147298e5517d10436010804b0fba05e2072c5b308050086509804b02f20dc407287c100410396509838b070e08ec8f281a10b66177c07286230485039611d8a13036606842d9838b070e47942ef8a1506e22864086804b02f21e1c50b870301ca1f142dc89f0847709e40d085b31426012c0bc8787070e262c50a8d830b76284450788c90d2e4dec4df8a190c7e19cc19d8243142e1c0c11d951284f3284c02581790f8209e4010c7bf00410ea6242956686ef086450143719426012c0bc87a70f5a039217cc04b02f20e14341867b21510ab60258179070a412c33b904c8343012c1c283871ff6400c0d082ad2002195c56642ad8342012c1c28a1302f23ff433e90050cee401c1bd82ad0a4214dc2138fff110a5f240c18054855b06840258a1302f20e1c1f6838907ce06149408515141a1e9c68741a180960e1450981790cfa401433b90070bf20e1c7fd840d1ffa0fb400d83e7017207f4156920703420be428d876330090be61c2804b070e3fec2068e111c1a284c0bc878707da0f9c29087bf0f5a1f1429b84270a3e33e47ff888508a627c4bec886d075225cc50a893d054e318c2c78af910ad06861bd8a13009605e41c28677200e3ff433e90050bf20e1c7fd840d055a21041f3801b017207f40d082f910fe109a156c3e70036284c1c2804b02f219dc8038ffd0cfa401405c81fd070e3fec20683ed110e4a34211852105590be61c2804b20020e241c384ed09de33da156c3850096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8da151d3f71186458457682c7050b588402a423780c2152c0f6901303d23fac05e803b230e0a1420491072b6e624480b8683054606cc11b85e9054e221c20e85210a5e1f44269900c854f481c40691412fae22940c842a380c2624480b8683097a029c129836d06ca503400a80613122405c341825301e20db425e80a71c5e037c80780232ae214a4a1f88870bda481c8a087c32fae2bb41738d18849f0a84030824f03da0a8a127c0bd050a018412782a3af7a404a127c0bd1b1619fc007824f016a06ccb7d85550ee90a8631f962b31c10a16142806118de3fecbde8ad720250a1603085ff041e09e4bb181fd04520894b1598e103da07a48098feb28225ef48b091411ff6230c468918727ee619cbeb84570c92155480b8721201a1d8cadb84cd0f9909e601298e31da909de10181bf091d09ae00a80cf27bd0986b4a88770fce572212fc5ff0406603498a425d84ba1f4a12dc3172ce106960d285c92355090e3a483fb23d6137c1f884a6847f4d8497d423b8c0a4f0c5a9421f8daa2072037c5fd22a621a4430914b107a01bc3e941fb9c8e166485e41d3a4b206320dec53b15bd06be21181a9a5ca12d20d0c7870a81066e2ae9048831f239c42985b504ea54820bcc01502c6125c067945122ea0ff4a47941882ef0fecb7297928223125cb5d410d85e22a8a076c44309ad039e00a81a9035e008a072c015247a5d5c3c040d986fe121498e40998312119204ac1c11e3d020e90e80548097322c3e8402180a6545420a81fd30b60eea00fc3bf2b55006e0df81c520c9005606c8021009605e41f783e1070a0e241c380e5002a1efc1e285dd0c66007c27084610036311c844401b803e012c0bc80d9002a1efc1f787a907ce00841c28387078a1744332852106f6006c22a908b2102296c2769566803f012c0bc80d9002a00841c28387078a1bcc1c4801f08a214dc800401f8036012c0bc80d9002a1efc0108809129211bc511401b809605e406c80150f7e0fbc3d483e700420e141c38099078a174433286f301ca1b941f68389003626d400f985525020a2414892a90e3e025405c401f81b2005402581790f7e28ba00ac01f01b200840258179043e17742f186f30106039c0868015145e28f4239846b129203b4511410d803e012c1c2838704be396473284550221039e04180d90dca012c0bc87671661020e06c86e5009605e41c4838708c2020c35a401f81b2008404c8385070e01dc2f483ca802b012c0bc80d90dca1bcc00a80210bba0f841f780e50c660fb41c2838907ce007c29e8111021a114407380f302da13240fc411193a228ac0c7898e821b34cc51b846b143d039e07283ed07c20e141c4845101ce136a072c0d90042012c0bc809907de0e141f3879f0f661ed42f286b501ca1744332810d1cda39940bb80a908b1043606c8021009605e43da879f0d6a1b9404c8385070e04443ff85f081cb012c0bc80d90f6a1e7c35a86c70dca039437e85f104f60442072c02101320e1403a83ce81b300841f783e1070a0e1c072819b01b2043431985c70789043606c80e5009605e41c583870ce619f42d440d9833604340728021009605e406c87dd0fa103660728021009605e43ee80d9004220244a38a51021a066c02581790f921f6c23a8a2c8337043407280d90342066c4fe81bd04be09844ea82df13cd06f606c819b037a28e4072804b02f21d0c1f6838507ce2fa46c386eb24ba295451684e71ccd06f606c819b14a203940258179070a1fec9448a2117d21bac2368a2c833703940258179070a1ba49448be8821b03940258179021a1ef43a481bd0dd2066a0dec04b02f204343d280e50e921ef43dd8099037a08c40bb825b04ee2fa20dec04b02f20434072874b0e921ef42b5819b84b62fa2086c0e50042012c0bc809907de0f842a2810d0f5e18cc0cd81bd03a607ec1568d8083f704341f083ef01ca012c0bc87af0c66066c0de83450dce15141c580150036007c1c385a9198e1db414392a904f207ec15341d3821a0f841f780e5009605e43d78633033606f41a287b10dce15141f6838b070a0e1c73481d30b521db4954827909aa426c25681fb864a4a9c15841d381ca012c0bc810d0f5e066c1a2854501b20e2c1c48a5313aa074c16e82e7254e279c8d182790561074e06c8a51009605e43c380e5021a1ebc0cd89d51b1e239441982a114a61adc13541bd81ca183c06c8021009605e43c3838b071216cc2b985c72346294452989d513ce1c141739892821b008440480e5009605e4086819b0cfa087a0cdc2af07de0f8431c83090f150436072804b02f20fbc1f08015003e33cc10f867d0c661f1c40380f281cb008407285cd00960e14072809901b20e1c4d98241021a410c822840524d6108476c888510da0eb400080bb29463d02086c0d9021a294c072802100960e1404c817907da0f841c3819b0f8a28e40de896309b612c4841908d24d63bbc03a86c4837b012c0bc87c5013226cc0108093061a1b120cdc0d914a2043452986b7013203944d98241004221344cb804b02f21e1c4fe82191386066c3d682a30cb228e44f3868705c61c142d985d92cf22914472818f112e275439984b1062a258a0cdc0d913fa294c5288021109a265c155804b02f21e1c1c2838714aa0cc40cd82ef06ba216c66988e72cf629120cdc0991366) (q (ReplayFast.packedGroup 6 0x60da1e5c3170052075c1e58dd71e750f2e1e58205014e0f641f6c6030cfe106c9a68d7b0b2e0bc21ecc205062e00a41ec43cb862e075c1e583eba94a3cea1e5c317040a075c1e583e087cf50dc79a43e1805208141ecc1d71bae63821e5c405269a161cb6e886f10e24a6c4449269083e3cd4a1b85332e9a3cfa18bc3170757537c1024317875600a410281d7062e10b4a5d9036862f0eac01481d70796401481b9819062e0e4a1e5cb4d04090eae0eb8205005249ac474888710c60eac33c83cb07b240a493585871bee14bc81880bd041e49e456f85070ccd0f660f68244879710142c383cb267a4d3480243cb9ffe40a4b7581ed07fe5b321d5d139036649ac2c383ab014e0f2c030903c87970fe40f6867f0aea56dcc41844729a50eae474888710c60eac030933d200d0eae030902a87534ff428f438b879a56ea1c4c3450f4a54121c3c77317410e1642a98752f4d0dc6a12846486af556c800420586ae081479594a503ad08161b883571fc608140eb83851fae23a46fb88871fbe481c248844b264e4c2cbe843859fc60c96014840506490dee24894e686e30d5c0eb837104090dde0f894ec86e3005402283711fc24fac1ec87df1fca21b471693cb1fbd0dc6a2a93c51fad0d969aa886122f221b4444888f2a890d7e1ac822086af5aac0eb40ffa45a112c0b693272f2e03fa151c55d2009081615181d72d563f8c7ee82051c0e380c0148045080a44e447481b50386221c4428889228221b4905954500ba040c198c5fd290248aa102ce071c0600a4022840506fe53fc4438885111244e443697c9241606d40e1954500ba040c8a0920728222bb49e08457040a1c2cbc743258ace5baa151c1d705460cc41928f2b0052101458d92128663529479a42a7a4363cba151c1d7054e0a8c01483312d5652ec7f043318c060ffc2028671048a15d46dc81ef2b6e0cc41928b1b2aa6221c442889d10da077cb4a84832f9e3f7a198c0151fba44ec3ef886d08365b74b4a870f0b0e4094198937c864b101419243318ee6330a153c1d7054e0cc40148405227223a40df88851bee3f7c1658fd526625ac402a4331880a3f94192d69722750a9e81582771fb90a8e0eb82a3054d0c66b7c8317a6464faa153c0292d523f5a151c1d72fce00a4b548fdc83af0a9c808831903ae40341988ffb07ea0a9c80881c500b20c5c79882ab222d075e00a82a72022071415181d7064a3cc492290130cea0cc47fd83f7041e106c6de949324d235e494d803f110e02e4ab7850d201d0cee00a83f7271230c4107841b269a36f45fe870f23565114148827f0516127c04c4331854e404419294b71e610c961539011062e0c66b4d9012862f0c5c7fd842d03ad0c5e15390110546075cb7b886b2d661f9c01f914c861f056497f430d8e4a14cc93b8422854f0c3c15182a71e620c347fd8317229e4a6c4439275202e0fd4ab8900f17f21d340fc82a30836075c1538f31061a3fec187914f2536221c93a9017041e237c33c8e1b014e48b422593270aee15bc2e393190bc24bd433380d108760934a9687a525990c5e1868ffb278a0c3e1868ffb054e3cc415181d70cf200a4806852f007a0c3c809914f24261fc494d87f3080e452c443900f24ea083c80b8773246e199c1f29547058a567c02a815516d248d218ac5c7073d0c3e1868ffb054e3cc480681d7054600f429783f7048a15d41d281eb087a49a47f587f302b248d2186c2a71e620a8c0eb86791c36029c91c9013269a165c17882f9ae724032178c0150c06106c1fd8cad20e50ac639686151016605a156c5fd240e20348a081958c2e38140ca42a78546075c93c82a71ff6152c0f480bd230e29cc7f5867915720b1c0af8054854f0ab480982a303ae029c70d82a703d21a8c7f542ad8546075c70d80a703da0a9a151d015046e075e7ec81bf00b2075c79880c3229e35e494d803f110e53fc80a841b308202d20ebcfd903ae404c70a8e190546403401481bf1dbe3fecb4194c0854700a40df852f0546109a0ebc0151fb206fc70d8059014e0ffc15681d71ff600ec15881db079a56ec8838b5918c21b542b8900f1b7a19cc97a85290a7e316a158c0150c060ffc70d80a70ce209142ba8db903de56dc368841b1b7a1c3c241843309861d6c359900d0b2e14bc33281df0ee6455c445900e83af0ab47ec805903ae076c17c41d7802a0ab43388059071a0f1c30183ff1fb206fc70d80a70562318480681d7083636f47168bff092a4e84839878105e10c2634e84a285ff49fc1ac926485f340440df8059071a5bdc2b19743079221a46308c5d0fb219cc31185c1202e1e5463242f18b2e330a158c0150ce20ffc30181bf1c32385420d8dbd09060ac40f78be11fd615547e7870f05e2101c80793f100aa0b640ab82c7258a2ae2178c1bf17c215a42ac837d0052301c210843f110e2234444880d108248fc90581910c02087411095c905360d5c02087d4856300541ff8dbd0836386c053938718ae15543878bad23b6126480742ad9fb209dc80a42ab8aaa4c5a153c0bd04a10a8e2fe8887111a2224903923f2416115c9ac821d0442018c02f8201054a5b1a150c48b00a9093e2108887240e115a11bc061046e404415081c52d36404c0f6854b2eb23fea11bc061054202f41278ffb0a960fe40f681e920263fac01482a30aaa) (ReplayFast.packedGroup 6 0x51141d2843d2bf1077e0378ec51d9a3b24202837f0272056c0da8ec3230e054420d805509160b1ca6697a1109e226c76982f30c063b5c33988e1231e077c76881db038231120efc6031d9a15d419881de8273056c01d81b5083601bc05380bb1b763b241bf840502720a847698421110e0eac76282f500aa07ccb1743aba40e36ec1fc817128d2467c2418721259a12fc26e42f580de02ec764840502b604e405381b51b760a847698421110e481c442806f1d920dfc01d83f90bfa467c89197490e4e15547678ed701d20e92150c01507f236f40ee8493092a5114a42413980de02ec764840506fe056c01d81b508363b3409c805505423b140b291811da617f4210955b110e3b3c8a0849d05e90a8603780bb1d923b341508ed3080a093a150c01500de06d40ad80bb1d9204e402a84051b760fe40538dbd0906127c25082a1070b511498b413982723b34245840506fe0b2c7698357a8d2557a09ccec31d8a3b340ab840506fe106cbd082c71da6180c4748887110a1fe4428886d2b3a04e417981fd000e3b5c1d68673279d0a863018ecd0aea19c4198953503bd056e150917502b50a1600a95f70836518c0238033274e496c716818905020a5408781dd1c49056e0da815b2a6607f401982a1050a5b642ae90051ff63ffc2fe837f080a556c800957929060152142c1b502b60a8420d80a7050a3f5c7ee8fd51c2e0ffc19c835700aa3f84a668d5a850b06d40ad82a1014e0a147fd8e1707fe0ce41ab913320210a160da815b05420dfc20282852af20ce42ae90051ffe3fa480085fd08ae12149a54339802a4e9c1ff8dbd02824c0a142c1b502b60a8414281b50542056ca998033008e0f14894428580aa0a142458405014e0ce41ab83ff0aba0d96125900486af0054a99841b28c600cc9d3925b1dd207cc30186711af6045c0ea942516be2a8219ccfe91c2e00c41ff930302a2070a142c0152a6607f49d381751ffe3fbc70b82c707fe36f4981848302a2075e94381e082b7005415081b5083601bc0538ec31b763b1c2ae83ff0c0636f4241803122663b440ee86711d9a0cc40eb8ec503de21cc0a8815a83af00c41ff81d705090cc62978ecc854306d403780a7017636ec7648ec7080a157415081dd242e3b42150c06f01763b24763840505410c5e38e82d8854302ecbdf8ecc82b73b3424186031b76029c44f85252eca056c76741b5862e0cc40da82a118de32fca4342a1862e0cc48c38c6f036a5d8c0378ed51d920dfc1508333a2ea3b32150cec30c1e0a82198c1b50c1e157418b976300de3fec7eb90071d8e45d47ff85f906fe0cc402a957906ad0cc6245981283871104297954a836b0c5c8ba81c3066206d47ec901520264f74ba39010836b0cc418b81c32ec60ccc19c85ff06fe00ec7f18fdd2db23f540da955b00aa55e47ef433986fe461c637833920520a860f9981302ca0a8219cc5ff06fe00ec9ee96d9226e1f5c8a590271fe6547c0da8365205d0cce7f2903d20564f7481c81c111d22234442923f10fa08740fe915d016210640ba9033090a1c1a198c317038600ec1fc976300de3b0c76a8ec91da63b34101837f2db23b14c0987d7196e06d42428ed11dae015476785750cfa46a419c942b154d070e18b9175062e5d8c03781c31d923f6480a8ffb201a0df4c09848b090a0154abc900e83870dfc19883332f6a3f8c0e180671fbe4b5cc2b4365aaf20152199c3291fb90cc680397bf20550ca69d18420864b452cbfc431780de02ec76197b51da90ab6c128054846f0744c3f42058aaa45420eec0150c060ffc6de8671083638b41788bff0b2e3f3c9d093d51985075e0ab94cd10c2226c1c984b90aaa1c847e741c39fca106401c96d91faa06d4aa68054836b17fc24582c7103e0ca2037c1d7080a00a4a5e806f036a486c79c41b583ae0c5ca5e806f036a40e471b820500b2029c05e92792d66083c20d925b009e17f40e1854b03d23fcc11b903b055a19eca74902704a612048c681dd057e5e9c0c442ada97a152c0f48ff31c6210141bf86ab059a0ab4ab7902e8387183c1bc83c91596400a0dac1d700c20812037c1d70052375c0eb806f008a10141d5806f03ae081418b832506660d941c28f3507ea373c6e9863f042e06d479f874d17f106d6014853524ea44e4a6a8887036a070c090914106610e166e78dd30c7e00a410b8045080a14bcaa994d5110e222409081232282482c02f81b506610d961998045080a3cb41b28385075752c479b43859baa083c33c80a7283617dc11b8f3f0ee6215433381850b3e45f41c24365880a3cd4aa98dcf0c7e0ab2199c0291bae01142028f2f22a6159c1b2432580de0f8211bc7272c9a23a2037c3ab040a01bc18b823703ad0976374985e846f085c31f8679017a083c93c80a7013a07a411b918714e600a4022840506fe23a489c926b154e2ae44428889036a070c370825d066621b4905882330f6551204ed6b3001e106c05e867904a202741f28d7a846f18fc20283251ffe38341e58fe880df0eac18b8029040a075c022840506fe08dc8158e4100de401c2a581e91fee0f2eaa982ad80520114202837f110e22144449469055a21b4905848709121594b6e8e8500bd01be351806f1fee01540f4816522a90c5e0eb831707d60f2c18b820503ae08dca528f391e7a4fac9a687df0b0e))) (q (ReplayFast.packedGroup 6 0x38ea273c20f04b91396adb98832671138e300884086070c0c12644df882e0f840f344cf87fe07b405e809d277910169d1842685575edc14b812730510a9e01980bb008e44a4a9942798556064a0f3c4171af6450c0a2413f806602ec03e407184b2639c1aa406f80de01c4764805b804a04e40388f3100b604fc9229012827f01c409c8f311c36029c09f900d07f6079c21f8471201e124c24a84072e765d3c7fd41e7827201c479897632c0504fe09c8071167e3cc202dc06f00e23b2470d80a7202204fc70b8ffb006e0f0c13c841b00b640341fa88f5073e15dc2b7844303ce12fc1d9405b80e2404409f8fd9202604e4798852f054e101c02d900f065357cc178d26d00a90a9e03881391e62484c2118005110e4a6c0468159054d09e603780711d92404409f8e171ff60f0c80981391e62405413c900d11ea1554853427980e25d8c09c96331e6104fe0388e1b0272029c09f86710c0609e41fd82f106ee15b417cc7550c6509e609c80711e6201bc76493dd05f23fea09fc13900e23cc40378ec927ba3fec0179763243501e633a807881d317f488a407983d61cfca83407180f200940378329005a09e403c8071080a022c26792130fe20fd429085350a52452c76b8ecf01d221545fc8491296a135c3a6813f1da63b14107959f30e20152269c36b06ce0dc441c432982720ca403c427984f201e2267c4052c663b32265c3e10945132627f850d0f9d12ce33580a914f512c6c35811a802b005454b44af802a3022256c0150c3d129e00a8ca6876700541d9448f802a4db2243c0153151046e00a811a821700540854471802a36f21d8c015076111ae00a980088b300549f84451802a4d6a21fc0151c5910ee00a90b4880700549e343f3802a198a06dc01501b50fbe00a95da87d7005492843e1802a1c3a199c0152a05073e00a9404836b005489f4145802a0fca071c01501c5008e00a802280f360cc03c40cb82aa0152055c5fd24564a8c88a4079815601bc09c8e9d00f201c401b8dd5080a0dfc05388e9110e032c903841b28d2448c8cf84830aaa1c84acd84bf2599032e09c8f35027201e405588e9110e4504202837f0bfa51a4aad848b1e6e01540c192a11b9102d63b9853a815704e479597b51e7901e609c8f3b015604e47958079027201bc74e807127ba3ce40e080150c0604e40378e9d00e24f7479c83f71baa029c20d8dbd0906032c05a8f3f0e9619cc0e740b5808e49d4377888d247e1f6410e85c103fa155405a807725f5032e09c84830c0601bc74e807127ba0fdc01b8dd5014e05140da80cb0e96073e8f78bfd17423cdc3b1852908aa542a065cf391e7e4a4c06541b59e72375405386730c4e3cfc5b385350dde4b1c63e84bf0a8505163018f3926fe30b43398f3f0dee30ba03cc1391e5601bc74e807127ba3ce405581c11e5a07c40da803707ee37540538079073e2d6479b968b309101e600a8dbd0836011c03b807924b60ccc05981d9028a050497c41b59e5a3cac61686731e7e0dd41ac8c22815704e40378e9d00e24f7479c8f3d0b123cac2029865169d01c603780ab036a01c491c81ce80e302ac0da8071306a3f5c16e840506fe23a43278887054f4504903919f025e51a49159547095608042894071880a0dfcc1a8fe911d2193c443815100e263aa0dac0ab027201bc0da8e9c83bf0b14163941f00a906d6797860f1c2d043624e98ab24e102ae09c80ab306a101401682a6815702ac09c806f1d3a3cec012813903be180c7978405242e3ce4338810d07f61d543198555036904360868f2e83bf3cf40ef8f2a84f301bc13c43d9ae72409a1e5c43d02ee01521d5c3ab1fb90eb60f8863686ef005433883fb1b7a2ffc1bb40ab80de02ac0e79835015604e4194c06f004a3a720e7c0251d8d04360e78f34815704e40f88329075a02ac1998497019e058ca0f945114ce4fb416a810d15461a6454782ef307e4682199c055058e2a4416c9197231e0cfc34c8aa304fa2a4c8d096ce815704e41d682a307f602ac02a840507960cca055c0152c3a02ac93d43cb87960f64c1a8f2a87b344ccc1a8f3887970fec1e58f2b02a65ba49f1947d1fc90f2ec1a83fb014e37541e58671270e15b417843cb83be3cf21d6cf2d306a3fa21d5d7391e550ca609c8329080a073c199d6031e5d0ca679a98351ffd0bd6b64954685e70d642a08d4483bf101419441cf880a5efa0dac40500625baa0adc5ff0406122c1eb9344827301bc09c8025017a0ccc0378139004a02f413c96b3001e362c76992791d92056c7e28ec482b717f4202837f2f4201540c18ecf2d42230c22b4139827245d40ef815b197e06d40ef813902b631bc0e7833903e5073e09c815b18de073c0f941d7858e1ff20e7c15b0272461c02a81b503be54cc0fe93a702ea05440e7840525163faa0e7c015230e05449d381752a6607f402a83f91b7a120c0eb841b039e5334a5f41cf802a0fe46de8483008e461c0e783c30836518c9d3815124b6029c705811716420bca0ebcfef058e075a179c1d92e960a0421e818917fa56da0efc15b027206d403780a71b76077c15088f883bf04e40ad83f92aae00540378ecd0272056c1fc81b51d92106c76281df05e63b4c2fe845711865a8476791a903063024a3f82d485e700541fc8dbb230e054401d80a71b7a4fc424f84a11d9e) (q (ReplayFast.packedGroup 6 0x41e37f810709ee021c2ef833b071a4eacac2873f0fda45e4b7c82f91e090cee08384f707f6177c1d3860327523bb49e281db069e0f341998f0308e21154249846118b1041e04385df229e1fb43f7920b22f2455c083833b267e3bb219dc4a50676177c2ba83f7259e10f433886031b721c841228471090612d429881f10e963c223b3c683259d1cfe72e93ab1b891ce643e83388e57029427b93dd0bbe5ce47fe468387c2538a27bc5df2031079e25781e68673106c0ba80a90d0613da13cc0bb06710296052833b0bbe1ce47808045218a39ec13c9057074e4ed484683f70e55029630780a48e73177c19d8279004a415a358c5df20b64fac76d4439a5d6015219dc2790bbe0e9c35883f71c3e0cec82d80250e550cee3588e1f07ee0e9c19d84390e574c5c385c6750836083c3018d7b07ee4d345fe82a70dc71b8c8d5829104fe026221cc0250677177c19d860f014a09e421c8ba71db510e6358803d04f2177c20d860f014a3fb40ac8087074e02343f79157087207c4383c3f70c064dfc31b863b0ce61c1a21cce4f1c3e10e45fe867320b2626c7f3433b8d62387c1d3870b03d60cea391c5312ef51c2e13c86ff8bbe3f6a13cc2170c1e177c1d380a5010e1bfc3588279229e1fb43f7920b22ae1c2c782834f25f91c2e1fb84710906431430184392b2a18dc319843d03e21c843a584b50a62436213cc6b10c1e029438582788e1f102c449470b874e177c30780a50dfe1ac41fb8087042e180c21c86370c6607c43a5870f203110e69648047006e0fdc23885710e1623c421c470f87ee150c94990230a623302358c60f014a177c35890c52e724242358c60f0d62029213cc3a70bbe085c8a787f1102200b41a783f704f11c2e1fb8603083611c49648d7b17421c5ca39944709451bfe2ef901d0c1e02942ef86b10dfe406401b83f70ce6408c38583a10c4e51ecb71470b8ce60fdc2a185312e061bbc5708077038231f2358c5df0d611c0ec288eec8dff0e9c1fb86ff0c4e4c5a37fc087042e177c1a781db018629f2358d3d71ff913aeb8b84ea8d43128c5af84398872008a275d84d09461a742c0438b81a2033c251436fb09a051218cc0cf00450c267e782ef87c20c243ad42a7a88e0512052c5df014a407a060c3f909d502960528025018207b413dc5df074e3a9c7b781c527d600a43f0880d184e064c7aa85551f9903062ef83a701820c620e6d7671fa9029639a82cb07fe11c401c86030836177c1d38fed054e076c1a782ef262e15c40e6867311c235ec5d087170ee643c41c5862f04f602940af87232c41029631782cb074e106c3018ba121e20ffc23887170ae2177c7f680390e5e128c54586b101a223c453b8051235619a40528a8305c62a0213dc6a1254e0dbc38180f704f6538a1c5c7730e2e00e4918815f0946111c1c541cd9fda180c20d83750dc2308c313862f0dc631540e6870a8dc31cac7f642ef8bbe1cd4153834f03b60b2c7f683ff08e200e4301841b074e0f243708a8501262dcc39780cf09420bbc33988e108d65e0c05180a909c619a2177c37505de13269be8070869f1bfc3878f0485df312463282ef16e50a9e16583ff08e200e4301841b008e3ba4a9982a724fa518c05d83eb0422588439c834f0ce635ec08b81d913c60a0415f84c903110d3e1ff82cb083654cc1088039008e0faca3185df074e5c0c385834f20391c2e1ff84710c06106c6bd870b17422ff491e434f85960dd41ff80bb1dd218a41a78ac720451ce61d383c48e6b177c79947338dde3392398d1331edd1caebf98fda8e4704c4a23470382a2024c3818a8a8e1f1bfc0e08eda8e170ffcadb8fcf0da21c1e1f0875a8e0729fc1738a808dc3076c61286ff0dc23bb48998f048e0311643c081812da2005c0a34319804a177c70f84cf1eaa3dbc18c8ea68dff06fc0e2905a8de306fc56940c18182152c7b8833ba69a1ba419d46e3851646ac8e746e1a0ba3b6c7a186df87fe3ba236ed29b26811b6e1fd96e48db31134a1346d388964bd4a55951a8d9b10f483b46cb87ca1824a71839e8d8b180c33986648d871ddc46d455b8e56156c30845a987f619cc2d446bf8a4a617235ec48b3011176630385d88d7311c424a84930709138e0738cc68913122427146b782a63fc235ac3512da11aae29c8ade8d2f00449f641cb8832072c0e883708d071d8ca49466d8c060eb2331c7370f9112ee39684bb24a9195e0ac989a8ca70f8c24c93192b99188e3bd866a8c3f127c0a64617890a1494b06956e8bf705c493945f187f200e41d284e5087a182425b85e9890605122f2c3792ae50e1e20b83868bc344cc76e45df874e01ba26fc417095e137c3ad859728c91776903936726ba2cca2ecc49b0289174684f86a320f9173620c8e608b9719ec8884049823601222e0c5ff293d16ee9dc93188b735e94238437783ea338a17cc41b07f6180c33883ed08e235ec1bb907905f116d644392070bee05b4225932726d6625a2d8c417092249741fe83330c1605b445a94ea8b53180c9cf4593adfa5aca142c0bb05091646301867103ba106c6bd458fad5e4c9a2bdd191017e15122bbc0bb11f115ae13f84868a8b0ff429ec49108320512299c6211951144e53889e28a0b568cae444f187f20094a4a97911dd113be979811689db0fe401284eb9dd232fc0f944e98cee) (ReplayFast.packedGroup 6 0x9e602d8e9c83df1ca430b41d7880e484a08bd26f096903260618a88814b12142928407041e19d4c58803f2ade54e48848739110901e621e969880b70034012805b00f2021c1ff8279050a49cc774861b08e207bc0528fed0836518ca998211004a07f49d3817502a2021c30d80bb0066011c0eb9771022e07fc11582bd03b20afc06441d79f6a075c85541ff808e009420d925b03fe10aa16cc1fd18cd01e616c951d00b60f6403c8731203a07041f6c563222d01e602d82d90836387c03c8ffc87b300947ed42d980b60a86006900a84af114c0e9d7e303a5016e0538047004a106c02d83ff04f200cc93993a72a66518c05d84710422029409c9771022e07fc11582bd03b20afc21580c9a4b213fc0c6802301be234a052d5330422009414280bb0836518c019827907fe011c30186711af6045c0528ded054101e616c807880b7095c016805b2a3a03241f6843f229e1fb48bc938107b10fb60648257005a016c8a787ed22f24e041f6442b885602ca1f6d51d30f1032612b802d00b6032405383ed087e0b6402a8fff28024baa1f6c25700b6453c94d88870836029c03c9571200101e630193c3191e01e4261425780b6029c12b843f1e6a0b642658f2e85b300dc277425780b6547412b80311e720b6479b4257aa3a009420d86031e5e0fdcb4783bf2786007c02b843304ad04963f883d52481032606480250836180c037951d024a0fb40c18dc903fa16441d5869507b23ce234acc670d2916468018fd718ce3cba1f6c06f2a3a16441f693d707b10fb61f68f348d2b44cc79545919ffe3cbcbe0900089a72d4c0c64125809a0fdc09284d3278513de275863b07c20cca277c413077e0e745ac44df80ee30b2269d6df077e0e74a2344cb8062561a263d43f077501e6a8e8413009a0fdcb4796df077e15c49238057073a10c410f807904ad130e209804d0c060fdc01b968f2dbe0efc9e19247073a10cca23922321f2118c0b9848985024cca1f6c0311e6e3ce4b7f938087d30fdc15396de838700c40e143458ce6180c98f841309d618cc39b83338d42128c21a97e285b35e7c9c0429d82a64f8a13dc22b077509a691f938c84af4654122d78103b20a0423141ff808e4ebc140810f03b24d220d9c887113a1afa083c48b02aa5582063c63529da52ca052c047006a0fa2006c00d1c3e133c2ef8f33001a180c33a80c72eaa02940f582451c3e06cc8a787ed22f2083c20d934d004a0974a49859f020e567c3bd81fe820f177c083933f1ff907fe26981cb049906ce00686030cea031cbaa80a503d6387c107841b269a009412e94930b3e07fc00686030cea5d540f580a5048a177c08381b31ff907fe3bd81cb2b860dc20d9c1eb0bbe00bc21c87ed241645e476592fd03660a741268555068a0776b868634820f177c780825703fd031e39a8107014a031c0068e1f0cea180c0ee83f70aea36e4107841b269a11c412e83e10b2e127c35986d12d31077608385df1fda5dfc063800d269a00940ee858726121fa443681ff0e1e4b5484741dd8cea083c0c181dc83ff00342ef90c31e02102c02293972699077620b849d292643c4b464107818e03261fd827a818f015406381730bbe3fb4977800d0cea083c20d949322160b1c5d740c78c060fec19985df1fda4bc408383a7001a387c1fd85df0cea180c107841b269a009423880c91af6524c88580c7098e1b8c3194107801a387c1f640c98cea083c20d949307f611c4301870b0b5218cc07284c306a22d9c0079108818f3fb41e482c7174900362ef8fdb03ba041c16583ff05b213dc0528603018e105c0da81450906003416583ff0ce2180c2ba8db93106387c26f400d8bbe3fb42ef800d1ff9031e0ee8107059600e41ff80a50ce2180c06481dd020e0ffc05286710c06031c2ba8db92d32106c2388447099500362ef837f1d960154006913d058e0f5495787e08193057cb108131083611c46bd84a1093e476c7e7807126fa1b4447086b308d655d40549782818f077427b82d9020e177c1658fed2036177c7fe840b001b00c42ef837f1d96388470e8055008a06fc89e8be1058e1f843ef959d0ad21564406800d091208040ff81910192031c34a826910850b660ee8107006a0294338860305b2105c6bd80bb008e518c92d8ded07d30fac27742d98bbe077408384f70a76406c1d3852308aa106c05d927d28662b52083c1070e690a863388603028a1a8438887170c66172433241dd87f6077413dc49708e1077608385df074e07740d58f431c9e1644142905b069e1ac415087e1208a203461341dd8c060fec08383e904f60ccc2ef83a708e212541658fed03ba0b640df872b1cfa3f042c882c703b60f3461e472b874e177c1f4810704f6180c1fd8333059607740df8471092611840b68039130216440ed83cd27490986022826083bb0fec238849505b23fb46e38dc51d720a840ee82c703b60d3c1e48c3c84f7177c6ee82f904f50fa608383e9050b00cc02383eb05090fa61fd85df074e180c6f08ddd083611c417c8333092612547b78f6d0e623d54a2284612b2e16a422a84bf258e4f247ba433b87d22acc3354107820e1cac1fd8471092a124c19d85df1c46387cba78ffc8dff07c4983433ba29e1fb48bc96f90bbe4074083872b229e1fb48bc802f072615541fd80870c0619c49c38bd703e1)))) (q (q (ReplayFast.packedGroup 6 0x8163398fe707ee11c424180530826586c32a85310776018cade84fb2e06306a0d5c155005a022c3f791570fda482c3f8881107ee180c0d59059050a3f9c9528721040a18ca142c6030e960a720d5c15503565dc41fb860317fa18cc390929100c508e6016808b0fe248fc0328fed04720d7c142867320450a161fb860303e218dc2aa9752847301947f6802d01161fbc8ab8fa3047219cc7f387290e4508e60328fa303563fb4016808b0fde455c301828520b2195c11c8fe6850b5dc41fb860317fa0eb213cc05b014a586c0fe81dd07ee11641c281db00ca0d3c13c8e1f07da11cc3398c671fce149c142447387ee116480d43ed8c06104cbb883f7054e11c431987510e964ec494985a3190509e61fb847100ca016c7f68159018609e447b438580ca016c052834f20b66104b0d429da6ae18ca13cc14114c9077605281dc8473238416381f1231e30820eec06500b60d3c0ed80c3079e2a12052c0a500ca3cca052c06500b63b2c0328031203a01940ee86750826083ca49916506a205d49a685a300a654e40e28339014a11f484641dd8cea104c107949322ca0d449a685a300a654e40ee80a5838a445c2aa80a483bb083c8b2847903060fdc7d840a58cea02940f581dc814b180c33a8d7b1c3e3fb4bbf8ffd07ee4f0c07293890c661d0c11c93b102e62df2018c06500b60e1402d803100ca09e4052834f07da3c12052cf050ac62fd475c8ba9053a3fb2018d4b700b6019413c847320b6453c3f6917924161fc4408923f069e00c495f8063014a10f408f86730322088486c826706b256447f644739c3e049213cc06500b609e41c2cea72faa3dba13cc27900b601949eb8f0484f30194a5b93b7218902961fd860317ae328413c406580b6003403283851d4a02948a7929b110e10fcab88efc870b029405382f900b60e1403280a508e63a7c75684f322663a8c6db80a7205913ce02d8065070a029475684731d3e07048998ea31d4210fc7558db707f6029c2388495092651142d48eb309df0d64296926688e7016c053812501490e1605280a705f2029402d8065087e0fec2388495092621e4bb880a71e2a4f5cba78ef080cb029405382f9070a003403280a51eca5f547a98dd907f6029c02d86b8870b029405382f9014a5dc405383fb08e21254249974f00ca0e1479743ef879e31821c2c385080e019405280a700b6049437892171e8e101c0148be10aaa16a47c28c912a7e221c4468889087a203491f920b03220884031826706b2047cac88f4e870b019405283fb014e016cbb88471024a10fc24a84931e8a3dec899974f1eb1019605280a705f25eb403280a500b60fbc1fd80a7001a11c421f8495092639d41c2908487df0194052800d24d21fb48bc96f7087e42ea15ec6030ce235ec1fd814507de41e42d44065af5a019213cc3fb0cd901960528279014e0be421f801b00ca445c2aa93272001019621f94b7005241948a780650fe24b7c6be811f247e20442aa843d032216a413390e92b2208841ac8ff084f3016c05381258826180c33a8d7b17ea0fec9a6820f2e1611e423885a322ca524c249840320e60d442bc818902322d92052c05b00de029415e812504f221e4785427984f211cc777847d1dba132e63381fd2c3511f61fb84798cea104c2794473a7ae09e613c8f0b1e1a5c6c7138eee84f3104c786859d19865c6c777877325ba3c4a092c0a510f2029415e806f00b6003431f84cb04f211f40e280a5057a00b4037841300b6180cb0d81fd18ce39449348d792eb204943f887e90fda001c0208043222e411c408914b241615842ab83f7278606440f09475036a120c14f8fa508f211cc21782c888fb07147468e8f20c2453c633960100ca4a7c3f891670082010c3ec82a5065a445c4218557117211f42ca85be84f3016c03780a5057a132c277861b2c3607f493487f1247e09e4290850d0b222d54850461ba1ba2d5484c44ef80b601bc05282bd099609e42778521014a0af4037805b2c3607f49348d7d0fe248fc28685351fce11e40324591b11a45ac831450d805a104c33987730d8a2c142ce8fc9311a418cc27821b20f60d4c3a587cc89df418457b806484f309e4265c4cb296e409433a84130c06083c8b294930a1a4f0c7ff44cb8cea104c26584ef07ee5c6c86e84f3841e11c48b2850d292513beb85909a8997104c33a838d041e5c2c8b2949321ba14445b2427984f2586a261c511077510ceb0d81fd024b00b4092808a857b14bc15e433982aa122c64642bdac02029213cc1fd005a49a4092c1252425029679a80a5090a1494203827900de016cab7888510fa0af4292840709c2014c20980c311ee05d4a9e84530776167437881db0a762a1a15ec0530cea083ca9c833922c90296297805b00de09e405284c30826016c30182bd2e364f0c37881db08650af615e81bf1e550af602d80c311ee014c20982bd150a2a1c1e7853b0b3a141c66142bd80b6104c0ed859d19860af41dd44c38826180c33a820f2e1619ac8b28f7b0a1a14449e18b6487b3114c2794285818614fc54340a58a5e180c037841300b609e40e280a50b66076c14283d908664f0a25ad263084d10ce06188f7150e13fc29d43d99e8237a4b0d42858a5e5d0a052c4130c0619d410780a522ca19ac14285b3079e56ac15ec5111e6d0a169e1850d1e6d) (q (ReplayFast.packedGroup 6 0x13da00dc0310596006a048c4130c0619c42ce9706808706ccab7401b803604e4018401b80b6010c01883ff27c2024422c80530612076cbb884af0036104c0538ec5019200ec5fe8b592b6e1c1c0e184e51d8a0ffc9f0845900a60c2420986030b46496428484fb0cca1b14314822f06ea3b440e081e706c63c4a0f3c2ff1dad070eadb843d1dba3adc0ab852f058e17c491a881f22ae0f54ab240c980b600c4021801b01220ffc9f0845900a60c240ed979b2ee212642578483014e180c06485af0b4e168ca1f86b303c20dd42a183cf2b56142c22f88f722ca0a5c32a82f92526024c13782c301b62ac431795691de6635c0e141e18ce6079a0e6ca89185a31140498b7d05ca0b841748c3918a23224157825a81933bbc2f08f0c812300c4029801b00860ffc9f08413014e016c0f0830903b6024401d82a70d321c5c1f0853b159e03240f7988d039a0dd437b8205186e1ca4b658da0840b3c840e08fe6819314ec56781ef06ea032476b41ef8c0619cc47092ca812300c41ff93e100a60c24bb8841300b613ac1e780572b56391c5af843504560ec425188f722ca1a64048865527a10786018977100a60ffc9f08413014e016c30181ab03ba00ec14e41ab87fe4f8424f84a12ee2104c30192830ce216748ed821329da3f3c66182d503c21c041ff93e103c219cc301862f0e8606aa0eec15f047103261028c4e80d70ffc01c835e803701ac01884130076029cbb8801b17fa1c1c064979b231e0ffc257805b00864f84029830903b6180c27285a324b2142428584fb0cca1b1433788f70c520dd4b8181fd01260774c6b81c506c63fe47f3821d311e099c1b9919883bb0a1453481dd037e2c6a0eec1ef1701006e01883ff27c20324029806b00760a9c38e841307c21c5c02d80430612076c307853b159e077433983752e060cac00d8c3f18fe31f442e8c4e8657635c0e28c3f06c6301463f41dd959e0ffc01d835f08264f8402982a707c21c5c34c984d06125dc4053860303ba333c332863916be0ec4ad5839b06561f1c1ba918b1fce06fc63d432b96c25e52153c413066501ae153805b00620ffc9f080c900a60c2403585af0caa45942858b64814b076c3148627012602941ba8a8b16f22dbc5b881ef05c6158c7f441ef86ea2dbc5b882e31fe501ae1538673008600c41ba803900b60ffc9f080c900a60c240ed84130c0613ac29f806b06be0bbc31d8093024a158cc6b832b003706fcc46801b039a07bc7f3432b86562a2a1afc0530826496c47b842b16be123a195cb7716e21e6481d42a780620ffc9f080c900a60a9c184c4130b3a330c1dd871717790a9e01880390192010c1ff93e1014e016c30182a1095e079c17c82a71e4e5f54c6b42f98c6e46fcbbb42a783b602945be80931511079e01883ff27c2104c02d86030ee61b142d181e70e863f3c36487c709f62d92150c05307fe4f84209860309d60d1418440c98062032401d83ff27c2104c053860300a65dc414ec2a70e0e078401d849f09421274272838b24b243e42448ba2850b2ddc5e781bf1fc109e61ac92668193016c02180c90ce2076c339803107fe4f8424e828500d508e6bb8805308260a7413c406b8a7e0dd411c806b189e380480442858062032433983ff27c2127401482850aaa5cb4b75975d080e4092142c03107fe4f8406486730942104c14282a109925ca2150c05303c20a7624f84a1093a0e2c01c93db14ee50fc675428580620ffc9f080c92ee2016c33880a704f1032601880a7019209ee20986031af60ffc9f0803b054e2d9c7e786d102be06aa064c4130c0635ec01883ff27c2127c25080a700b6032431b977723b61b3c13ccbc1276108e60df81c5209501ae0359008819300c41ff93e1014e180c0f080c90c5e06ac36880708357104c6bd84a10eb64ec447085a30aa622b4334801d0026051c054809a819300c41ff93e10826180c6bd80a700b63f3c06481aa83c3024c0a088f683572f049d886d70daa0d52092cbe1014b06fc032c1c51fc1010e05384cf006101061a89504806300c403282a0806300c4b8d8065014a3d546ed8ddf00b63a9c209859d250607f4029970b024a0eec7a18f6b08a606fc99e844110d2218443596fb247e452c3f385690ab2078c0f083db0c0206fcae4821b00c6001c0208043054a0cac2179124814b00c494181fd2e36019402d970b024a00b4381808b0fe21fb491f917924ae02920c5c7870a7102960529056824b1674209805305f210fc0c540c98826180c3388d7b0ae615b431893b127c1029699e90448063019406480a500623d546f08ddd07f616e2064c0a50192049470f9771205904960188065014a397472f80c907f6016c238843f09260f3caef95ab25ea43e4138844d2b21032605280c907f611c424984952ee2387cba740c980ca3fb401680a517ea00c402d8eed212239747d881c5024a4114c5387f1247e0d7c37f9096814b00c403281ab1eaa0fdc2388053014a016c20980c32a2a23dc064865504f5032602d80a503b601941a780c8840b31fc3c68c8083bb0fdc3b386328357016c03280a503563b6c2658f0483570e140d58065014a415c02d84ca835709e41c281dd00b602940ed8065069e08e4212802d01161fb490587f110220fdc23884831f4605540d586731fce081482c85272b7a10f40c985552d31) (ReplayFast.packedGroup 6 0xb9e1738aea86673b8c8e48db8862f01c41fb8787001a07ac536852d062e150421243178f0e14fc296833286132b8c8eb85790c6903fe0379705207101c6217831700e21e1c00690331fbe03fc1848ff106ea0d640bc8ff1236a080c68f964b1a0503fe18b80711fbe1e1c871853f087e3fc41ba80fe887f0b2c217c071203601c40068f37206660e480043638c4241ca18bc3170fd601c480d8363062e01c40068f37206640040178409173262621b1c31700e200341b1442583d61d54bbb83fb0f0e13540ee8691045d0d8e79b9033200201542048535005e0d8c35b9210862f2d3418b43ad847a338a1cac7870a7e0e168718ce2862f01c40068f372066406c812971f20010c263c3839484bf228c47b407180e200348108765081e097c7ed800d0612408212fc0711ffa1e1c00690210eca097c29583fb001a40840308289082a0bbc72b425f86fa00348109019090a0c5c12f8fda862f1e1c29f90e3001a40843b283171b3e4e4c8e48d2b1b3a0b8c7f6833383d6338a179d7711cf101c6296806f075a01c2177cee30efa1c5c0a24071870a0ccc10b852d0f0e00348038071072a0dd41798ff680e3003429f902b00de10541be83ff080e108c56f955d110e02ec2fb88631daa05145d695cf0aaa10f431982cb00e20bba1f7c0ff1fed0f6623f8144870b0034296806f070a0eb61b98426870b101c29694dd1e790cce3c3800d070a0ccc1f643958a820f621c2c3ad0fd60e5400683851e790cce3b285410a5a1e1c19943ed801a3f921ecc3fb11810eb61ca8787001a14fc1d6800d070a3f921d6c52d0f0e0eb43b28332875b2d3479e4395880e14b490a839486e710540298765080e14b41b94395801a401c1c2c765080e14b40378053082a108c1b9c8850676192c43e81fd0b0e459427c83ba86c707ac01784232422221c0a888632ed20e54312435f8a8237f21a2d7b521490c26101830884bf103c12f433b882a014c296840f0eca2234442864b115221f42c3931507760f6c1ec4333862e367c1a991c90c7a2baa195c7870d550c262ff8309226d0c5e6cf887b1a890c2646b864885ff3fb48a791590cad0be60ed834f1511096e58f825a85db00c4176879b0f2636c2176c0311aa21e3c6a642e9a1c614e401841c383860512173c7830efa09f434c86f885cb106c109862285c35dc4c1e41b3afe206ca15ec3f106750a1e20b86c2850b126c3294095837e0252041c087010500460088284843f1bac10f41a3850e068a096c411025904e63058138854f0034ad04019877a00620d1c29103450a862978abe82f70efc0bd429d8d361a9c3ad428980de402a142c437023611a213dc5292091096ead88b1483bb366c0ee8d9c847359543e4422f9b3e36743c68d4483df2e1c7f640b58fa202d43e441e78dfa1f220f0cac115720b8c57441dd8f12367a0e6caf312122eda0d9d0f12cba463a0d5cce7192e0b9c652413989365f4a098c1812da1049637586a481ff0d646a240a5814a346c69740a5814a0bb41738d1c814b34341718d1481232b3c56f406b95ea2efc23d8bb880b72e5c5c18b848063367c6cd87911a89006e5be8bdd17cd003600d800d201600c41ff860308264f84035843f0926016c338859d1986473c04882bc80b700c416580a500b5032671980fe814b00c401d806b2ee2098c07f405b80620ffc9f0860300d65bb418b801b1fda016c052834f03b63ff4064869f0d5e39fc6fc85810ac60b1c62040c980d600c40b683ff27c2180cb76831700363fb402d80a5069e076c06483cf2ee2104c1ff86032bbe30f439e82e918c903261e78b72814b387c0f0406b80620b2c018806b07fe4f840528053061102961ff93e1093a127c09c809185123272035c05b00d6006c765406b80620b2c092809100d6014c0188db500765dc400d805b069e076c1ff93e108261cbc05284af035612640d986e106ea2a0c0498b70814b00c402983ff27c2104c00d82a70a761c5c1f081ef026101ae00d80911c3e016c1a781db00d606ac3708375079e3122035c01b024a00c439780390122387c1ff93e1062e014c02d80c900d60a841a280a4824b00c41ff93e1093a006c02d8091069e076c02981251b6a09ec339854302631b841ba90e3189d049601c81dd2c42057c09840918062387c267401b80de00c400d843f014e0ffc301841327c2124c0928671012235ec21d85a8824b00c416580310036016c09280a703c2076c768843f0c065bb405381e11d8607041ff93e1062e5dc489981e7039a19cc11784ef1dad08be75e8f1b058e0d641ba8c3a83cf029c07f8ee0824b00c4165803100365dc405380ff00620ffc9f0860300365bb418b805b014e07840ed843f024a079c0e297d504720dd412d9827045e402212dcff9313e380493342399faa3f9c7d090490a5a0b1c61f8c21039a2a04315822f9c0230ea0f3c12500620ffc9f0860300365bb418b805b014e07840ed8fe1037e0dd47f9903b03be0d6461d41258062006c02d80a703c2076c3398125038a0fba092d0030b521554053812503c30ffc9f08413087e180c33a81ed186235ec983873d0b465c1a0e1c71d05a906ce01d94450e0d06aebb8803107fe4f8424c84af0826180c339877303c21994a2285a309c904e61ff93e100a606ac18440c980a600c41ff93e10826016c301803903ba))) (q (ReplayFast.packedGroup 6 0x11f40378ec7037e5a6c13b87f72006401c0fe847088fb1d3416e840707fa1294c25852108462224905888d247e221c8a0880d240e3b1c01481bf2ba6467c11080632a8e06442b282a50e0a59da23cc1fb102e0c5a239cce301262b7a238c41b00a616748b283bb0cce0d44a4c44379476559a21ad7711cb510c60fd944f062f06f42ae80910466101c29494dd1e5d0a8e205860c83f702441518091062e3ffc1198485037a1494203956f03f6221a1efc53b18f50d5e20997da862f4c140de42e7879235aa102c435086e05320dec0910aba3ff2048c091062d039e01397248123024411982e701ce50ec1df815d2f09039e073803b040a039c0de809105ce08cc2948e831da6014c20a97710076109c444920b06ae018c08f816d264e112cc5980f723222d4436b86b30a8e0eea0dec0e705fe024411982e70a7614a40ed835718f5039e073943b01ce4a3c04880c307bd0576292902881cf0574073951d05ce024411988791eee3e1c292840481cf039c0aec15d03790f7e0ed8a8906af06fc0e08f1c82bb0b9c294823281230574048857701220b9c0ae853b159e02ec56f415d82ba0c5e03782e682bb024401d815d040b0ef4883856f07dd05761ef809104660b9c294840702ba07cc9138ce3099a5abcadb415d84660b9c04883df0a52101c211888722821054bb88431014e0fe40b8815d040a574c3a685552b6e0c5c25f913701290c5e51d84db09060d5a0aec23305ce02441ef8529080e108c446923f03b608740fe815d22ca0c5c585443184660b9c04883df0a52076c20381bf08462234444923f2416018c0aeca89094a021c616821d0442024c0f9832d054a2df416e835d10b220040ae43df81220b9c11982ff03b62b3c29d8a3b18f61404c46409185ce024403741fba8d214ec51d409181220efc01b81fb01cd024617382330a52030c04884070b1d06c609981b0876356acc0f916486ef121451d835685cf0b9c80f434f83b629f217cd28b049503ee91196c301f509160ac82f881cf0efc02680372c4a0f7c1da8b412446039c1228431087e579a122d0f904890be6af6830e85cf08cc1bb82e705f20ec41a7844b22ea56dc01d8053082a407476581c703b631b4616809308e10d3e29d90190a460d3a238cb51077631d499b846d190d0d3e0ed834f18f50ec61e695bb2d160ec46ae446994e24a9a17cc2e705f208ca1d9c55f2b010be605d91750a760ecc56f42e786ee0b9c06182f888b3051432e83ba8767148c80c42e785ce112c1d9443f8d3a5c521d9c2e706ee0ecc7b783f5006e0e7c0e081f509be2a7a212d4fd27b10ece17380370766566a1d8c455051107be18e81ee86ef0ec417f837687df0ef485e437786ee08cc765826184c20a220dec0c303790ec61d8837704663ccc94780c3077a3b2cafa92690fd2408480c85f912565a2207ec11f01f90ece8a787f10aaa5e621d8c23306ee3b2c7998b9f05110dde57291f705cf406411985230a760dda119c2331fbd0a76a1f83b0846740c4119855d200108ce80d823305ce0a721d6d1072b76391c2a3935e85cf0b9cb4d8ece862f5694b1c429d853a40ba119d0310466406c14e8317047f491481742338466406c14e823f075a062e1df8037003e10540c58e46875b177cbda90be847f01bc209804d077e0edc2d18587205e00dc1c681c10abe08fc2de88912bd10d668ca95e6868b113422283b286671024b1943178aba3d62048c53b01210a762ae829d20010c4601983c1017623ba14ed01b053a0c2603782ff882a0ef402983b70b3200ec85e42e7aa9e01ba14ec29d1fbd0b7e061982c853b40c480d829d0aba3d642ef908505be030c778951530e649a216fc5df210a54741a2429da0360a7406182df00de0ef4c1642df96aa01ba14ed01b006e01bc1e181fa8467030c0fa8a9e831757ec1d840eb80e2062c9e2878721c600343c3807103160cccb89829d046600343c3807103160ccc9ee80eb20be432478382df05ce4744b8284611b1a42ca173c78706220bb40df9135057e31ea16fc57507ee0b7c31b429d8f0e438c038818b1b7200343c3833301d65c4c2fb800d053a4322119c23300e24f140c542338f0e438c075818b00e200343c383332e260034864823326f20b7e2fb829d801a4f7478388752e0a42ca119c1ed001a43247b981eb05fd062e075818b0eca14ac00682e68317003481040ff8eca14ac17340eb80e203fc0c580ea81ff14b403880eb27ba03fc56f80c32e8201ba00cc01911021054abe40eb8342003429682e70eca1e1c07591c901fe08cc1ba83ef1fc908ce3c387510dee0bb41888ce281d701c4119800d0f0e0ccc07f85410aea18d49ee852d0f0e2b7c11780eb06e908ce29680710f0e003411985410f0e367417383590f1210fc6cd42338a5a1e1c00685390f0e367417383590f1245cc6cd40ff8a5a01c43c3800d04660ccc2a08d9f0eca16cc07f42338a5a1e1c00682330eca15041734233862e1e1c0068309239215042968adf04660a743a787870ded08ce2968adf014e1e1c119829d875a0bb2119c29d23a21b948d686c704661acc68c8d450e2634ac16f8ff686130034038852d0f0e15043c382e706b21d8c0ee82bb084a0c2221fc4fd15c615e4ba8418ba78a062a173c7871b3e21ec8e482e686b31e1c1ac44258f0e2b7c11e8359845e) (q (ReplayFast.packedGroup 6 0x14c70f97711c5e09b41b38415275e57cc204824704933cec01395590871091e25283f703d617645c4812d05b610f4241831d02a25d2a081c06f056a17e4252853b159e102431f824f2bba221c446888511124a6c454887d2416191416b81750152050c02a848b2f92532c21b8b2d000a27046e78f370492091c1b982b113ee264402e810318990b5e11a9165044e338a15ace1f00de102431f84a5159e08ec20f8887253649a479d423b807a105402983f72e0a348415a82d70387070c0c4828b16be008c911823b07750b5e20a80532ee208d48b2820916be008c0689223313a33741dd42b583d65dc40b08143231208d4a2394ec8567070c215424f882a014c9d788f7007a5fa4011814308560464159414382c20ad200dc01b0bf2102431f84a5049e554c44388852536050c0a88fc7056b05fc20a805325c609ac23582b3ab560eec1de8584828705d42529329265e10a402a86170285093e20488f7046a45940fe82272aa6223445498230b0e391c1de84090c7e1294159815129fe221c94d9329049e3cb2159c1471f8e2e4a11dc5ab095261349e1406b882a014c31f8acf0a7629ac0548b9b03860624145835117b2190c0358bd083870a4408c83bb00d716ac254836e80b70b5438d81c28037014cbb884a5007a0e740b98fc700360ef46ff8e472b563fd42d0823b08be116c03582d30456140c2889425287e008c15980e103f22e1c02d836d0eb90ace1cf83a307ca17142e193190e3e22fc3ae406b9fea391c02988f722ca082c118822719aa463c5c382b3056a50fc01180e100d508ee5678bba803712941ce8fc702e600f4029863f05ae006c0ba823b004603141cb8f3b23ea01521cbc4a51f8e1054bb88409171204b421e8483112908ee01e841500a600742c295fb077608ac9f38397028a154411d801d030a04a4999423b84fe0632096c3f70bb22e2411d94e2803700f420a80532ee223dc11a9165045a07f4104820b0462089c8c7812d0046034425b8ff5170e59542778be322de006a277cf8131e63f4225bc3f7171201b4bfa412d807a00742c295fb077604b422d8297225a113c1cb839b27a23fd40c68b870d4e15449589655028a2e5400d84fb0a122ec495690ee85af12947e38173007a105402984090c7e2b3c29d82d714d625740119223083e0eec443929b265212dc05497e917360a2c1a885ab09522f64c2693c30c8255747be44b7846a2f4a235c03d16a2111c231439d807a18fc252839d02a2051c6ff98ad1e75051e97180cf00a609ac01e84150b0a57ec1dd8b51072e111c231828d02fe11ac0a3439d80a609ac1ce805304d612dc19cc18306724594353946e896f014c1358409019e1294567841f110e4a6c994863f082a10242528acf083e221c44e80532ee2137c79d83f709d610f42278447096e4f4c2f444eb807a5a64c35948d2f1203e226fc28104fe4efa267c41500a6545447b820902fe4efa1cec3bd287e391a16bc4a5159e00f420a80530b0a0eec20f8b51110e10f494d95f926523cda0ebd2e10c21073e223941481cf0c3416b806f01ce073c79e8489077a5a6c81c41cf81ce009c29781d72066073c7fb95f30739039e07384ce8913391c02983f9007602f4add809b287e1222267cf3d085a40f2073ce1f004e1054bb8903d07ee14bc01e80e72066176419c843900aa1fcc0aa9235087a2dea19cc18311aa57cca15916485af0c3416b806f0672014cb5984bf96aa0f4eb4d8f388673009c107916516aa039c19c839da80210e219cc183047d0b5e006806f00a65acc79d820f00de49a4b98916502ea2d5416b800d00aa0ce40e2903685af4594006818320610ac620385252a79083639682b083630fe41f082d7232656da099c13308260ef41ce81b0826719e420b83bd167616741ce845f08b604cc33291cf0eee43dc98c85ee836319e41de820d0361073e12283d32425010e1fc8e3720724d4c223843d089e073c021902e87af122c1b2c5ff2fda452c1eb883e861b133c204830d097e02f402a96091fd22b5c1b244bf897e02f4204806f200a014ca8a81ed0bfe621c0fe9001090a244c9a244bf817a0184b0484bf240e4504bec96a720d5133e267830c899b02f426644cf817a401c266d60500dd0c361868f2e898719e42ce84c30ccd12fe44394c4861b3b1c186840916c50c36186800d200d0c368039005229e4a6c443830d201212fc264d245200512fe107806f0b3a172cab7900088d3011c289846900f512ee3c386770861128e20c804707fe02eca30915d24e6085494e915b034e038a250c49d1ab112660fe8587054d125620687d689274aac9cc448981be008a23ec159011a1fc43f7922922ae11f223fc72d0a5e0ac223ec1592ffa229c25d44258382109223cc02308e31ab40c6441d8bbe420a1f7c68d001a1a2a1bbc1c129850ac6158880b07b6583420e43178a5e358a119c28b272107ee0488fe30466024418b843103f63f6c01d806f00a60fbc1bb8fe087df14a4203806f2a9e107c44687d9082a014c761803b02da112c9938b510aaa0eec2c38f6286ef0ef4883949b07dd07ee048823303f614ec033840706ee3f721eec529080e0f72218c0910aba3f5a1dcc3dd20950c5e0488f2b046621e40fdc0911fb506f637483b8812302442ae90050aba07ec048823308620c5c0de84792012) (ReplayFast.packedGroup 6 0xec22f83af01e608ac5788511263e517c30498830d9250c436b81af0152199c1f787cb319200740b580f082272c247f1872d03ae109a079c0a108be0194bb88e1f22ca50a40a183f9095e5ac447b81cf00762c245aa800d075a0ebc078816b04da0074c6496610e4203ccadb85550d9e517c2418427110e227490384b90c320782079c721039e10f4227945f0906045a00ec0f301ee00741cd844f29c64aec2a940f1961200340d48fd4814b00ec07880dd002a56da050c4a50a76050c01d83f9161201945aa800d082a014cbb88e1f014206ecbf19259077606b48b280a502d62d7c011848f2fd2044cc7895a503a60c8434180f683a709c4070857d2b6d02962528fd505a600ec1fc8b5f03e6008c247922701ba63c40d880a4835b0fe400686550cc207ec3c39703035906ee050803b07f2014c9118023037608ac08c931f03121824145818c8377014c01d922300460fe420a916504222d7a050c05304d6074c1fc803b02be02842358b5101f60a0408c844f04e65e0a0d7c3f918de555c0f9414380ca105402980c32a2a23dc0ba8143310e5f7c252888725363cac041932882872c24252853b2fbe221443e814308a6536a0a1c2b11fbd04ee36792ce82133d2c1b98f4480cb01941de8e470b421664ad5841500a6387c584970502120fe401d91072b7617142e1821f07c20bfc24d8145287e1c6c38a802301be038405081f3064204ecbfb91648277387c0c397112c460da40ee8fe682130194b8283bd1c8e161cad580c32a2a23dc0fe811902762c24084413b88d65f7c0a88887111a4a6c45493291e96608c7a4406582861a1c0d7813b161206ec7ea816b03b6109c4438885240e08340f085fd00ca445483440659612109c442821500ca2662106c68712ca2df410682159fc65f2402a420d838a41a20f0c6bb1f51070e47b9515082a014c27f8af108b106ee58481a9884e221c44e81a91fc5050e0d7813b02862c2420a9771094a387c1658b89025a3f5421e848325d2055e0ab8054835f050c584841500a6030c47b81cf035e1a1c56f8af1034d06be47b841500a65dc42528e1f025a08ac0d3d82b0775050e2528067082a14ec0a183f9034e1a1c0fd878705de06b48b9966b045d06b60fd87870a760ba40ee83752bc20c4c91341a7894a04ec0a18e1f00760fe420a805301cf06b4073806b27860a2c0d3984d2a6106b620a8053038645920d3d22316be008a0a1c4a50a76019c09d80c302862b6c0b98a6a8277014c09d98872d62030a09dc415094a019c09d83f9034e1a1c0fd878705de07ec3c3853f0f0e00ec1fc815f2e0602840ee95e105d1069e0a3813a80d7516420a80532ee2085413f81ad00d5051e01d871902be051a0a1c0c3049d04ee029841501864ebcb0d805304d6069c10a40e7807a181432e83bb244601b6a37802280d70eec9118486806319dc0fd400980de002418680530062152c1fc803b017a10b4b5981e901360c2c0a8852f0042083479184090275008624483bd07f200ec05e809b11ee014cb59802080630c34004803100d63a7429782f080d7014c1079109030605fc0ba800d082a09ac035806d02c2031ea1f846b077501b6252806d07b63b9c24292551e2d01b6bee8ec5048a3b4a035c26b2fba3aac2038423110a21f412b82b080630c3400480311c3e3b5403584a5018e14bc74e91e100aa122cbb88415081201b40738ebf0376108a036c1cf094a04b40f58b8900da120cb94843d0e4206ba063c06b094a08ec74e84a523c25db4bee80e71da501ae035852f094a3f1c20a9771018e3ac47608eeb091609147918b89087a56f2063c52f094a3f1c20a97710812031c0f0813a818f1024252812d1712120c973406b9daa5db4bee84a51f8e05cc03580c71d8a3a741208ece818f1024bb6822280d7102425283f72e0a14ec005895d00d6107c11a9165110e089c5e340319c3e0c3400480c7082a014c252803d02c20b4413595f32fba50fc72383bb077a11ac29d814301f62d441468235045a5a0417b965507361e146418031272a3c82063ced500a609ac19c80c71d8a3a7476781590483579400297c2818f1294769805304d6033c20a97712e0a16140a383bb04725cf4063817f08c6111c27540c787ee1054bb8823522ca082c113805b018e511cbbe4239ae0a105402984de84473fd41b28ebe83c33b14125805483771b7444341a98d7a015209dcff507ae3afa081c1eb0e961a0411c832681cf1024ab380052421006e29795dd25ca1af2004c30d094a039c31f806f00a61054004854b07f200ec05e8489085a07a4a8a88f701360ef41148223044a29cc0d8801b00430b3409e84cf0045006e00d81e112562a24c0d81c51f5d006e0f08ff4801723dc20a80530565002618680e700de387c00d810300de06a429795f300aa122c2fc802108121294aee9567110e223444480050706002400583812536481c3fc88a92416532c3228dcf00ba017c1548121048e05d409d82410a0656ac1de8f390ab606ec1644241aace10dc12089ac848f577444688a92ace17e4204823522ca25e421b81fd0462150c324864713fe1e1c19e8c4a835314bc03781032be6387c20a97710812092425281eb171204b421e848328e65ca439081a929fd0086af9824700aa122c29788f72bba559c44689231152140c01042478a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x89c1fd838d085e5dbc11a888704564c92113cdeb2075077e006868103bd088e1c6867f085e088c7139034844719fc00681df83be102410ac4072065077e1218521242907760a1800d19da00ac1be8f371e7a14a42ff841f110e2214431974907960e420a1c06f071a5dc40d682150cfe57040a1977107f610642488145001a5ccc36c941522321884ba8817d0a42458490a840903b9050ebb883fb083212440a28f2d001a3cf436c81df296a2bb471f8f3e828300240a081431e7640c420380a12429083619d8c90828748e40158f370ace5cd20a0c00b001201bc10681411e7652dcac28d7d206e4a6c21e8143110e40f4bb797b3207d0506037838d247205040a185af1aca3ce2106d73300aa01bc1068ff51e76610c09993f3207a050c81b420d80de48e41e98143028348e46f18f3c813f438400690de8017002c266820d0016002470f8b4d013e00ac113814083db02f4a8a8209082a014cbb88039044a08e4b9e41418446550a04fc5df017a08fc05e95150412105402993af11ee089c2ef8753071a09140bf92f720520ffc0f6809f0282051411d84a90b5d08ee11d836d21c614fc54d4245817a090601c8224844f01bc05e82271f8a02f4029988700562b5c6a982a0847f2b5c85b423b8cfe5382113c0bd15ae40a2106c00b099a0024005820d0bbe02f41c68e1f1bc60bcc113806f00a61054a8a973d041208e6029803902be033c89684d30631089e01c806f044b014c20a88f708560464263848e841b002c05e8009044a3f1405e82270056083445542279bc600ac15081571fed089600580bd00123f141c68de30ba108360a882a083c300e4b5a400b8012002c1069239044a0784006802b2e5640c20f0c06f0012002c106800d03c2083c91c838d22ca060cc4a85f527c5089691c800d20510836004800b041a3cd4015972b1e6d08360378f3503c2083c8b2838d0b5e003420083cf2b56140c285931f0c9a0c5a0f0c06f0287106c107805309864592005c00900165ce40a141dd80aa62947fb41bb80564ddc21c4113a4865612005c0091e6a2e7479e40098012002c76140098012002c7eb40098016044c0dd800900de2d5400683ad2ee2014c20d8e1f03ba078447c80cd82e200ec1fc844b264e4fbc5a884a7087e5f8c92c874130d61b4cbe88a770dae0334ac895a531922f220f0c00d102d07765aa800d2ee2387c0e1c4910a8a4b4430495b728625f420ddc113001600242ef81bb20aa177c7258fb90192414a0ddc1bb2ee203247f141bb9f723f92004c00b00123f7200cd7710186006207ac3bd05bd002e07a800b1d8d06c675190ad1ded06b62d783cf044e56aa09ec2152b8103d607a806e826706ec94a40f581ea002400594df1d9903d600580f51d3a00347698e1f026649147684019803210541fa84912a3653240ee40f59c3e002c0048ecd01ea04f41068ed2827b112c2088ed32ee22e2207ace9d01ea4c9c2aa928f035a054468b864f080e3c6207ac4910822183c993928f1f7902962948f0a801701bc005960f0279002e09e8009017a002c05291750839029605e9175017a152c0f488130bbe42e483a8fb7064a5fb2005c13d0012002ca6f80bd014a2b5c84e40a5a13e02f4a8a81fd2aa253fa005c0bd22ea12241de80bd230e54542a5822911ee1a3c11281e9004210b41fc8209082a014c0d8800b039e02940e1847315722ba46498ac1155a2f1407a413d80de044c09e800d200a07840898027047220dc8004239827a0784089820f22ca106c02984c30991049636b857c822701bc004813d03c2044c0068b55206e04948144113827a2d5470f800903c2044c55b8407047d044ebb8841b04721244a0d85f70226009c045927725361c8444392852599044e089842084732d54119d245204d078609e8f2f03c201ba117c44b07ea125c0b18c012815078625f800d1e7504f609e81e0844f0fec20a8491028a181432e91650db2075a0f0c1e1200d085620a80530876116ca2195aa83c358ac79741bba23a5fb209ec06f0012387c09e81bb03c208541068226845b0a44bd74227804e5de20d6c41500a600f4225932716a206b41dd916f22c906b601e844b16a24fa40d683ba8447102487542159c3e3cec0f0820daee21054029803d08964c9c81685790ae2100c0688023047213aa0f0d28f2ee21054248951b03c2105483741e1a9922e220ebc49103ad077630284912ee21054029951511ee19741dd81d788b6140c20181d38e9e13520ddc13d251e0f4cb1581ba837b515c99341bba48a40e20d7c49107ea140c26a9431264d06b699382332fd106a644392072229050eb15902a827b40acb158f34824b0714b419116822f5c148724113910e4a6c903932902a20fd4225932726d61372079c6eb037903c626e8d57024a4bd2050c5292061019629490de803b014c20a88f72a2a55549d7817f027a15aa004c0091d8601bc00e80091fad0076004814307f2019405084af2f3600ec5aa800d082a014cbb88e1f039e5ac41d6801d24b20eec27294e30d66155499b94310dae03cc0c281af01e205ac16d8321319203da078c00d01e103ce029841507764964bf1979b001a5dc42528e1f22ca1954330818d0a32008c2a180cd0f920a5c1b480f19faa3f8c2fe8112803b01945aa8e1f2ee2050c1fc80a1095e073c00683ad2d62) (q (ReplayFast.packedGroup 6 0x40dc08b802b0a7622344448c7b247e482c1f780630f0e08741108c29065a0a940f982dd1c7238f4814903106ba3824c5840e78032002c004821700d201ac03882ff037e076c343802b07bd01c6035806909c20fe400c8053082a002c004821700e218fc42f81bf03b6039c1f787870ee6045c4468889247e482c031821d044207f419691652fd6051c28184ff077619340a24147854a30a464081f30ed60b748ff4117afbe40a2073c00b001201a400c806b00e2014c42f821703b606fc1d6801b00a6217c81b83f9095e1054bb880a701ce459408b8c7b084e140c44683bb24b21f642c394fb09c9045e2908535207e1dcc71d866707e20ebc9b840e780a610540fe80a901fa039c29084b481fb53dc1f940e78a32146c1d7934280e309dc81e406b8032014c034800b0012085c061951500d6217c038409f83f61e1c29c82e92a0a2baa038c21703ea06fc1a7406b83fa014c20a8217275e60b494e83bd0d0e01c454481c700d501c67c3916921d901aeb158f80803301a4053801900d601c4bb880c880e3002c0048217001a5d0401d83f700a610540a380e680d7006403480a70016002410b800d00a610540619515275e00f40354019803201a40069771001600240388277019240aa038c06900325d040058009042e076c0df803b001a029c252813d2fbe2234444923f0fb2482c031811f044208741a981fd22ca40e40c28187082a0fdc2ec80532ee204b45c494e30a160eec2c3943f0b4a16fc01182970dda0384161403f838e374200cc00b0012085cb0d81fd001a01a40538019027a00fc7bc8c67022d00fe0058009042e586c0fe803f2fbd00660058009042e0062034c00b200a0034032c00b001209dc803403f905a2232015c52f00c9006e10b81bf2d59002e04f803f003658242ef800b00e200ac034409f842e00ac2ae400b80562a74005402b80de00340158ed5013e0b2cbda801a813f00340158ed52f6a01c2015c06f035a027c09e815f001606ec0b3802b001a05b4bb0972f084e10f44438889101a482c07e4167813e5dc40af80a702cd06ee053815f013e06ec09e800d042a057c04f8039014e00341c681dc83775dc40b3c1670a89027e04f813d001a3d440af800b042e06fc5f085550ac63e0c0f88cb51f1214d413c40fd837e03f4031415f82be06b609e809f001a0b2c79e415f801a04f4815813d001a5adc2039033001a00ac04f8f3d04463fda04fc06f001649a494d88871afa10f409e8053082a027c1fd8087042e00340619515084e14840af87550db647aca2c84910855057eb9d840725ba00ac00690332a2a07f40299659310e3fe4c278fd2827b5ed4005409f827a057c3079269013e35f20afc053010e002c10b800d0186621c09e81bb2055027e94d88872ae2110404f413d805658a2038c01b007e002c0048071027a3a741068e9d0eaa07ac76784070c3a221c655413d80e2002c004813d02be3aa475597dd03ad057e004800b041a04f674e802f001a3b34c108ed480e3006c01f800b0012387c0388227071a5dc409e81ac80e3002c004801b00e2057caf98e9d005e47841504071abe601c48f08e9c80e300340388ecd0a5e078402a41418cf24af2052c52f0149006e00d81df02f205020efc00b0012077c74e8e271d9d077e0a097330035050601f801b29be077a034cea524723bfa00dc03f0016002470f801b028201a42ef81ed1df501a60a0803f099a050400d803f0016002405e806883db0e3405e8053310e07b2034ced500de014cc4380691d9d050600581411d99075e20381d68283002c762800900163a740178140803700fc00581df0036177c77d8ebb1dca0b1c05e88f72a2a0b4c55c82291521006e0ef800b007e02f41858ad7099a3b4c76a801b00a9077e004800b03be0034113ce9d041b48e476941e186fa102420f85c1110d077e74e8ed51d8a5ba402a41d7890a5b04757415f9d5248e478740719d6200bc1508f10807f3b0c005c00b00121574037800b001a077c004838d02be3f9c038868b0b3600fc0eb802b02b254fc21e803928b5077e0eb800b001a057c0ac803f00120e3470f803900de07760ee867d1ae107760b6874907f600ac1c69771082a059c0a293a10aaa41e41c991791112107c29084d9068a151c2d741d780de002c0af80090186075ca8a81fd001a05647f381dd1e965d8490a41dd841a3f7a0ebd51500a61054bb8815f001a00fc0058e1f0e92075ca2c842a83af0fec24b816307b239ca0afc03f02be151400585df1c3e075c725816683af00fc0af85451c3e5dc40b3c16d0a6653920afc00b018600fc0068e1f00de12441fd8419028a1814bb888f700a660ac36c81d7077500fe00580090aba002c7ee8009001607741138067005600340ac841f110e218c1c8843d1112482c44283ff0bbe00e416581df04b2057c067835503c25884896803f291e468418c869d287e43e41dd816683bf00340ac841f110e221411c81df1f4d08e6006815906fa527c2ff8fe4844f0774005800905963f540158223ad62055c15041df9b7e3eaa0eec00b075600220cdc4070335059e82a8dbf20a10566204840720cd05060ac82a08017002ca6f814082870ff424b816728ba1a5c26d41418016002470f814100de050c006802b03ba077c41b903283bf050c0ee822303be0e342a083cf2b56) (ReplayFast.packedGroup 6 0x1401584091fc900ae0048025000a00ac7ee85f900120efc7238587004a553c0268b092bba221c446929b1152191c0fe85cd1e56020c046402b801200940028fe4801700241df8e47003e013434385cf0b860d6468040058012553c002800b081233b4015976a80175ed40028009077e553c005902b2f6a00aebe090328017391c2c3800b1ef20f9c00dd5092bb9002e7238587286e108c44688a9169e108c442887d110e45047bf922f076100160028009077e01342088b41071a006c45d92fb00165a3a00dc00508120f5400483bf009a10441da80a701e6006c015845f0822453ca5487f121ca452c91581fd295e061c46e402b8812002401b847d06523fda00dc0050812002400c8f3c800b0014bda852f205500162fe8009003210445a08587009a108c443888d2536481c8a088a90c2a2d3c79e9213025e0234915800503fa21042e684ab1f9500661df804d08222d0488395bb001743fc680946701b50026005800900363b1a004c01b0bbe3b2400c800b0012010c043821708650066290802b16aa5dc4029841b0086021c0058009042e006430780c3014e01c404a951511ee1244968941b07ea03f430481af0a2900ae01580a08087010c2ef801b1d91010e0358063008601c600d85291d9d010e0388043084d01c600d80a500e1018e035800b0012085c00c80632c3607f40554063aee2014c00c860f1b6a024c04892d12b6e15540318521193d018ebb880531b6a4b44adb849107f2105496684d70d9e05c40314091812602542138887111a481c91f87d90b6600640058009042e157c0e080910b7a08742fb8498812b006c19840938032024c2a285b50129028600d8ed4812b006ca7f8ed48127006c0498f110016002400c94ff111a22a444392070812448c1018b4f0b6e58fa049c52f00e3109c03888868123445400c4071a40e03a400c406b80d60ef400d8ed080d7006c00c860f00d62d541d68eac80d7391c2c3801b0016002403580711d6233b42c6407180760bfc690406b8036002c004821700d603d4756406b80363b44ad580531b6a441c01d949b2b76087c1fc84150936051438d871507c2116c723801b0032002c00482170c1e4a3c2d085c30b8a50fcb0380e101be489c0f983212fee459457887c72eca358a034c32b03f501961fa8463045603b200dc06b00d2002c00485df0032085c00d8065210e0f240e390870c1e076c2f240658016002400c81bf005201942aa94c080cb0fe400d8069262d018e20984912daa4b3422d837b17e5006e00d969b0031006e005801b00d2400a021c887240e56d400c401b8036002c0048019037e00a402180531b6a0fe4bb884130fee53040fe855522ca56dc22484430c5a517c11592588087006403480531b6a006c31f806300ca409c396847f0086055a032c0691fe5018e0058009037e0fe401d82dd00520064005800900d2409c71a8e310a5e5f7c3fb820124ce221c444880d0bba482c0c880632b920a7cb63401b80de019400d80191f72006430780690016002410b868703b6006c81c83b30af607ecbaf80908037006430780690016002410b868700360f3c10b81db305d006e00c860f00d2002c00482170d0e076c0df801b0a762b3c63d401b8016002400d82772055006e00c860f00d2002c00482170d0e006c0df81db07f200ec616809316fa01c41ea8409207206a4bef407180520064005800900a61084b1f8887111a22240fe880d0bba48fc90585cd0442018c0ab832d054a0d740c9819110b61594b34406980d601bc0058009042e006430780710142025425d805306ae01a40058009042e40048048029037e14a4ab89267110e380440681710322099c01c80fa80d3002c00482170032183c04a8071014218fc0348887240e01c40058009042e006430784bb1ffe602c80440a180ca0256184807180d60064005800900de01c4050813d012a014c1ab845b014e06fc3fb81fd22ca2bc42d840a1814201c40058009037e00a400c806f00a60d5c22d90b12f36167431f84110fee53040fe91650b9a2bc4288866f0cce182c2f385e305b634e463e8c3f24ce31e464087090f22063c48240a180e201bc029800b001202540df80c9298a028444682690b9903260058ffe81435314442800b0012006469c850500aa122c59640958016401a038c06f014e5dc402984110016002400c82170c1e00ec1fc83bd073e0e840e783b70aaa15bc98c85a109360f840c68145004617dc38d80e101be489c0f98613064223341a9882e80d701bc00580090032085c0df961b03fa1fda034c0690976438c2134069a13e55bc8524019803201ba015c00b2f6a002200cc02b00323b4a015c02b003201a4bb880c9001a3b54ba0800b001201ac297840480d7085c03540698032002c763402b8016002400c802b1d5e3bd402982172f6a3c8c42f84cb1e3900ae006802b0016002410b961b03fa01a400580092c063ab40e0963e80d762346e8402bae0a00aa034c00b00121024758809522d500ae006800b0361006600c806900d600ac029807110be1054bb8800b0012029c10b88f9075a028406688168143029c0e1407180d200ac00c8071014202460058009042e4a3c0df81db0d0e02440d08c7a80e301ac015854500d200ac00c928f037900ae00c800b001201c40298069042e039c42f81bf03b6))) (q (ReplayFast.packedGroup 6 0xc0d480e9197e064c101808302aa0154af981f501fa14ec2078523090a26b4c084083997e4e740c9403f835209dc015402f8012000c0d4803f005e4f7404a80890316020a044d3dd012a059c1fb8e1f035210642ec8b9101071254144402f8596064c074837d005e1104041810700aa57cc07e840f0d11020e22082cb0326148c07e95f30402015201fc2cb032600ac06192690fda482c8bc933d04ad000e0048003035e020c4619161035245240ab40038012000c0c981a9035e022401581af007e00a40df8203226e20648b0880f104e0644175821a81130ffc0d480bb0442588407e8055081e056a01fc1af005600fc144804504c203f4b58805504060b1cace824e807f00ac0d7808901d200acba0803f0129022699e886910ce452c8ab96bd01fa5ac41564003835e06f400181af011a1fc4914808383525f640ab4003801206bc0de8259011a1fc4454817b000606a4074828927ba087c04a400382f606bc0de808d0fe2452c3f4808901be020c1bf800303ca50b405282c511aa03ea0bdc1af037a022412c84152ee200ac8b180e904ce05ec1f442678352000c02a4259835e06f496a4089810e01640618009004e02243f6920b25aa095e07481bf25fa0a24b82951505b20252127c7df2b91092e207932e8007080cb1d8003309d07160df80292911035e06b80a4814f029c2b382c7308900c63c3803081af029c06b872d0389044e393872d022503b62b3855f01d9092634e8dca848f1cb4047924f0fde0f6c8ab830e810b14ac04242458e4a14c454a4243a472055a11fc497028908ee24b81450db205da11cc1c114f901c60e0807080f700d409382bf00f508cea4b851e84532c0c57f846d1601089e225816f2b2262cc13896d4844b157c8a8414987ca182c30494e3074904360a4814f021a0c0a096d7e1025903fe31f80fe838b157c01481c52ca1088e20d84b282070dac0814221a896128a0a9c37f054504de0a9813683db31a40f640eb89c203aa10fc40d2f6105e61658178834709fc0d14215893e571206cc40b01b1083620c8370840305548f641ffa3921df438b84d483df15e4227969883db46b496380f683c32c6458782e31619077e35180e8800b00140f741dd800a1b820ebc0052e89073e002872e83870014c6f41bd800a5dfa0ddc00525e1041600281048363001486b41af800a3fb20d6c0051ee106a600290208343001470e419b800a38820c9c0051e65063e0028e8a82e300147444167800a388a0afc00521a9057600290ce82b3001486d4157800a407a0a3c00520b904f60028e4e825f00147b54117800a431a089c0052195042e0028f6c8213001486940fd800a406a07dc0051e0503d6002909281e7001484640ed800a4242074c0051ff9039e0028e5e81c3001486840df800a3c1a06dc00520b1035e0028fc2819b001481140c9800a4062055c0051f81029e0028fbe814b001475c40a1800a433204ac0052039024e00290d8812300147404083800a3be2038c005215d01be0028f6080d70014827402b800a3b2a00ec0051edd00662088491028900267ed8005803a00ac0048019001a00148159739200d0076004801c805701ac0048019001a0014803802b25ba4102035c083001342b4004400b8bfe080c089400980120094005806f06223cac1e097a31c8d002e00c800d001640e40058071226601aa00ec009004a0064053800d1c8a01bc00e8f3c80d70024012806a8107002400c800d25323cf2038c00b00320034002900680175ed4005406382de625a00ec4a3017600cc1ff8225003a026a005c00b1fc237ac031406b87da0062034c18d004500ae00c800d1c4e596481940198012385c0029005003248e400c8009000a01bc015951d215a401a031c005001200947eb402b800a132200cc0190056018c004406783fa4d1200cc0191c2e002200cc01900d6019c0048217014e00141bc85df00e2101c0418acf0a76108c442887d008e02ec21a806915ba1a1c65c841b274e04fca99848502ea0f1432a961109e9020e2ef80090066085c053800507fa02ec21a96191dd249cc0ff817108d21a1c2188e01158101c6002900080d70064002800b04f600140cd83b880cf00640028f5907ba3d6a00cc00b0032157400280091e5e018e188806e8033002c2ae801900120014801806f08220e3c055402b8016157400ccf2f000b001400c800d00ce00ac03197c12061019e002800d00de105c0048b410b465474a7c802b071a5a8c8a7402b8bbe001403180090016003401580c11ecd00660318009000a00340378019205101362098b41006e01341df829d248d018e03196010a5e0024002800d00de0064031951d0465018e004800500de54742098b410b0e553c031800d0032341479c81c10abe035c2134063801201bcaa7800b1e55010e20d8183075238aa00dd56b30d6042a00cd51d0031001603780092876001200cc3f52c490016037801900120efc01b801b0016006400290311fc640f40ae84048057553c79d401ba7ba348200cc005003640a400d800500320ccc81e40198032006e00483bf009a10441da845b014e03cc1fb85d91991006600480191a0a10445a08587001600147c38f490812006a005c02500110016002860f00120094aa7802b02b2002c033842303f60424004802500ce5372015c009004a) (q (ReplayFast.packedGroup 6 0x565c0128047035e01e4041853708ce032cb6880210af21bf40358353005e02fc313834701ba02c2017c3f5051e4b24acb85710af24bd413e8037073e0f0c37e93b9005d01ae13e803707ea0e7c1e19597010614dc03c8025008e032cb6880210af21bf414581d90e925a3c8d5807100d629c41a080bb017207c4577406b8a6e0314035857e80e300dc1fa839f078601e40418537019609f4acb8025008e5b4401085790dfa0a2c0ec968f0f8a15fc056806b80e201aa065c0830a6e01e40d783f52d1e00dc1cf83c32b2e0a2c8d5827d051e4b240128343069a0d441a480cb0f7202fc010841b2a6619bc2a481f719361b5c36940bf8f72523405f40cb83f61d242bc81e68107033403cc03707ea0e7c1e19597004a011c3c3837503ba0fbc62f85411a7a353404180ee80db00dc1fa839f0786565c012804700da01e43c3837503ba0fbc62f8d3d1a9a0384065854101df57ac03a847b1671032e012878706ea07740658d4c81c300943c3837503ba353469e8083019711dc6a24083804a1e1c1ba85410a0e1064248918b07c21b3c256875880f3033403c80832872062205fc6270f8a326a041c03707ea0e7c1e195970832124429b94b52a3613542a487450af901e606683f52d1e565c03c84190922215429b94b5010602fca8d407987ea5a3c14483f52d1e119c066806d006e0e7c1e195970aaa009402380790012025407e80cb004207ec20d93a70f7e02cc0fb80dd80ea037a03cc03707ea0e7c1e195970aaa00940238009012a03f4065802103f644249d380788197003421281a8818b031422a8d3e818b028407085891a9502b6acb85790ae21d2401b83f5073e0f0c01286270f8a1efc0cf86df015a02c403b80750afe031422a80db03820282062cd41166a11ec69d40ad806e0fd41cf8047015a01d40598d5728de038a056c0c5015a032a062c3f5047e546c0e184c1039901e60fb865917f501b601b83f5073e0f0c012806d00f203141f780dd03061b6c0fd40dd80da01e41fa80c52b2e5a3c9648189083212440a2854901ba615483f818f27721d0206ec06d031212441fa97a8818b1d34b6d8d43031101e603c803707ea0e7c1e186ef012901e61fa8037073e0f0c3c3803718be00941f783f50bf64b240b380c519dd01b601b83f52b2e5a3c02380dd08321244a5781450a9201e4a11806c80f31064248814529de147c29b865f00f21dfa06ec03707ea0e7c1e1968f008e119c06e80ef11a601d4059816f263503beac18c5e81bb0fd4b47846701ba0fd401285410e9a1e1c01b839f07865a3cacb92c9008e0404077816701f6041c0a88d57020602e2083c167004a15043c392c902de40b45da87c503f5040e9d9802104220aaa080c025001103be01b83f5073e01d42a0874d0f0e0b741e1968f2b2e03bcb2a959081df01dc252802501f603bc0808c1308f6303a080c2a5065e5d6c08081a103360a2404a885b0fea065c0dc858b235631ca077c07700ea037c5a48229160e2d0c360832f04322c740778ad881f70a2422a80fc81df189c34386590c7e2cf45a540df81be03bc237846d162d03be588847519a1037e5898cdb08f6332a06ec5410e9a011c059816f1aad032e55d8ac308da2af2062d02d03e902de2fe81948157496c20c820f0cf6172cb0294e9016e48dc2a68253284a07442d640a5801a000a044c56722f651b2041c6a9093601e4349851480f3126c38a814480cf0c7c19180ef01ba008a017d4450ee2198a010c68703f5000e00180c8800f12340a940038006001c01f80bd2a2a07f447b8175169a3f140d78157005e00840ef402f835e01540e782f8800f000c0c9803f000610540298007004a06a40ab92390bf203a401e806704d601e40a892e30a7603f42918485081e50fc01783bb02fe5fba03cc901004a00ac013853b01fa148c242840f16ea06bc0b0895d0925019e0ab923901d2032c02a80670fe21fa4408914b102a446c245803d02ae0094015805302ea04d40628023287e089472383bd0129019e012802b004e10e2003c03f03260094003802a805f097c8b289ad00cd001e00381a9005e05440de92e3035e14ec07e81eb05a2148c242840f0bfe01e4a7a808301d20fdcb82809502060334b81873281070df4b23933c80f3622c11a83e307e203ac19b80cc805f009c03c853b01fa00bc29181eb02c22e3a03cc05303065cdc041402f835e5dc420a8e1f0a7603f42918485081e61a4047837d135a25743f487ef01d2097c64c887d22ae07bc0ba93c309ea4d8c36693d2800f064c01f8025005600bc03c805503d6032c04181750916009c065843925aa1fa43f680e92236482cb828135012a001c8a64083aee2106470f823525aa04b4074407980aa06bc09981a8805f14ec0c98025005600bc01fc28900c206a2017c0cb005e387cbb8841500a600fc47b93af0856068c0ba8281023256ac2878cdd023a438c0d480550bfe01e4997840f01f901e6430889b267a536403c80e8807f009c21c87e9007e05d407e81a900aa17fc125403f804e10e43f8914b03d6105411a916503fa082c118803f2822038201fc02725aa075c29180eb11421c84bbb80e9019a4f0c3e686070f0900be0d781c302e6009c21c87f10fd2452c88d802f02ea04dc02a402f84be45945c781fd0a46613c055400381920024017803f0aba) (ReplayFast.packedGroup 6 0x98c078402d801a112c0014023801a05e4001402180a6069a00fc1170226029a00dc29307a1006691680e8802b0fec02383eb082a5dc4a5c8019080616646904011882a08ea002c5fd2ffe115a000c001000a003470b80e8800b009400280088017613c9618136800b001400080e9001606a2002c1932532000c0008025001a54cc70b81fd01ea48ac8b088c3000a06bc0f98ee907fa115c07940058002003470b80e70836518c05d925b008e00cc1f5816b055500060168011002a4b2401b80470006106c000839f07460f940029403015201f4010807e800b00dc000839f07ca009400a8003001a56ec0fa83a3083600b400892c9008e008c01780050cde19ac026801f2bbe5e6c02b83ef0a065c44a18825b0572012a002c037002200540018001005e011c1d18023001a10fc8c880252b760e7c1f281f5083600b400d8ba125022fdc06f853b03062a64b1882db000900be0238025015208448954023806e447c3648b610101000600a80030022006c02383c3077e008c09881830001008e01280150786006c0088003001a13b40fa83bf006e00bc0548075004609fc14580010092096cc2a80de8093482437e869d0d924a041d283e307ca4dc43df8e3a804700bc03a80110152009400a83c30036000c00684ed03ea0efc20d802d259200dc023802311b6037cb2a80f92b6603dc068817300921b9437e82970d8e0d0c1a4831e8093000c0068025078613b40fa83bf2592011c141827d00020b6c15d80672cd61b1c3d992bb1c7500be01280150786006c001800d09da07d41df841b259200dc023925b275e008c0178049052e049c06f4049804a0a0c09e809103b208e2017c6e500f60a5a016c0110036005401283510006003401783c3077e000428385110ee60304001800d004a07d401680cd0a620322016ccd7199a11bc2368b1518d23392000c003001a062427881570bfa0094000809506ee0022000c001005a04bc03780d9021500be00a8003001a1b9c00d92c9004a04fc0fa802f009a119c00a80250a76000c00680490f0e07ec3d38bf68093438c65e402f802200dc00a80030dce4b2403e80a9073e0f941f1800d004a04fc0fa83a306a2006c02381830a221ddc3b991c5003e00bc04091270b7600160068025008e0a9c2a394ad0afa1b5c0718004805f009497981a5054d004600a80030036005401b8025008e003420d9109274e07d41088011074a0e8c1f183c3077e008c9ff853b005e01240fd402f83fa19645fd806c8047508c23c928080234e9c012800d03ea011c8848211083602cc00a803730d6008c00883c3077e01d41cc9423232200bc1f786510cb205141c581b50a32597c3dc8a9900ce06bc0e18173171607842378b8c805f0034012802f00e101263c38384805f106c9ff83f117420e1c228916d04b500460238037004600bc88496d10836003400d801525920e7c04083e300d62d54008988928520ae4160942327fe0122008c04708364424b6880250cee175c32c8543224e146c00890e317f633a46728cb10f220422035c3e3008e106c88481fd274e0034012843f00d6195432c823321f201b429d8bfa80db036c0508c67021501ae1f283e3008e442420d80b32da200346bd942905720b04024806b27fd012601281fb2466027a017c0472212084420d80b32da2003400d8015259200dc012807300ee0e7c1d183e52a5600bc0ea82b7087e01240368071872a07ea036c037073e0f8c023841b0166442400a93ff006e0e7c1d1801b002a01ae006843f07ca011ca4b86610a8e088ca1880b50a85012601b839f07c6011c884841b0036005432a8049292e4ffa024c53b04b500be14b81d90043176c6bd401b802a4b2401b802505020a4414a8003083600bc6f681850036076403b8285074612c49ff401b805e06141488037003661ac024401b802a000c00d83c300425e04035802f1bda02ec0068025030a07d414a828125920a34148820d03fa106c01b8047074a0f8c9ff811509c601c403681512f6d01c600e8c2b035901b604687f1247e452c91581472af6057a035c015000600bc0c28ded08360a44140803700d6006c1e186fd0d361b240c683a502360f8c9ff406b806e2d1c03b83a2805f0054001802105220a0401b8025009a14ec03588d3005e2d1c99a81d8805f005429d803700060134035802111a6006c1e1802e8043106c087802100e6006a035c291023611c4230401b852a0a441468281259200dc00d83a2805f5954af8402180ea043a00ac015308e00541409597291a57c200ac03707ea0e7c1e1968f2b2e4b24012804700da0a3c00a8467005e01ac3c3807100421d24ae3407187ea5a3c01b839f0786565c14591ab051e4b24023841b04261ad433783f10a9213543a286d280d70fd4b478037073e0f0cacb806d051646ac023802507de01ac10986b50ccd01ae01b83f5073e0f0c62f802507de00bcb4780472b2e01b400a846703fe234c03a8a7100c70bb4066402f808e00dcacb83f52d1e01b400a802f0a810056145841909225bcc0c3851f28460052017c3f5005e5a3c01b839f0786565c036828b23564b2401287870e9a14dc035834d06a201c4010841b00c619ba038c28f205901ae1fa8537005e01b43c3828f006e0e7c1e192c9004a011cb68902d004100be036827d006e0fd41cf83c32d1e)))) (q (q (ReplayFast.packedGroup 6 0x5dc403c80530b9a0094063826a808700442a0800d0026009411781ed01d20f3c91c815d02be02140ac404180260044001816900860104342807501fa150429580ff03621bbc0f68d9a8083000c021801106bd004e020803f00a6105400980470b3656ac1dd83bd0b8e03a4c4c809e808f004c00880430a820204020806d1c3e488c02d867f046a064c0bf818108c64e2c87b869d0d521ab40378759008e05a4262830100ca03a491c81590b0656bc66f405b8086488c0088541082a010403680131c3e018c105805b00de01dc23190f700d202a403d8111040a011c17e825480f7058c0094069892e01a40a74077892e05fc03b806980d21d8202dd223092e4e2c0bf80770ec205a4268805a80c7010c9118415008201b40098e1f00f24594231938b030243dc03185a105c2025c03d806e812f05dc009407b8d521a740088759008e570a031c04100da387c20a807922ca060487b86ad0d3a004c24b8e47077a018c03784ad0b0501be00880430a82492a031c69d002600440218541008201b470f85ed0df60aec126924b0d5a0d8c023c6a90d3a1d6491084c48083004ca0f806f0cf2083c0088013092e010c023804105fa1504031406f8cf2083c20d80110026125c0218047008219ac30583e50cce09740068e1f0d8e174c95d875901aa05a426298a124420932020c839008206da023c043041e19e420d8013002201ec03a80470086106c009801100de45fc959827d3096016ca0f407580220332023c043041e19e412e841b0026004470f8047012e08fc305854f0cce167c04d833f05aa0d9c03a409ba83e004a04bc043041e19e420d8013002201ee1f2866b1072507a037c0110a81011e33c80110a8200ee575803b0f321e546a6403b9a9e1e6c6d740138086000c01d80130022438c29f8e1f08360034107867904ba01e415e80470cce19ac2cf83e500f609f41b382af00de1d740d7805b2b322aaa03dc0111c3e4bdc14b8361067e5df40a5406f802209f41b382af0eba06bc02d81aa808f387c107867904ba0034008854f10720e240238367055e06bc037823d035501be107867904ba07e4128403b8026004470f8023017a000c20d820f0cf20974b59809d24b601e457d82bd002e003c0f495e1306206bc01d883901ca025c0a6403b8836438c29f866b07ca026c01d8aaa808f1c5470f841b26261de42cf807480270044871853f1c3e0094001841b041e19e412e80790026011ca928b5a808f0044001800d041e19e40098047004a14fc87182171c3e097420d8079277601ec31f802b024206840cd80c9019a055c3928d0b1a8e196c0cc819d18fe174c6cc40478836011c386806e80f700ac14c812302522cdc14d8b228027387c0018679041e097420d8079001a0044871853f004a033457582ed0492541438684632b4a1d5c36888d28023010c00880030a7619ec03d80a1002600340fc8ce28107106c3b6806f8c1619aa009c0130022000c20d820f0086387c33d825d00f20dac16e80a10c7e14ec3c3812b1a8a34241978025042e01bc103882510421e7442b833512722d6c14c812880df0cbc012821704ea06641ad8c7b10ae1474402833516b5004e009804300220284001867b0a763062009c0250056004403d8013012a000c00680828027004c3a3873b0302387c00880030cf6083c12e841b00f243dcc36807f060a0c6c06a861e802706041b58e1f0022000c33d820f04ba106c03c80430a7602d43e6876d014e050487b986d01460044001867b041e097470f841b00f2060487b86f5052e43cc00986f300fe03540128129008601ec037835727162d5a037c49f01aa1ab40ba80a1005650cc10a843d015a04bc08580af00dd02b66be956301d1029e008800300f60034012802b012a020e04181928143032429180fc8107009c04587f1102208940ab407b9c3e0044001867b041e097420d8079008614ec01280bd2d66583c93c925b00f650cc0c0808300e9004611780e90022027e12194df03250046340806107f6027c70f8011007d027e1178593012303a4006807c811b01f40744083a1ee147415f85ea810302f4531814280ff1acc95d8597262501f6121819280f70144051987c80f30a04146817f08c901de0bf80d280eb4bdc2324073ad360252038d7d502bd018625e806109ce05c2036c4bd00c205c2035c027048d01a618393ac808712740c18419004a5ccc0358017001e014c027814f0006083c021928123e21aa403883cd00d219e4039834b00d901ce335866707ca171c1d24071ae6601ac0278053093a000c02192810d5a1a748f8818324f2003400b8ce102a2003c039819300e203a41cf967f074501ceb99806b009e014c24e800300864a04354820f23e2005c007867900e60e7c1f282e500d901ceb99800300d6060c93c800d002e33840a880e9032601c691c91ed0882045a036c183093a053c20c925f04ca072c08682d480d71734107800280d3009402983c680cf56a407c40078bfa001a02bc183160a43c4250404d879a0e7c70f94e280971ab406880688093314c09d875e808f1b1c3ab403b867e0bec02d4039830e5dca002c2c7000900de01c8bc3001100ce006800300664a640154033801a09dc0d4402f837e0022016c00d000605b4006800300760ffc9139495005a56dc1cf85710af215d431783cd00a6) (q (ReplayFast.packedGroup 5 0x9fc14582090131006601283cd001e001c00680190005003e0078094802f001c006803e800f00140ab8007051248e40748017003d001e0088055074e00fc00280250056009c0458157000a48e407480250056011401e800701fa007406681671c3e009c3f887ed0fde48a4408914b2416455c02e98b5023e032499382270aaa02dc0d7401d8cf60184107808302ae001491c80e91c3e48dc1f28609003a00940ab8005247203a41d3803d0099007601e8679041e020c2e592370b2e0f940a494e30629001e012802b003a004c0038156803b0a2400e801f800a055c0d48003004a00ac91c80e9004e145a00ec00502ae48e4074801796aa011c04a401380220152007c025005652dc002c011004a004c007819302ae537cb0481af002e19e406b80050191003e0098193017a0044007824102ae00fc00f800f00c202f470f8011004a00ac10792792d66496c00e804f052e63c41a882530cce46342e485870baa441c074828908164e0cae5401f81fa003e0078017817a45d4001400f82ae02f420c81a300c2387c01c8ded052e083c01181af002202acb59801f019a1c9c0078141306256a40d980170bfa537c3ae813901f210f404480e9089e111c03f401f817a10640d180611c3e00e46f68297041e008c0d780ab00220094015801f02b2041404982f50449007e05e84190346018470f80391bda0a5c1078023035e02acb078011004a00ac01d80e906f20f248ba801f0eba01c439680ed1add00ee05e84190346018470f80391bda0a5c10780232d66003c00b80ab2c1e49e401283f9050e10649808049262e46ac21f86692d3e4aec364826f089e019c01d4023817a009411b81e92e11007614094128027085c01b819280230044009809100060044074806d0026387c01f841500fa006e1fd823a802308bc052801b0026004400e852100ae438a00ec013003606bc012802b02ae00740c9806b019100760de8192802702f440980bd0046006c0d78013002203a402080510eba0072028c01301d20104076802306f202f400d8011004a12042c984150d0a0b9a020c02300260094038802a803b044c1bc80ed15cd006e020801b017a5acc0b281e92bf9006e00d8013003a010400681ad008f0094021d69b0055006e020801b02d25ccc021401b808e010410780130022387c01295f30a7e438c00d800f00a2013c02d80a31591016e0b095f3019e106cc45968107c60fc46af8839059e19bc14b85ad235644b434d931715f9006e00895f305a201040988781008e083c006841b0026387c01283cd048603a4135803d003652b4365866e808f0104006808702c2023470f820f0836) (ReplayFast.packedGroup 4 0x1fc43f792292296455c12280cd003e19dc9178e3a80170084074800b004a00aa005c009004203a40228027264e155401180290015009e01080e9005a055c064804500b217f41fc83a7000621d407e84af004e0f3401681570bfa00f40b38e1f004600a402f87e10fca481c8a0979926b2078c2aa80cd03fa05242744027805a055c0b38e1f220e56ec223931900e5009601684ec8043002400c80210066064a010c02100564eac0044021800210f401080bb1afa064a010c001087a006400681a90012000c8ba8193257e17cc4344005800a0082011c005005d007e0028030803b0014b0d4019800a157200bc0052aa9004e00280c2801300140044011800a07c2007c00503b5002e9b495c8800f07d4002c01100aa001c006800f00da000c70f8005002606ba002c00f000a021c00881bb0832001c00680250056009c04787f10fd2452c88d800b00a600fa009c3fb0a7a1b6460f400f800e003c33f800d00060fec70f806d00260fc483c80190c65004e003800d00060fec0098145082a005a009c0130033001c007867f01fa003400187490a8203ac0664013800e17dc006800f01fa000c1fd8005278a03a41be817d002650bc0d4400f800e003400180192ee2014c20a800f1c3e00440749327089607bc01e857125ea100c9dc804b08ba))) (q (ReplayFast.packedGroup 3 0x294004801f000e070404a40078042009c015800f000e00f40084027804250ec04a819327ae03a2003c059001e098c010800700230f3c0098a84800f003c0108007002629f2003c00b097a001c81680108043002c010929902da00ac012801901d24c9c22593ef0aaa0024144809502ae071c20a8053038a231c4158619043a1c840fe97d122ca12441158d61077603dc2a38124804b00cc01b4021814a055c04a804300320094074401f8512002e004800b0326007c9d4802a803f002c0c9802101d2007c011c0950002112c001800d0392055a00fc0010896000c0068157032603242278e1f02ce111c95d843d229e) (q (ReplayFast.packedGroup 2 0x12f400d8017000a08b4115853d0a06116c36c81d327a5000600480e90032458c0004003801203a40528018800300340018007001612f400080350782113422286d9002900260038b55251e000a003c00b0512003c010800700b200740fe800922d20252003c007003203a400780230055003e0108192800f) (ReplayFast.packedGroup 1 0xb0512002407480191c3e0094000801311ee0024074801900060fec00684150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40318 : (runProg 6 (evenMask 217) (s40318,get4 s40318 0) p40318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h22 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s40318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R Z7448 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u21 Z1150 21),(R Z4540 u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z1957 u104 104),(R Z5221 u22 22),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6288,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z191,Z3668,(R Z7733 u104 104),Z191⟩,⟨(R u91 Z1381 91),(R Z4787 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5402,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2900,(R Z6616 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1533,Z4929,Z1533,Z1533⟩,⟨Z2414,(R Z5532 u36 36),Z2414,Z2414⟩,⟨Z3105,(R Z6857 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z764 71),(R Z4255 u22 22),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5086,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2591 u82 82),(R Z5807 u56 56),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3260,Z7031,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z33 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4604,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5315 u22 22),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2788,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2788,Z2788⟩⟩,⟨⟨(R Z298 u69 69),Z3749,Z7758,(R Z298 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z4810 u8 8) u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R Z5445 u22 22),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2935 121),Z6720,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4020 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1549,Z4983,Z1549,Z1549⟩,⟨Z2435,Z5673,Z2435,Z2435⟩,⟨Z3158,Z6880,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z967 91),Z4312,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5115,Z1761,Z1761⟩,⟨Z2630,Z5850,Z2630,Z2630⟩,⟨Z3292,Z7333,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R (R Z7488 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1243,Z4668,Z1243,Z1243⟩,⟨(R u44 Z2128 44),Z5357,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2821,(R (R Z6341 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z391,Z3800,Z7796,Z391⟩,⟨(R u91 Z1430 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2359,(R (R Z5468 u22 22) u36 36),Z2359,Z2359⟩,⟨(R u57 Z2952 57),Z6777,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,⟨(R u91 Z1584 91),(R Z5020 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5729,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3194,Z6972,Z3194,Z3194⟩⟩,⟨⟨(R u18 Z1002 18),Z4395,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1854,(R Z5155 u36 36),Z1854,Z1854⟩,⟨(R (R Z2673 u36 36) u56 56),Z5990,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3308,(R Z7372 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3632,Z7673,(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4732,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z5378 u36 36) u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2850,Z6546,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z495 74),Z3854,Z7835,(R u74 Z495 74)⟩,⟨Z1503,(R Z4886 u8 8),Z1503,Z1503⟩,⟨Z2382,(R Z5489 u22 22),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6829,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4168,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1634,Z5055,Z1634,Z1634⟩,⟨(R u18 Z2556 18),(R Z5767 u36 36),(R u18 Z2556 18),(R u18 Z2556 18)⟩,⟨Z3210,(R Z7001 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z4476 u36 36),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1890 101),Z5182,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2689,(R Z6072 u104 104),Z2689,Z2689⟩,⟨Z3352,(R (R Z7430 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R (R Z7452 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u71 Z1180 71),(R Z4556 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1961 37),Z5251,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R (R Z6306 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3691,Z7738,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),(R Z5413 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2909 u104 104),(R Z6624 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z531 27),Z3888,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1537,Z4945,Z1537,Z1537⟩,⟨Z2420,(R Z5568 u56 56),Z2420,Z2420⟩,⟨(R u57 Z3118 57),(R Z6862 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4272,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5092 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,Z5817,Z2600,Z2600⟩,⟨Z3265,Z7036,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3546,(R (R Z7476 u16 16) u80 80),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1231,Z4624,Z1231,Z1231⟩,⟨(R u57 Z2067 57),(R Z5320 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2794,(R (R Z6328 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u71 Z334 71),Z3756,Z7764,(R u71 Z334 71)⟩,⟨(R u27 Z1402 27),(R Z4827 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,(R (R Z5450 u22 22) u56 56),Z2336,Z2336⟩,⟨(R u121 Z2940 121),Z6725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4032 u8 8),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1553,Z4994,Z1553,Z1553⟩,⟨(R u44 Z2440 44),Z5688,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3174,Z6928,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z977 91),(R Z4328 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1786 u36 36),Z5131,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2641,(R Z5857 u56 56),Z2641,Z2641⟩,⟨Z3296,Z7340,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7647,(R u65 Z116 65)⟩,⟨Z1247,Z4684,Z1247,Z1247⟩,⟨Z2160,(R Z5363 u36 36),Z2160,Z2160⟩,⟨(R Z2830 u56 56),Z6454,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3814,(R Z7806 u104 104),(R u1 Z424 1)⟩,⟨(R u21 Z1461 21),(R (R Z4861 u8 8) u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2366,(R (R Z5472 u22 22) u36 36),Z2366,Z2366⟩,⟨(R u121 Z2974 121),(R (R Z6784 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4108 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1591 91),Z5027,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z5737,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3198,Z6979,Z3198,Z3198⟩⟩,⟨⟨Z1021,Z4416,Z1021,Z1021⟩,⟨(R Z1867 u104 104),Z5164,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2677,Z6014,Z2677,Z2677⟩,⟨Z3312,Z7384,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z175,Z3639,Z7683,Z175⟩,⟨(R u18 Z1318 18),(R Z4759 u8 8),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2222,Z5382,Z2222,Z2222⟩,⟨Z2855,Z6554,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z499 74),Z3861,Z7845,(R u74 Z499 74)⟩,⟨Z1510,(R (R Z4899 u8 8) u56 56),Z1510,Z1510⟩,⟨Z2389,(R Z5493 u22 22),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6835,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4180,Z707,Z707⟩,⟨Z1645,Z5067,Z1645,Z1645⟩,⟨(R u18 Z2561 18),(R Z5774 u36 36),(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3234,Z7007,Z3234,Z3234⟩⟩,⟨⟨Z1135,(R Z4500 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R Z5188 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2693,Z6092,Z2693,Z2693⟩,⟨Z3372,(R (R Z7434 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7457 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u71 Z1193 71),(R Z4572 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1995 101),(R Z5281 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6311 u16 16) u80 80),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z285,Z3697,(R Z7744 u104 104),Z285⟩,⟨(R u91 Z1390 91),(R (R Z4801 u8 8) u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R (R Z5427 u22 22) u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2923 57),Z6656,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3988 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1541,(R Z4957 u22 22),Z1541,Z1541⟩,⟨Z2427,Z5595,Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z6872,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z4287,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5096 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2616,Z5829,Z2616,Z2616⟩,⟨Z3271,(R (R Z7298 u16 16) u80 80),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3563,(R (R Z7480 u16 16) u80 80),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1235,Z4640,Z1235,Z1235⟩,⟨(R u121 Z2093 121),(R Z5326 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2798,(R (R Z6333 u16 16) u80 80),Z2798,Z2798⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3784,(R Z7773 u104 104),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1422 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z5457 u22 22),Z2345,Z2345⟩,⟨(R u121 Z2944 121),Z6729,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z630,(R Z4044 u8 8),Z630,Z630⟩,⟨(R u27 Z1560 27),Z4999,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2447 44),Z5695,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3180,(R (R Z6937 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z985,(R Z4348 u22 22),Z985,Z985⟩,⟨Z1811,Z5135,Z1811,Z1811⟩,⟨Z2646,(R Z5870 u56 56),Z2646,Z2646⟩,⟨Z3300,(R Z7354 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3599,Z7655,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1251,Z4700,Z1251,Z1251⟩,⟨(R Z2164 u108 108),(R Z5369 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2836,Z6471,Z2836,Z2836⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3820,(R Z7810 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1483,(R Z4869 u8 8),Z1483,Z1483⟩,⟨Z2373,(R Z5478 u22 22),Z2373,Z2373⟩,⟨(R u121 Z2978 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,⟨(R u91 Z1598 91),Z5033,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2532 121),(R Z5749 u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3202,Z6990,Z3202,Z3202⟩⟩,⟨⟨Z1033,Z4440,Z1033,Z1033⟩,⟨(R u37 Z1878 37),Z5173,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2681,(R (R Z6042 u16 16) u80 80),Z2681,Z2681⟩,⟨Z3316,Z7392,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z183,Z3645,Z7693,Z183⟩,⟨(R u74 Z1352 74),(R Z4765 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2229 44),Z5390,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2886,(R Z6570 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u74 Z504 74),Z3868,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1519,Z4909,Z1519,Z1519⟩,⟨Z2401,(R (R Z5505 u22 22) u56 56),Z2401,Z2401⟩,⟨Z3074,Z6843,Z3074,Z3074⟩⟩,⟨⟨Z717,Z4212,Z717,Z717⟩,⟨Z1654,Z5077,Z1654,Z1654⟩,⟨Z2573,(R (R Z5779 u36 36) u56 56),Z2573,Z2573⟩,⟨Z3241,(R Z7013 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z4516 u36 36),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),(R Z5193 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2697,(R (R Z6234 u16 16) u80 80),Z2697,Z2697⟩,⟨Z3378,(R (R Z7439 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z1206,(R Z4588 u36 36),Z1206,Z1206⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5294 u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6315 u16 16) u80 80),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z294 u69 69),Z3739,Z7754,(R Z294 u69 69)⟩,⟨Z1394,(R (R Z4805 u8 8) u22 22),Z1394,Z1394⟩,⟨(R u101 Z2313 101),(R (R Z5439 u22 22) u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2931 121),Z6676,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4004 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1545,(R Z4964 u22 22),Z1545,Z1545⟩,⟨Z2431,(R Z5634 u56 56),Z2431,Z2431⟩,⟨(R u121 Z3144 121),Z6876,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4299 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1750,Z5106,Z1750,Z1750⟩,⟨Z2623,Z5845,Z2623,Z2623⟩,⟨Z3280,(R (R Z7303 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3572,(R (R Z7484 u16 16) u80 80),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1239,Z4656,Z1239,Z1239⟩,⟨(R u121 Z2109 121),(R Z5348 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2803,(R (R Z6337 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3792,Z7785,(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1426 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z5464 u22 22) u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2948 57),(R Z6771 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4076,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1570 27),(R Z5008 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5716 u36 36),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3187,(R (R Z6942 u16 16) u80 80),Z3187,Z3187⟩⟩,⟨⟨Z996,(R Z4364 u22 22),Z996,Z996⟩,⟨Z1815,(R Z5148 u36 36),Z1815,Z1815⟩,⟨Z2656,(R (R Z5970 u16 16) u80 80),Z2656,Z2656⟩,⟨Z3304,Z7365,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7662 u104 104),Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4716 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,(R Z5374 u36 36),Z2181,Z2181⟩,⟨Z2841,Z6534,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z488 74),Z3830,(R Z7814 u104 104),(R u74 Z488 74)⟩,⟨(R Z1498 u85 85),(R (R Z4879 u8 8) u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,(R (R Z5484 u22 22) u56 56),Z2378,Z2378⟩,⟨(R u121 Z2982 121),Z6819,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4156,Z691,Z691⟩,⟨Z1621,Z5037,Z1621,Z1621⟩,⟨(R u18 Z2551 18),(R Z5761 u36 36),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3206,Z6996,Z3206,Z3206⟩⟩,⟨⟨(R Z1037 u82 82),Z4460,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1883 37),Z5177,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2685,Z6068,Z2685,Z2685⟩,⟨Z3326,(R (R Z7425 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3661,Z7702,Z187⟩,⟨(R u27 Z1377 27),(R Z4777 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2236 44),Z5398,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2892,Z6596,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z509 74),Z3876,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1528,Z4914,Z1528,Z1528⟩,⟨Z2407,Z5509,Z2407,Z2407⟩,⟨Z3100,(R Z6848 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R Z4239 u56 56),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨(R Z1658 u80 80),Z5082,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2584,(R Z5787 u36 36),Z2584,Z2584⟩,⟨Z3252,Z7025,Z3252,Z3252⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4528,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1938 101),(R Z5213 u22 22),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 Z2703 37),(R Z6262 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3443,(R (R Z7443 u16 16) u80 80),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R (R Z7449 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u21 Z1152 21),Z4544,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,Z5235,Z1958,Z1958⟩,⟨(R u101 Z2729 101),(R (R Z6301 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z192,Z3670,Z7735,Z192⟩,⟨(R u91 Z1382 91),(R Z4788 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,(R Z5404 u56 56),Z2276,Z2276⟩,⟨Z2903,(R Z6618 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u27 Z522 27),Z3882,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1534,Z4934,Z1534,Z1534⟩,⟨Z2415,(R Z5538 u56 56),Z2415,Z2415⟩,⟨(R u57 Z3106 57),(R Z6858 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4256 u22 22),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5089 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2592 u82 82),(R Z5811 u56 56),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3262,Z7032,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3539,(R (R (R Z7467 u16 16) u80 80) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z1228,(R Z4608 u56 56),Z1228,Z1228⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5316 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2790,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u71 Z331 71),Z3750,Z7759,(R u71 Z331 71)⟩,⟨(R u27 Z1399 27),(R (R Z4811 u8 8) u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R Z5446 u22 22),Z2325,Z2325⟩,⟨(R u121 Z2936 121),Z6721,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4023 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1550,Z4984,Z1550,Z1550⟩,⟨(R u44 Z2436 44),(R Z5676 u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3160,Z6881,Z3160,Z3160⟩⟩,⟨⟨(R u91 Z970 91),(R Z4316 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1762,Z5124,Z1762,Z1762⟩,⟨Z2632,Z5851,Z2632,Z2632⟩,⟨Z3293,(R Z7335 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7643,(R u1 Z91 1)⟩,⟨Z1244,Z4672,Z1244,Z1244⟩,⟨Z2148,Z5358,Z2148,Z2148⟩,⟨Z2824,(R (R Z6342 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3810,(R Z7803 u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1446,(R Z4856 u8 8),Z1446,Z1446⟩,⟨Z2361,(R (R (R Z5469 u22 22) u36 36) u56 56),Z2361,Z2361⟩,⟨(R u57 Z2953 57),(R (R Z6781 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z656,Z4096,Z656,Z656⟩,⟨(R u91 Z1585 91),Z5021,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z5733,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3195,(R Z6974 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u18 Z1003 18),Z4404,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1860,Z5159,Z1860,Z1860⟩,⟨Z2674,Z5994,Z2674,Z2674⟩,⟨Z3309,(R Z7373 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3633,Z7674,(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4739 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),(R Z5379 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2852,Z6548,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z496 74),Z3858,Z7836,(R u74 Z496 74)⟩,⟨Z1504,(R Z4887 u8 8),Z1504,Z1504⟩,⟨Z2385,(R (R Z5490 u22 22) u56 56),Z2385,Z2385⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6830,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4172,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1636,Z5064,Z1636,Z1636⟩,⟨(R u18 Z2557 18),(R (R Z5770 u36 36) u56 56),(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3211,Z7004,Z3211,Z3211⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z4484,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1891 101),(R Z5183 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2690,Z6078,Z2690,Z2690⟩,⟨Z3353,(R (R Z7431 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z16 1)⟩,⟨(R u71 Z1182 71),(R Z4560 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1969 37),Z5253,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2740 101),(R (R Z6308 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3692,Z7739,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R Z4797 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z5415,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2910 u104 104),(R Z6628 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3976 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1538,(R Z4948 u56 56),Z1538,Z1538⟩,⟨Z2421,Z5570,Z2421,Z2421⟩,⟨(R u57 Z3124 57),Z6869,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4276 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5093 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2604,Z5818,Z2604,Z2604⟩,⟨Z3267,(R (R Z7295 u16 16) u80 80),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R (R Z7477 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1232,Z4628,Z1232,Z1232⟩,⟨(R u57 Z2070 57),(R Z5321 u22 22),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2795,(R (R Z6329 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u71 Z335 71),Z3763,(R Z7770 u104 104),(R u71 Z335 71)⟩,⟨(R u27 Z1403 27),(R Z4831 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,(R Z5452 u22 22),Z2339,Z2339⟩,⟨(R u121 Z2941 121),Z6726,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,(R (R Z4035 u8 8) u56 56),Z618,Z618⟩,⟨(R u27 Z1554 27),Z4995,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2441 44),(R Z5689 u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3175,(R (R Z6934 u16 16) u80 80),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4332 u22 22) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u36 36),Z5132,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2642,(R Z5863 u56 56),Z2642,Z2642⟩,⟨Z3297,Z7341,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7648,(R u65 Z117 65)⟩,⟨Z1248,Z4688,Z1248,Z1248⟩,⟨(R u74 Z2161 74),Z5364,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R Z2831 u56 56),Z6460,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3816,(R Z7807 u104 104),(R Z429 u10 10)⟩,⟨(R u21 Z1467 21),(R (R Z4862 u8 8) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2367,(R Z5473 u22 22),Z2367,Z2367⟩,⟨(R u121 Z2975 121),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4112,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1592 91),Z5028,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),(R Z5743 u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3199,Z6980,Z3199,Z3199⟩⟩,⟨⟨Z1022,Z4420,Z1022,Z1022⟩,⟨(R Z1868 u108 108),Z5165,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2678,Z6016,Z2678,Z2678⟩,⟨Z3313,Z7386,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z176,Z3641,Z7688,Z176⟩,⟨(R Z1330 u10 10),(R Z4761 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2224 44),Z5383,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2856,Z6556,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z500 74),Z3862,Z7846,(R u74 Z500 74)⟩,⟨Z1512,(R Z4901 u8 8),Z1512,Z1512⟩,⟨Z2392,(R Z5494 u22 22),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6837,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4184,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1647,(R Z5069 u56 56),Z1647,Z1647⟩,⟨Z2562,(R (R Z5775 u36 36) u56 56),Z2562,Z2562⟩,⟨Z3236,(R Z7010 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1136,Z4504,Z1136,Z1136⟩,⟨(R u101 Z1896 101),(R Z5189 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2694,Z6094,Z2694,Z2694⟩,⟨Z3373,(R (R Z7435 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7458 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u71 Z1194 71),(R (R Z4576 u36 36) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1996 101),Z5289,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6312 u16 16) u80 80),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z287,Z3726,(R Z7745 u104 104),Z287⟩,⟨(R u91 Z1391 91),(R (R Z4802 u8 8) u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),(R Z5431 u22 22),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2925 57),Z6660,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3991 u8 8) u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1542,(R Z4958 u22 22),Z1542,Z1542⟩,⟨Z2428,Z5596,Z2428,Z2428⟩,⟨(R u121 Z3138 121),Z6873,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z4288,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5098 u22 22) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2618,Z5840,Z2618,Z2618⟩,⟨Z3274,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R (R Z7481 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1236,Z4644,Z1236,Z1236⟩,⟨(R u121 Z2096 121),Z5328,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2800,(R (R Z6334 u16 16) u80 80),Z2800,Z2800⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3786,(R Z7774 u104 104),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1423 91),(R Z4841 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R Z5461 u22 22),Z2348,Z2348⟩,⟨(R u121 Z2945 121),Z6730,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z637,(R Z4048 u8 8),Z637,Z637⟩,⟨(R u27 Z1564 27),Z5000,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2449,Z5699,Z2449,Z2449⟩,⟨Z3181,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z989,(R Z4352 u22 22),Z989,Z989⟩,⟨Z1812,Z5136,Z1812,Z1812⟩,⟨Z2647,(R Z5871 u56 56),Z2647,Z2647⟩,⟨Z3301,Z7358,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,Z7657,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1252,Z4704,Z1252,Z1252⟩,⟨Z2170,Z5370,Z2170,Z2170⟩,⟨Z2837,Z6494,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3823,(R Z7811 u104 104),(R u65 Z443 65)⟩,⟨(R Z1494 u85 85),(R Z4874 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,(R Z5479 u22 22),Z2374,Z2374⟩,⟨(R u121 Z2979 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z4140,Z679,Z679⟩,⟨Z1606,Z5034,Z1606,Z1606⟩,⟨Z2537,(R Z5754 u36 36),Z2537,Z2537⟩,⟨Z3203,Z6992,Z3203,Z3203⟩⟩,⟨⟨Z1034,Z4444,Z1034,Z1034⟩,⟨(R u37 Z1879 37),(R Z5174 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2682,(R (R Z6043 u16 16) u80 80),Z2682,Z2682⟩,⟨Z3317,Z7397,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z184,Z3647,Z7696,Z184⟩,⟨(R Z1355 u82 82),(R Z4766 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2230 44),Z5392,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2887,Z6580,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z506 74),Z3873,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1524 u22 22),Z4910,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2403,(R Z5506 u22 22),Z2403,Z2403⟩,⟨Z3089,Z6844,Z3089,Z3089⟩⟩,⟨⟨(R Z721 u80 80),(R Z4216 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5078 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2578,(R Z5780 u36 36),Z2578,Z2578⟩,⟨Z3245,(R Z7014 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4520,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5196,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2698,(R (R Z6235 u16 16) u80 80),Z2698,Z2698⟩,⟨Z3380,(R (R Z7440 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4592,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5300,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2780,(R (R Z6316 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u69 69),Z3742,Z7755,(R Z295 u69 69)⟩,⟨(R u27 Z1395 27),(R (R Z4806 u8 8) u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z5441 u22 22),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2932 121),Z6692,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4008 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1546,Z4967,Z1546,Z1546⟩,⟨Z2432,Z5636,Z2432,Z2432⟩,⟨(R u121 Z3149 121),Z6877,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4300 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1752,Z5108,Z1752,Z1752⟩,⟨Z2624,(R Z5847 u56 56),Z2624,Z2624⟩,⟨Z3283,(R (R Z7304 u16 16) u80 80),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R (R Z7485 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1240,(R Z4659 u56 56),Z1240,Z1240⟩,⟨Z2112,Z5352,Z2112,Z2112⟩,⟨Z2804,(R (R Z6338 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u71 Z380 71),Z3794,Z7787,(R u71 Z380 71)⟩,⟨(R u91 Z1427 91),(R Z4850 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z5465 u22 22) u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2949 57),Z6773,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4080,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1571 27),(R Z5013 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z5717,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3188,(R (R Z6943 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨Z999,(R Z4368 u22 22),Z999,Z999⟩,⟨Z1817,(R Z5150 u36 36),Z1817,Z1817⟩,⟨Z2662,(R (R Z5972 u16 16) u80 80),Z2662,Z2662⟩,⟨Z3305,Z7366,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3616,(R Z7663 u104 104),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4720 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R Z5375 u36 36),Z2207,Z2207⟩,⟨Z2843,Z6536,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z489 74),Z3835,(R Z7816 u104 104),(R u74 Z489 74)⟩,⟨(R Z1499 u85 85),(R Z4882 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2379,(R Z5485 u22 22),Z2379,Z2379⟩,⟨Z2998,(R Z6821 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4160,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1628,(R Z5038 u56 56),Z1628,Z1628⟩,⟨Z2552,(R Z5763 u36 36),Z2552,Z2552⟩,⟨Z3207,Z6997,Z3207,Z3207⟩⟩,⟨⟨(R Z1038 u82 82),Z4464,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1885 37),Z5178,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2686,(R Z6069 u104 104),Z2686,Z2686⟩,⟨Z3339,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z188,Z3663,Z7719,Z188⟩,⟨(R u91 Z1378 91),(R Z4783 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2239 44),(R Z5399 u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2894,(R Z6606 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z510 74),Z3877,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1529,Z4924,Z1529,Z1529⟩,⟨Z2409,Z5525,Z2409,Z2409⟩,⟨(R Z3101 u108 108),Z6850,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z747 u16 16),Z4244,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,Z5083,Z1659,Z1659⟩,⟨Z2588,Z5789,Z2588,Z2588⟩,⟨Z3257,Z7027,Z3257,Z3257⟩⟩,⟨⟨(R Z1147 u82 82),Z4532,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1939 101),(R Z5214 u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2706 37),Z6276,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3446,(R (R Z7444 u16 16) u80 80),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R (R Z7450 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u21 Z1163 21),Z4548,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1959 37),Z5240,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),(R (R Z6302 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z193,Z3689,Z7736,Z193⟩,⟨(R u91 Z1383 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),(R Z5408 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2906 u104 104),(R Z6620 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u27 Z524 27),Z3883,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1535,Z4940,Z1535,Z1535⟩,⟨Z2416,(R Z5550 u36 36),Z2416,Z2416⟩,⟨(R u57 Z3112 57),(R Z6859 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4260,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5090 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2593 u82 82),(R Z5812 u56 56),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3263,Z7033,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R Z7474 u16 16) u80 80),Z35⟩,⟨Z1229,Z4612,Z1229,Z1229⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z5317 u22 22) u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2791,(R (R Z6326 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u71 Z332 71),Z3752,Z7761,(R u71 Z332 71)⟩,⟨(R u27 Z1400 27),(R (R Z4812 u8 8) u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z5447 u22 22),Z2329,Z2329⟩,⟨(R u121 Z2938 121),Z6722,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4024 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1551,Z4988,Z1551,Z1551⟩,⟨Z2437,Z5680,Z2437,Z2437⟩,⟨Z3172,(R (R Z6917 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z971 91),(R Z4320 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,(R Z5128 u36 36),Z1763,Z1763⟩,⟨Z2636,Z5852,Z2636,Z2636⟩,⟨Z3294,Z7337,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7644 u104 104),(R u1 Z92 1)⟩,⟨Z1245,Z4676,Z1245,Z1245⟩,⟨(R u74 Z2150 74),(R Z5359 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2827 u56 56),(R (R Z6344 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z406,Z3811,(R Z7804 u104 104),Z406⟩,⟨Z1447,(R Z4857 u8 8),Z1447,Z1447⟩,⟨Z2362,(R (R Z5470 u22 22) u36 36),Z2362,Z2362⟩,⟨(R u57 Z2955 57),(R (R Z6782 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,Z4100,Z657,Z657⟩,⟨(R u91 Z1586 91),Z5022,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),(R Z5734 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3196,Z6977,Z3196,Z3196⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4408 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5162,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2675,(R Z5998 u104 104),Z2675,Z2675⟩,⟨Z3310,(R Z7374 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3635,Z7678,(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4752 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5380 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2853,Z6550,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z497 74),Z3859,Z7838,(R u74 Z497 74)⟩,⟨Z1506,(R Z4888 u8 8),Z1506,Z1506⟩,⟨Z2386,(R Z5491 u22 22),Z2386,Z2386⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6833,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,(R Z4175 u56 56),Z705,Z705⟩,⟨Z1641,Z5065,Z1641,Z1641⟩,⟨(R u18 Z2559 18),(R Z5771 u36 36),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3219,Z7005,Z3219,Z3219⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4488,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1892 101),Z5184,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2691,Z6084,Z2691,Z2691⟩,⟨Z3357,(R (R Z7432 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3489,(R (R Z7455 u16 16) u80 80),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1183,(R Z4564 u36 36),Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z5255,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2748 u85 85),(R (R Z6309 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3694,(R Z7742 u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z4799 u8 8) u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z5417,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2911 u104 104),Z6653,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1539,(R Z4954 u22 22),Z1539,Z1539⟩,⟨Z2424,Z5591,Z2424,Z2424⟩,⟨(R u121 Z3132 121),Z6870,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4280,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1712,(R Z5094 u22 22),Z1712,Z1712⟩,⟨Z2606,(R Z5819 u56 56),Z2606,Z2606⟩,⟨Z3268,(R (R Z7296 u16 16) u80 80),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3550,(R (R Z7478 u16 16) u80 80),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1233,Z4632,Z1233,Z1233⟩,⟨(R u57 Z2083 57),(R (R Z5323 u22 22) u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2796,(R (R Z6330 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u71 Z336 71),Z3780,(R Z7771 u104 104),(R u71 Z336 71)⟩,⟨(R u27 Z1404 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R Z5453 u22 22),Z2341,Z2341⟩,⟨(R u121 Z2942 121),Z6727,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,(R (R Z4036 u8 8) u56 56),Z621,Z621⟩,⟨(R u27 Z1558 27),Z4996,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,Z5690,Z2443,Z2443⟩,⟨Z3178,(R (R Z6935 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z980 91),(R Z4343 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u36 36),Z5133,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R Z5864 u56 56),Z2644,Z2644⟩,⟨Z3298,Z7343,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,Z7650,(R u65 Z118 65)⟩,⟨Z1249,Z4692,Z1249,Z1249⟩,⟨(R u74 Z2162 74),Z5365,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2833,(R Z6462 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3817,(R Z7808 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1470,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1470,Z1470⟩,⟨Z2368,(R Z5474 u22 22),Z2368,Z2368⟩,⟨(R u121 Z2976 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1596 91),Z5029,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),(R Z5747 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3200,Z6982,Z3200,Z3200⟩⟩,⟨⟨Z1025,Z4428,Z1025,Z1025⟩,⟨(R (R Z1869 u104 104) u108 108),Z5171,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2679,Z6022,Z2679,Z2679⟩,⟨Z3314,Z7388,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z178,Z3642,Z7691,Z178⟩,⟨(R u74 Z1345 74),(R Z4762 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2226 44),(R Z5386 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2857,Z6562,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z501 74),Z3864,Z7849,(R u74 Z501 74)⟩,⟨Z1513,(R Z4902 u8 8),Z1513,Z1513⟩,⟨Z2394,(R Z5496 u22 22),Z2394,Z2394⟩,⟨Z3052,(R Z6840 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z715 74),Z4188,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1650,Z5072,Z1650,Z1650⟩,⟨Z2568,(R Z5776 u36 36),Z2568,Z2568⟩,⟨Z3239,(R Z7011 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z1137,Z4508,Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z5190,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2695,Z6096,Z2695,Z2695⟩,⟨Z3375,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R (R Z7459 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),(R Z4580 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5292,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6313 u16 16) u80 80),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z289,Z3727,(R Z7746 u104 104),Z289⟩,⟨(R u91 Z1392 91),(R (R (R Z4803 u8 8) u22 22) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R Z5432 u22 22),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2929 57),Z6662,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3992 u8 8) u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1543,(R Z4959 u22 22),Z1543,Z1543⟩,⟨Z2429,Z5601,Z2429,Z2429⟩,⟨(R u121 Z3142 121),Z6874,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z4292,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R Z1737 u38 38),(R Z5099 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2620,(R Z5843 u56 56),Z2620,Z2620⟩,⟨Z3276,(R (R Z7301 u16 16) u80 80),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3566,(R (R Z7482 u16 16) u80 80),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1237,Z4648,Z1237,Z1237⟩,⟨(R u121 Z2102 121),Z5340,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2801,(R (R Z6335 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3787,Z7782,(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1424 91),(R Z4842 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R Z5462 u22 22),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2946,(R (R Z6764 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z640 u5 5),Z4052,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1565 27),Z5004,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2452 44),(R Z5703 u56 56),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3183,(R (R Z6940 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u18 Z992 18),(R (R Z4356 u22 22) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1813,Z5140,Z1813,Z1813⟩,⟨Z2649,(R (R Z5895 u16 16) u80 80),Z2649,Z2649⟩,⟨Z3302,(R Z7362 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7658,(R u65 Z129 65)⟩,⟨Z1253,Z4708,Z1253,Z1253⟩,⟨(R u44 Z2175 44),Z5371,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2839,Z6496,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R Z7812 u104 104),(R u65 Z450 65)⟩,⟨(R Z1495 u85 85),(R Z4876 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,(R Z5480 u22 22),Z2376,Z2376⟩,⟨(R u121 Z2980 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,Z4148,Z680,Z680⟩,⟨Z1608,Z5035,Z1608,Z1608⟩,⟨Z2541,(R (R Z5757 u36 36) u56 56),Z2541,Z2541⟩,⟨Z3204,(R Z6993 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z1035,Z4452,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z5175,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2683,(R (R Z6044 u16 16) u80 80),Z2683,Z2683⟩,⟨Z3319,(R (R Z7423 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z185,Z3649,Z7699,Z185⟩,⟨(R u27 Z1364 27),(R (R Z4769 u8 8) u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2233 44),(R Z5393 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2889,Z6584,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z507 74),Z3874,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1525 u22 22),(R Z4911 u36 36),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2404,(R Z5507 u22 22),Z2404,Z2404⟩,⟨Z3096,Z6845,Z3096,Z3096⟩⟩,⟨⟨Z724,Z4224,Z724,Z724⟩,⟨(R Z1656 u80 80),Z5079,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2579,(R (R Z5783 u36 36) u56 56),Z2579,Z2579⟩,⟨Z3246,(R Z7015 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4524,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1936 101),Z5201,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2699,(R (R Z6236 u16 16) u80 80),Z2699,Z2699⟩,⟨Z3403,(R (R Z7441 u16 16) u80 80),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4596,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5308 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2781,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z296 u69 69),Z3743,Z7756,(R Z296 u69 69)⟩,⟨(R u27 Z1396 27),(R (R Z4807 u8 8) u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),(R Z5443 u22 22),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2933 121),(R (R Z6716 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,(R (R Z4012 u8 8) u36 36),Z560,Z560⟩,⟨Z1547,Z4971,Z1547,Z1547⟩,⟨Z2433,Z5656,Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z6878,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4304,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1759,(R Z5111 u56 56),Z1759,Z1759⟩,⟨Z2626,(R Z5848 u56 56),Z2626,Z2626⟩,⟨(R Z3286 u56 56),(R (R Z7305 u16 16) u80 80),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3575,(R (R Z7486 u16 16) u80 80),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1241,(R Z4660 u56 56),Z1241,Z1241⟩,⟨Z2117,(R Z5353 u36 36),Z2117,Z2117⟩,⟨Z2805,(R (R Z6339 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u71 Z382 71),Z3795,Z7788,(R u71 Z382 71)⟩,⟨(R u91 Z1428 91),(R Z4851 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R (R Z5466 u22 22) u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2950 57),Z6774,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,(R Z4084 u36 36),Z645,Z645⟩,⟨(R u27 Z1572 27),(R Z5014 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5721 u56 56),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3192,(R (R Z6944 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨(R u18 Z1000 18),Z4380,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1847,(R Z5151 u36 36),Z1847,Z1847⟩,⟨(R (R Z2670 u36 36) u56 56),Z5986,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3306,Z7367,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3619,(R Z7664 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4724,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2211,(R Z5376 u36 36),Z2211,Z2211⟩,⟨Z2845,(R Z6538 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u74 Z491 74),Z3840,Z7833,(R u74 Z491 74)⟩,⟨Z1500,(R Z4883 u8 8),Z1500,Z1500⟩,⟨Z2380,(R Z5487 u22 22),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6823,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4163,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1629 u16 16),Z5039,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2553,(R (R Z5764 u36 36) u56 56),Z2553,Z2553⟩,⟨Z3208,Z6998,Z3208,Z3208⟩⟩,⟨⟨(R Z1039 u82 82),Z4468,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5179 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2687,(R Z6070 u104 104),Z2687,Z2687⟩,⟨Z3341,(R (R Z7428 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z189,Z3665,Z7721,Z189⟩,⟨(R u91 Z1379 91),(R (R Z4784 u8 8) u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2242 44),Z5400,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2896,(R Z6610 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z511 74),Z3879,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1530,Z4925,Z1530,Z1530⟩,⟨Z2411,Z5527,Z2411,Z2411⟩,⟨(R Z3102 u108 108),Z6851,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4248,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5084 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2589 u82 82),Z5793,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3258,Z7028,Z3258,Z3258⟩⟩,⟨⟨Z1148,Z4536,Z1148,Z1148⟩,⟨(R u101 Z1940 101),(R Z5215 u22 22),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6282,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3447,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R (R Z7451 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z1173 u7 7),Z4552,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1960 37),Z5244,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),(R (R Z6303 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,Z3690,Z7737,Z247⟩,⟨(R u91 Z1384 91),(R Z4792 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),(R Z5412 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2908 u104 104),(R Z6622 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u27 Z528 27),Z3886,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1536,Z4944,Z1536,Z1536⟩,⟨Z2418,Z5567,Z2418,Z2418⟩,⟨(R u57 Z3117 57),(R Z6861 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4268,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5091 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,(R Z5813 u56 56),Z2594,Z2594⟩,⟨Z3264,Z7034,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z7475 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1230,Z4616,Z1230,Z1230⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5318 u22 22),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2792,(R (R Z6327 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u71 Z333 71),Z3754,Z7762,(R u71 Z333 71)⟩,⟨(R u27 Z1401 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2330,(R Z5449 u22 22),Z2330,Z2330⟩,⟨(R u121 Z2939 121),(R Z6723 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4028 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1552,(R Z4992 u36 36),Z1552,Z1552⟩,⟨Z2438,Z5684,Z2438,Z2438⟩,⟨Z3173,Z6920,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z973 91),(R Z4324 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5129,Z1765,Z1765⟩,⟨Z2639,(R Z5853 u56 56),Z2639,Z2639⟩,⟨Z3295,Z7338,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,Z7646,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1246,(R Z4680 u56 56),Z1246,Z1246⟩,⟨(R u74 Z2152 74),Z5360,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2829 u56 56),(R (R Z6346 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3813,(R Z7805 u104 104),(R u1 Z417 1)⟩,⟨(R u21 Z1455 21),(R Z4858 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2365,(R (R Z5471 u22 22) u36 36),Z2365,Z2365⟩,⟨(R u121 Z2973 121),(R (R Z6783 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4104,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1590 91),Z5026,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z5736,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3197,Z6978,Z3197,Z3197⟩⟩,⟨⟨Z1008,Z4412,Z1008,Z1008⟩,⟨(R (R Z1866 u104 104) u108 108),Z5163,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2676,(R Z6000 u104 104),Z2676,Z2676⟩,⟨Z3311,(R Z7376 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z172,Z3637,Z7680,Z172⟩,⟨Z1307,(R (R Z4753 u8 8) u22 22),Z1307,Z1307⟩,⟨(R Z2221 u108 108),(R Z5381 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2854,Z6552,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z498 74),Z3860,Z7839,(R u74 Z498 74)⟩,⟨Z1507,(R Z4892 u8 8),Z1507,Z1507⟩,⟨Z2388,(R Z5492 u22 22),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6834,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,(R Z4176 u56 56),Z706,Z706⟩,⟨Z1643,Z5066,Z1643,Z1643⟩,⟨(R u18 Z2560 18),(R Z5772 u36 36),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3233,Z7006,Z3233,Z3233⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z4496,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1894 101),(R Z5187 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2692,Z6088,Z2692,Z2692⟩,⟨Z3359,(R (R Z7433 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7456 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u71 Z1184 71),(R Z4568 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1972 37),Z5277,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R (R Z6310 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3696,(R Z7743 u104 104),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R (R Z4800 u8 8) u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2299,(R (R Z5421 u22 22) u36 36),Z2299,Z2299⟩,⟨(R u57 Z2915 57),Z6655,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3984 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1540,(R Z4955 u22 22),Z1540,Z1540⟩,⟨Z2425,Z5593,Z2425,Z2425⟩,⟨(R u121 Z3136 121),Z6871,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u18 Z898 18),Z4284,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5095 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2613,Z5820,Z2613,Z2613⟩,⟨Z3270,(R (R Z7297 u16 16) u80 80),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R (R Z7479 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1234,(R Z4636 u56 56),Z1234,Z1234⟩,⟨Z2086,(R Z5324 u22 22),Z2086,Z2086⟩,⟨Z2797,(R (R Z6331 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u71 Z346 71),Z3783,(R Z7772 u104 104),(R u71 Z346 71)⟩,⟨(R u91 Z1421 91),(R Z4838 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z5454 u22 22) u36 36),Z2342,Z2342⟩,⟨(R u121 Z2943 121),Z6728,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z628,(R Z4040 u8 8),Z628,Z628⟩,⟨(R u27 Z1559 27),Z4997,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2446 44),Z5691,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3179,(R (R Z6936 u16 16) u80 80),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z982 91),(R Z4344 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,(R Z5134 u56 56),Z1799,Z1799⟩,⟨Z2645,(R Z5869 u56 56),Z2645,Z2645⟩,⟨Z3299,Z7349,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3598,(R Z7652 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1250,(R Z4696 u56 56),Z1250,Z1250⟩,⟨(R u74 Z2163 74),Z5366,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2834,(R Z6464 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3818,(R Z7809 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1476,(R (R Z4866 u8 8) u36 36),Z1476,Z1476⟩,⟨Z2371,(R Z5475 u22 22),Z2371,Z2371⟩,⟨(R u121 Z2977 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4120,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1597 91),(R Z5032 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R Z5748 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3201,Z6988,Z3201,Z3201⟩⟩,⟨⟨Z1032,(R Z4432 u36 36),Z1032,Z1032⟩,⟨(R (R Z1870 u104 104) u108 108),Z5172,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2680,(R (R Z6041 u16 16) u80 80),Z2680,Z2680⟩,⟨Z3315,Z7389,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z181,Z3644,Z7692,Z181⟩,⟨(R u74 Z1349 74),(R (R Z4764 u8 8) u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2227 44),Z5387,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2858,Z6564,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z502 74),Z3866,Z7850,(R u74 Z502 74)⟩,⟨Z1516,(R Z4903 u8 8),Z1516,Z1516⟩,⟨Z2398,(R (R Z5503 u22 22) u56 56),Z2398,Z2398⟩,⟨(R u44 Z3069 44),Z6842,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4196 u22 22),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1653 u80 80),Z5076,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2570,(R Z5777 u36 36),Z2570,Z2570⟩,⟨Z3240,(R Z7012 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z1141,Z4512,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z5191,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2696,(R (R Z6233 u16 16) u80 80),Z2696,Z2696⟩,⟨Z3376,(R (R Z7438 u16 16) u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R (R Z7460 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1201,(R Z4584 u36 36),Z1201,Z1201⟩,⟨(R u101 Z1998 101),Z5293,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6314 u16 16) u80 80),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z293,Z3729,(R Z7747 u104 104),Z293⟩,⟨(R u91 Z1393 91),(R (R Z4804 u8 8) u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),(R Z5436 u22 22),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2930 121),Z6664,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4000 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1544,(R Z4963 u22 22),Z1544,Z1544⟩,⟨Z2430,Z5625,Z2430,Z2430⟩,⟨(R u121 Z3143 121),Z6875,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z936,Z4296,Z936,Z936⟩,⟨Z1749,(R Z5100 u22 22),Z1749,Z1749⟩,⟨Z2621,Z5844,Z2621,Z2621⟩,⟨Z3277,(R (R Z7302 u16 16) u80 80),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R (R Z7483 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1238,Z4652,Z1238,Z1238⟩,⟨(R u121 Z2106 121),Z5341,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2802,(R (R Z6336 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3789,Z7784,(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1425 91),(R Z4843 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R Z5463 u22 22),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2947 57),Z6767,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4060,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1566 27),Z5005,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z5705,Z2464,Z2464⟩,⟨Z3186,(R (R Z6941 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨Z995,(R Z4360 u22 22),Z995,Z995⟩,⟨Z1814,Z5145,Z1814,Z1814⟩,⟨Z2651,Z5956,Z2651,Z2651⟩,⟨Z3303,Z7364,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7661 u104 104),(R u65 Z130 65)⟩,⟨Z1254,(R Z4712 u56 56),Z1254,Z1254⟩,⟨(R u44 Z2179 44),Z5372,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2840,Z6522,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z486 74),Z3825,(R Z7813 u104 104),(R u74 Z486 74)⟩,⟨Z1496,(R Z4878 u8 8),Z1496,Z1496⟩,⟨Z2377,(R Z5481 u22 22),Z2377,Z2377⟩,⟨(R u121 Z2981 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,(R Z4152 u36 36),Z681,Z681⟩,⟨Z1617,Z5036,Z1617,Z1617⟩,⟨(R u18 Z2545 18),(R Z5759 u36 36),(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨Z3205,Z6995,Z3205,Z3205⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4456 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1882 37),Z5176,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2684,Z6062,Z2684,Z2684⟩,⟨Z3322,(R (R Z7424 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z186,Z3651,Z7700,Z186⟩,⟨(R u27 Z1371 27),(R Z4776 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2235 44),Z5394,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2890,Z6592,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z508 74),Z3875,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1527,Z4913,Z1527,Z1527⟩,⟨Z2406,(R Z5508 u22 22),Z2406,Z2406⟩,⟨(R Z3099 u108 108),Z6846,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R Z1657 u80 80),Z5081,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2581,(R (R Z5784 u36 36) u56 56),Z2581,Z2581⟩,⟨Z3251,Z7024,Z3251,Z3251⟩⟩,⟨⟨(R Z1145 u85 85),Z4527,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1937 101),Z5205,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2700,Z6254,Z2700,Z2700⟩,⟨Z3441,(R (R Z7442 u16 16) u80 80),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3525,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4600,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5313 u22 22),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2784,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z297 u69 69),Z3746,Z7757,(R Z297 u69 69)⟩,⟨(R u27 Z1397 27),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R (R Z5444 u22 22) u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,(R Z4016 u8 8),Z565,Z565⟩,⟨Z1548,Z4979,Z1548,Z1548⟩,⟨Z2434,(R Z5659 u56 56),Z2434,Z2434⟩,⟨Z3155,Z6879,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z964 91),Z4308,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1760,Z5112,Z1760,Z1760⟩,⟨Z2627,(R Z5849 u56 56),Z2627,Z2627⟩,⟨Z3291,(R (R Z7306 u16 16) u80 80),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R (R Z7487 u16 16) u80 80),Z88⟩,⟨Z1242,Z4664,Z1242,Z1242⟩,⟨Z2122,Z5356,Z2122,Z2122⟩,⟨Z2806,(R (R Z6340 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u71 Z385 71),Z3799,Z7789,(R u71 Z385 71)⟩,⟨(R u91 Z1429 91),(R Z4853 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,(R (R Z5467 u22 22) u36 36),Z2356,Z2356⟩,⟨(R u57 Z2951 57),Z6776,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,⟨(R u91 Z1580 91),(R Z5018 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5728 u56 56),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3193,(R (R Z6945 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨(R u18 Z1001 18),(R Z4384 u36 36),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1848,(R Z5154 u36 36),Z1848,Z1848⟩,⟨(R (R Z2672 u36 36) u56 56),Z5988,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3307,(R Z7371 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3620,(R Z7665 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4728,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,(R Z5377 u36 36),Z2214,Z2214⟩,⟨Z2847,(R Z6540 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z492 74),Z3841,Z7834,(R u74 Z492 74)⟩,⟨Z1501,(R (R Z4885 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2381,(R Z5488 u22 22),Z2381,Z2381⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6827,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4164,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1631 u16 16),Z5054,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u18 Z2554 18),(R Z5765 u36 36),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3209,Z6999,Z3209,Z3209⟩⟩,⟨⟨(R Z1041 u82 82),Z4472,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1889 101),Z5180,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2688,(R Z6071 u104 104),Z2688,Z2688⟩,⟨Z3351,(R (R Z7429 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z190,Z3666,Z7724,Z190⟩,⟨(R u91 Z1380 91),(R Z4786 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5401,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2898,(R Z6614 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1531,Z4928,Z1531,Z1531⟩,⟨Z2412,Z5529,Z2412,Z2412⟩,⟨(R Z3103 u108 108),Z6853,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u71 Z761 71),Z4252,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5085,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2590 u82 82),Z5799,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3259,Z7029,Z3259,Z3259⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4539 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1941 101),(R (R Z5218 u22 22) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6286,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3451,(R (R Z7447 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40318 ok40318)
