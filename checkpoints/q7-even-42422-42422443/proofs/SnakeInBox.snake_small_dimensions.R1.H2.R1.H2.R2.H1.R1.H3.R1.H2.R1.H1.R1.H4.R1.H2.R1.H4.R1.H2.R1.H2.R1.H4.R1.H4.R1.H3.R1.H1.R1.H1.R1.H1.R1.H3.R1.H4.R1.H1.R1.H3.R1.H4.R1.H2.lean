import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s20582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999474738790440) (lf 57349) (lf 57349)) (node (lf 1564851) (lf 127550328635443) (lf 1564851) (lf 1564851)) (node (lf 9076870068535266164902) (lf 1153049056546455644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424553)) (node (node (lf 1482905) (lf 8265105198911463276568) (lf 1482905) (lf 1482905)) (node (lf 1581121) (lf 1044909887320719368) (lf 1581121) (lf 1581121)) (lf 140203907735787) (lf 3195245)) (node (node (lf 12148088995) (lf 8486511174787770613804) (lf 12148088995) (lf 12148088995)) (node (lf 6375989319) (lf 1071986461069115404) (lf 6375989319) (lf 6375989319)) (lf 991351) (lf 131954482855966)) (node (node (lf 1433647) (lf 1117019164847833190) (lf 1433647) (lf 1433647)) (node (lf 69825498701911) (lf 6174670908) (lf 69825498701911) (lf 69825498701911)) (lf 2105473) (lf 125357748478052))) (node (node (node (lf 1335435) (lf 131953476108340) (lf 1335435) (lf 1335435)) (node (lf 3825541145) (lf 135802974339142) (lf 3825541145) (lf 3825541145)) (lf 136904835899593) (lf 3359031)) (node (node (lf 14429642887) (lf 9150395800859894513704) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 891809487940616204) (lf 1728707) (lf 1728707)) (lf 141303419363561) (lf 3473785)) (node (node (lf 6912548903) (lf 7084387492795500675124) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 129749620490266) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664) (lf 1026915282369413164)) (node (node (lf 1450033) (lf 1117024664419237990) (lf 1450033) (lf 1450033)) (node (lf 8265145767599913156766) (lf 140746078945348) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002305) (lf 1135023667417153620))) (node (node (node (lf 13355786375) (lf 125357748519012) (lf 13355786375) (lf 13355786375)) (node (lf 16778748082) (lf 74772159496200) (lf 16778748082) (lf 16778748082)) (lf 16846266603) (lf 3260741)) (node (node (lf 10404369013426501148690) (lf 9371954888128416448552) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 128106595147913) (lf 108856349327372) (lf 128106595147913) (lf 128106595147913)) (lf 2007251) (lf 94567664803884)) (node (node (lf 11342766217) (lf 1135039059975962682) (lf 11342766217) (lf 11342766217)) (node (lf 122609976533143) (lf 1071953475719954480) (lf 122609976533143) (lf 122609976533143)) (lf 16846119099) (lf 1135014320561684532)) (node (node (lf 132504104607917) (lf 12013043724) (lf 132504104607917) (lf 132504104607917)) (node (lf 17248821471) (lf 1062958370958999622) (lf 17248821471) (lf 17248821471)) (lf 9482770504547611443392) (lf 1135030264486920288))) (node (node (node (lf 17985282052) (lf 138554572406908) (lf 17985282052) (lf 17985282052)) (node (lf 8523358271) (lf 74772965195784) (lf 8523358271) (lf 8523358271)) (lf 139104396091565) (lf 3178845)) (node (node (lf 1581209) (lf 1080966176693501996) (lf 1581209) (lf 1581209)) (node (lf 1679499) (lf 122052099571724) (lf 1679499) (lf 1679499)) (lf 8389566565) (lf 138551552508028)) (node (node (lf 1342130966160048162) (lf 9298276011418640646208) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794139) (lf 1153018270220779568) (lf 1794139) (lf 1794139)) (lf 140754468897004) (lf 1008911878976176192)) (node (node (lf 1482931) (lf 12013043738) (lf 1482931) (lf 1482931)) (node (lf 1892455) (lf 140746079043664) (lf 1892455) (lf 1892455)) (lf 3293453) (lf 139654083993726)))) (node (node (node (node (lf 155655) (lf 864785696119324716) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 108856349327411) (lf 1564823) (lf 1564823)) (node (lf 57731273498665) (lf 8781713150650979549278) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 116560313385106) (lf 9297915704756752678942) (lf 116560313385106) (lf 116560313385106)) (node (lf 11806208975238779568176) (lf 96760244682764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735727) (lf 3162479)) (node (node (lf 15369412771) (lf 8486529189186280128556) (lf 15369412771) (lf 15369412771)) (node (lf 778319) (lf 96761587040282) (lf 778319) (lf 778319)) (lf 2040055) (lf 878297596123529256)) (node (node (lf 385063) (lf 8265105231896812109908) (lf 385063) (lf 385063)) (node (lf 69825364418591) (lf 108857020432452) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808609) (lf 16107765955))) (node (node (node (lf 873787397950750854) (lf 1008908580776837178) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416622745) (lf 7986708560) (lf 12416622745) (lf 12416622745)) (lf 132506789159081) (lf 3506487)) (node (node (lf 1261038683667218440) (lf 8264979106917989695528) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1459221259480481796) (lf 1044931877552914444) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507057856689) (lf 3416479)) (node (node (lf 11745419427) (lf 8265006135112823734324) (lf 11745419427) (lf 11745419427)) (node (lf 8043744303020015894674) (lf 129749620588570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523849851) (lf 878307492130979886)) (node (node (lf 35737416605737) (lf 98415417589768) (lf 35737416605737) (lf 35737416605737)) (node (lf 9371950412022486253726) (lf 130849266434116) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904001) (lf 1117010368419266646))) (node (node (node (lf 1122313) (lf 138551888052348) (lf 1122313) (lf 1122313)) (node (lf 33539064504365) (lf 1071931485486940168) (lf 33539064504365) (lf 33539064504365)) (lf 68726792478821) (lf 3211591)) (node (node (lf 6375596059) (lf 9298275998224501112872) (lf 6375596059) (lf 6375596059)) (node (lf 127556839325832) (lf 127550328700940) (lf 127556839325832) (lf 127556839325832)) (lf 2023603) (lf 105562781081664)) (node (node (lf 15637815465) (lf 131954818678848) (lf 15637815465) (lf 15637815465)) (node (lf 1108007568553853078) (lf 8191246178216592326704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889492573) (lf 954865384912748602)) (node (node (lf 132503030800529) (lf 135802974158860) (lf 132503030800529) (lf 132503030800529)) (node (lf 15504007331) (lf 1044943972181180486) (lf 15504007331) (lf 15504007331)) (lf 3326211) (lf 131956697751652))) (node (node (node (lf 148439304486918) (lf 1144052853481914492) (lf 148439304486918) (lf 148439304486918)) (node (lf 8523341855) (lf 74772159954952) (lf 8523341855) (lf 8523341855)) (lf 130307497500845) (lf 3342685)) (node (node (lf 1843393) (lf 8486367059599694495788) (lf 1843393) (lf 1843393)) (node (lf 1695883) (lf 140746078945292) (lf 1695883) (lf 1695883)) (lf 7852564533) (lf 109964250251288)) (node (node (lf 4094042157) (lf 1008923977697722454) (lf 4094042157) (lf 4094042157)) (node (lf 6376087579) (lf 9445732861622180626480) (lf 6376087579) (lf 6376087579)) (lf 115457138711701987074490430) (lf 131954281373760)) (node (node (lf 1482805) (lf 98418102501424) (lf 1482805) (lf 1482805)) (node (lf 108203214782563847118798886) (lf 1062977062656868432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303) (lf 1144050654123114616)))) (node (node (node (node (lf 548883) (lf 1116987275252531244) (lf 548883) (lf 548883)) (node (lf 9076653869361316282518) (lf 12013240388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 128108608659625) (lf 3211569)) (node (node (lf 5838725143) (lf 8412490009113151242280) (lf 5838725143) (lf 5838725143)) (node (lf 17248559295) (lf 6174228492) (lf 17248559295) (lf 17248559295)) (lf 9372026984762366017710) (lf 3342703)) (node (node (lf 15369412781) (lf 9372062976718496792620) (lf 15369412781) (lf 15369412781)) (node (lf 16040845519) (lf 108856349327386) (lf 16040845519) (lf 16040845519)) (lf 2039929) (lf 131954482937896)) (node (node (lf 131403519221927) (lf 1117024664016584800) (lf 131403519221927) (lf 131403519221927)) (node (lf 140202833862871) (lf 1062958370958917700) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849) (lf 138551888470140))) (node (node (node (lf 1105927) (lf 1144016569598197818) (lf 1105927) (lf 1105927)) (node (lf 16711688377) (lf 140746078945331) (lf 16711688377) (lf 16711688377)) (lf 9150666052578913616040) (lf 3375425)) (node (node (lf 1253513) (lf 1080969474959999016) (lf 1253513) (lf 1253513)) (node (lf 127008023060679) (lf 4563894284) (lf 127008023060679) (lf 127008023060679)) (lf 1153054011731837104) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 9298276004821570879540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16376307922) (lf 1062946276330930224) (lf 16376307922) (lf 16376307922)) (lf 17114833147) (lf 1116999921649516590)) (node (node (lf 1369129474381414440) (lf 98415418146824) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 70925010329693) (lf 1062977062656868420) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686273) (lf 1026943873429831776))) (node (node (node (lf 110511187435657) (lf 131955757809750) (lf 110511187435657) (lf 110511187435657)) (node (lf 68723839311925) (lf 1071931485487054856) (lf 68723839311925) (lf 68723839311925)) (lf 1639378441399517228) (lf 3260747)) (node (node (lf 122058542669974) (lf 9371729710346070769708) (lf 122058542669974) (lf 122058542669974)) (node (lf 745539) (lf 108857020432396) (lf 745539) (lf 745539)) (lf 1859795) (lf 116557897359444)) (node (node (lf 128105521225897) (lf 1080987068756918336) (lf 128105521225897) (lf 128105521225897)) (node (lf 5839167513) (lf 1044931877553176624) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658419772) (lf 1116999922454822970)) (node (node (lf 8855234388183685070992) (lf 6174433292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64328477483077) (lf 8560289158177139441734) (lf 64328477483077) (lf 64328477483077)) (lf 3178761) (lf 1144039659006836836))) (node (node (node (lf 11812348040) (lf 9150359763266782461976) (lf 11812348040) (lf 11812348040)) (node (lf 17114341567) (lf 1152996279988027400) (lf 17114341567) (lf 17114341567)) (lf 8855504637150434525356) (lf 3391845)) (node (node (lf 15101075601) (lf 9371810775139363586092) (lf 15101075601) (lf 15101075601)) (node (lf 1794187) (lf 130849266434060) (lf 1794187) (lf 1794187)) (lf 16712114389) (lf 1008913529116033048)) (node (node (lf 7315365933) (lf 1135030264822464608) (lf 7315365933) (lf 7315365933)) (node (lf 137453853434066) (lf 127550328700988) (lf 137453853434066) (lf 137453853434066)) (lf 141304358887615) (lf 1135012668542779456)) (node (node (lf 1515701) (lf 1044933531652653104) (lf 1515701) (lf 1515701)) (node (lf 131407277777095) (lf 1153051255569743952) (lf 131407277777095) (lf 131407277777095)) (lf 3490073) (lf 1008889889079164952)))) (node (node (node (node (lf 1204359) (lf 837768496401563700) (lf 1204359) (lf 1204359)) (node (lf 8120639541) (lf 135805524607044) (lf 8120639541) (lf 8120639541)) (lf 136904835915945) (lf 3375413)) (node (node (lf 10671546515) (lf 9150368779262130241576) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119024) (lf 130849265893388) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9372022478413690945710) (lf 3252619)) (node (node (lf 125356406571170) (lf 900825490267832366) (lf 125356406571170) (lf 125356406571170)) (node (lf 184724396580942) (lf 108857020432410) (lf 184724396580942) (lf 184724396580942)) (lf 136905641238713) (lf 864785695783780396)) (node (node (lf 130853696299174) (lf 9372063005305799114848) (lf 130853696299174) (lf 130853696299174)) (node (lf 140202699612375) (lf 122052099571780) (lf 140202699612375) (lf 140202699612375)) (lf 14167680482238421270592) (lf 1008922877850550356))) (node (node (node (lf 319495) (lf 1116998270368809024) (lf 319495) (lf 319495)) (node (lf 4094124059) (lf 74768535617544) (lf 4094124059) (lf 4094124059)) (lf 909419) (lf 3547567)) (node (node (lf 50031738740763) (lf 131954818482216) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486466157489772093634) (lf 122052099407884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 111830139851395718072385586) (lf 3309953)) (node (node (lf 10920940896786848227366) (lf 9298023806540972556346) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 52232641372183) (lf 96763197816880) (lf 52232641372183) (lf 52232641372183)) (lf 17114816747) (lf 1026919680415924276)) (node (node (lf 132503030849705) (lf 1071955126732570632) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510321745) (lf 1153052355081388100) (lf 6510321745) (lf 6510321745)) (lf 141303419248833) (lf 131956429316192))) (node (node (node (lf 900803498022609030) (lf 1135030261064368224) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11658900736126696767532) (lf 8707655911099364409352) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 139104396091621) (lf 3211601)) (node (node (lf 1843359) (lf 8264952087519248678956) (lf 1843359) (lf 1843359)) (node (lf 1695949) (lf 1062958370958917644) (lf 1695949) (lf 1695949)) (lf 2007157) (lf 16107307147)) (node (node (lf 7181033517) (lf 1080989267780206656) (lf 7181033517) (lf 7181033517)) (node (lf 8120967253) (lf 999895880608481328) (lf 8120967253) (lf 8120967253)) (lf 1153060609606975724) (lf 109964048818240)) (node (node (lf 434227) (lf 129754385448972) (lf 434227) (lf 434227)) (node (lf 15906709733) (lf 122052099670096) (lf 15906709733) (lf 15906709733)) (lf 3178765) (lf 136355549110392))) (node (node (node (lf 12147957907) (lf 1144024266716463128) (lf 12147957907) (lf 12147957907)) (node (lf 12819226783) (lf 1044909887320621064) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 3424615)) (node (node (lf 811043) (lf 1135017068803883052) (lf 811043) (lf 811043)) (node (lf 5436465223) (lf 1071978764487606284) (lf 5436465223) (lf 5436465223)) (lf 16980549813) (lf 1116999920173121560)) (node (node (lf 59926672416781) (lf 1117018065336205412) (lf 59926672416781) (lf 59926672416781)) (node (lf 1567320846489067610) (lf 108857020432444) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 140203773386943) (lf 116561655455828)) (node (node (lf 1564857) (lf 1153018270221000752) (lf 1564857) (lf 1564857)) (node (lf 131407143297191) (lf 1071978764487606364) (lf 131407143297191) (lf 131407143297191)) (lf 3293467) (lf 1144001176435408926))))) (node (node (node (node (node (lf 155653) (lf 783720902826508332) (lf 155653) (lf 155653)) (node (lf 1466535) (lf 127551335628860) (lf 1466535) (lf 1466535)) (node (lf 9076870067985174806694) (lf 1071986461069115484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321)) (node (node (lf 1745049) (lf 9150548914451132366872) (lf 1745049) (lf 1745049)) (node (lf 35738356260913) (lf 1062924286098636808) (lf 35738356260913) (lf 35738356260913)) (lf 140203907735783) (lf 3244397)) (node (node (lf 15369314467) (lf 1080987067414741036) (lf 15369314467) (lf 15369314467)) (node (lf 7449731143) (lf 1153051255569743884) (lf 7449731143) (lf 7449731143)) (lf 1040503) (lf 1116999920575774750)) (node (node (lf 401455) (lf 136355549610104) (lf 401455) (lf 401455)) (node (lf 53332690001951) (lf 140746078945340) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841401) (lf 125357748936804))) (node (node (node (lf 1335443) (lf 1135006071808557108) (lf 1335443) (lf 1335443)) (node (lf 8120639529) (lf 1112511167039520838) (lf 8120639529) (lf 8120639529)) (lf 136904835899561) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 9297969753449839362088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1859779) (lf 96762392346636) (lf 1859779) (lf 1859779)) (lf 132507192074417) (lf 3187075)) (node (node (lf 6912598055) (lf 8264979113515059462196) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 130849266335770) (lf 14698586323) (lf 14698586323)) (lf 1121531563521933496) (lf 131952939196460)) (node (node (lf 26941189365801) (lf 1135043461646352504) (lf 26941189365801) (lf 26941189365801)) (node (lf 9371954918371161194654) (lf 122052099670084) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358969585) (lf 1008923977362178134))) (node (node (node (lf 13355901063) (lf 126457260146790) (lf 13355901063) (lf 13355901063)) (node (lf 35738222026805) (lf 74772964802568) (lf 35738222026805) (lf 35738222026805)) (lf 16040943843) (lf 3293509)) (node (node (lf 1302559) (lf 1080989266169593896) (lf 1302559) (lf 1302559)) (node (lf 15570903238) (lf 5369266188) (lf 15570903238) (lf 15570903238)) (lf 2007219) (lf 95667176431662)) (node (node (lf 15637749927) (lf 9298276008120105762874) (lf 15637749927) (lf 15637749927)) (node (lf 1108007568553951430) (lf 1153018270220582960) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372081034554964132026) (lf 1144021519816441908)) (node (node (lf 132503030833297) (lf 7986511884) (lf 132503030833297) (lf 132503030833297)) (node (lf 17181712606) (lf 1071965570347958342) (lf 17181712606) (lf 17181712606)) (lf 9482761497348356702400) (lf 1144037459983581280))) (node (node (node (lf 147337511018500) (lf 139654084034686) (lf 147337511018500) (lf 147337511018500)) (node (lf 4228341807) (lf 1044909887320457224) (lf 4228341807) (lf 4228341807)) (lf 132507057627309) (lf 3195229)) (node (node (lf 1843353) (lf 9297996777246626889772) (lf 1843353) (lf 1843353)) (node (lf 1695939) (lf 127550328799244) (lf 1695939) (lf 1695939)) (lf 8389566549) (lf 139647641542782)) (node (node (lf 1342130966965370924) (lf 1008922878186094676) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376104027) (lf 8560289146082511536176) (lf 6376104027) (lf 6376104027)) (lf 2089087) (lf 1008913531800387648)) (node (node (lf 1532083) (lf 12013142042) (lf 1532083) (lf 1532083)) (node (lf 57731273482311) (lf 1062971565098647632) (lf 57731273482311) (lf 57731273482311)) (lf 3326221) (lf 139654084452478)))) (node (node (node (node (lf 286727) (lf 109962706681900) (lf 286727) (lf 286727)) (node (lf 2023615) (lf 108863664209988) (lf 2023615) (lf 2023615)) (lf 66527500754985) (lf 3309867)) (node (node (lf 1237015) (lf 6420241649148895789096) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 4563615756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203773452495) (lf 3211631)) (node (node (lf 12148121769) (lf 9150611975841031946284) (lf 12148121769) (lf 12148121769)) (node (lf 909391) (lf 96762392346650) (lf 909391) (lf 909391)) (lf 2089207) (lf 878307491728326696)) (node (node (lf 909359) (lf 9150548947436481200212) (lf 909359) (lf 909359)) (node (lf 105785658228184424664186958) (lf 108857825738820) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808577) (lf 136352864755832))) (node (node (node (lf 872488965) (lf 131953878761530) (lf 872488965) (lf 872488965)) (node (lf 16711622837) (lf 127555362160720) (lf 16711622837) (lf 16711622837)) (lf 136904835670185) (lf 3178813)) (node (node (lf 1253527) (lf 9150422822457658785832) (lf 1253527) (lf 1253527)) (node (lf 1630279) (lf 1062946276330831884) (lf 1630279) (lf 1630279)) (lf 141303419347121) (lf 3539325)) (node (node (lf 15503515811) (lf 1080969475765305396) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 1153049056546455578) (lf 1744981) (lf 1744981)) (lf 8389615675) (lf 1026916381881040942)) (node (node (lf 1369121227842879528) (lf 806241099449761800) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1843297) (lf 1044957166320730180) (lf 1843297) (lf 1843297)) (lf 141304224751857) (lf 1135024766928781398))) (node (node (node (lf 1188963496369373188) (lf 139651399680126) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 68723570860085) (lf 1152996279987568648) (lf 68723570860085) (lf 68723570860085)) (lf 68726792429613) (lf 3227975)) (node (node (lf 10551960982613777399830) (lf 9372080988917983051816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15570903176) (lf 129749620391948) (lf 15570903176) (lf 15570903176)) (lf 2056419) (lf 107215269789760)) (node (node (lf 12416524425) (lf 1117002671636545600) (lf 12416524425) (lf 12416524425)) (node (lf 9076798001593970114710) (lf 8560181059691454447664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889492541) (lf 1008908580441292858)) (node (node (lf 132504104607889) (lf 5369126924) (lf 132504104607889) (lf 132504104607889)) (node (lf 8634112179769926238370) (lf 1062958370959097926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3514795) (lf 1117018061242564708))) (node (node (node (lf 148439304617990) (lf 6641584554839210524696) (lf 148439304617990) (lf 148439304617990)) (node (lf 12953575611) (lf 74772965261320) (lf 12953575611) (lf 12953575611)) (lf 139104127393965) (lf 3162463)) (node (node (lf 12953264273) (lf 1080969475228434476) (lf 12953264273) (lf 12953264273)) (node (lf 1794243) (lf 122052099670028) (lf 1794243) (lf 1794243)) (lf 7852433461) (lf 954870333587488792)) (node (node (lf 3288702989) (lf 1117010368754810966) (lf 3288702989) (lf 3288702989)) (node (lf 8255135771) (lf 108856349327420) (lf 8255135771) (lf 8255135771)) (lf 141304358985967) (lf 131954483134528)) (node (node (lf 11363716799950966136882) (lf 96763197677616) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 108203214755541699262988326) (lf 1071984262045827152) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260687) (lf 1144050657881211000)))) (node (node (node (node (lf 548899) (lf 1135001673762045996) (lf 548899) (lf 548899)) (node (lf 4362543157) (lf 129749620391987) (lf 4362543157) (lf 4362543157)) (lf 136905372803303) (lf 3260721)) (node (node (lf 10268893331) (lf 7084333443002902364200) (lf 10268893331) (lf 10268893331)) (node (lf 12953526449) (lf 122052099129356) (lf 12953526449) (lf 12953526449)) (lf 8855513644349823500462) (lf 3482023)) (node (node (lf 98967590600866) (lf 9372080991117006307372) (lf 98967590600866) (lf 98967590600866)) (node (lf 184724396580942) (lf 5369266202) (lf 184724396580942) (lf 184724396580942)) (lf 8658034793) (lf 1116999921246863400)) (node (node (lf 131404458762415) (lf 1135039062526099552) (lf 131404458762415) (lf 131404458762415)) (node (lf 123710025162911) (lf 1071965570347876420) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241) (lf 139651400097918))) (node (node (node (lf 73735) (lf 109964048859200) (lf 73735) (lf 73735)) (node (lf 16711622825) (lf 140749501890640) (lf 16711622825) (lf 16711622825)) (lf 1925227) (lf 3408193)) (node (node (lf 1515673) (lf 9298023796645367906344) (lf 1515673) (lf 1515673)) (node (lf 118210990497927) (lf 108856349261836) (lf 118210990497927) (lf 118210990497927)) (lf 1153054011731804336) (lf 3441023)) (node (node (lf 1384489) (lf 900825491073138746) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 1153018270220517424) (lf 1761367) (lf 1761367)) (lf 16980599019) (lf 1135014320159031342)) (node (node (lf 106114751783085) (lf 135798813491208) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338129) (lf 1071984262045827140) (lf 6510338129) (lf 6510338129)) (lf 141303956250849) (lf 1035951068926492768))) (node (node (node (lf 110512261177481) (lf 1144031962760986710) (lf 110512261177481) (lf 110512261177481)) (node (lf 68723839311917) (lf 792708306576998408) (lf 68723839311917) (lf 68723839311917)) (lf 13429788191944845590572) (lf 3293515)) (node (node (lf 1302681) (lf 6862999537914772619308) (lf 1302681) (lf 1302681)) (node (lf 876611) (lf 108857825738764) (lf 876611) (lf 876611)) (lf 1859763) (lf 123154967126112)) (node (node (lf 128104984289417) (lf 9150593972437638709312) (lf 128104984289417) (lf 128104984289417)) (node (lf 8120967255) (lf 1062946276331094064) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658288700) (lf 1135009370007896122)) (node (node (lf 8855301943827497320592) (lf 12013240332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13134604257418583777378) (lf 8707863110767084290118) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3211529) (lf 131956831969382))) (node (node (node (lf 1237139) (lf 963880281621315608) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 8560181037701221892104) (lf 12819325103) (lf 12819325103)) (lf 9298240007368015970476) (lf 3457381)) (node (node (lf 1008911880251703440) (lf 1008916279237279788) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1925259) (lf 140746079043596) (lf 1925259) (lf 1925259)) (lf 16712114357) (lf 1026904287253135384)) (node (node (lf 7315234829) (lf 1144037464077221984) (lf 7315234829) (lf 7315234829)) (node (lf 68725987057749) (lf 129749620391996) (lf 68725987057749) (lf 68725987057749)) (lf 141304358756543) (lf 1135014321366990912)) (node (node (lf 2007221) (lf 1062947930162167856) (lf 2007221) (lf 2007221)) (node (lf 131407277777063) (lf 1153052355081388112) (lf 131407277777063) (lf 131407277777063)) (lf 3162395) (lf 131951597060120)))) (node (node (node (node (lf 1335431) (lf 864790094165835828) (lf 1335431) (lf 1335431)) (node (lf 4362543145) (lf 130853897093188) (lf 4362543145) (lf 4362543145)) (lf 128108608430249) (lf 3391797)) (node (node (lf 14429642899) (lf 6862999535715749363752) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 140746078502924) (lf 565315) (lf 565315)) (lf 132507192107241) (lf 3375481)) (node (node (lf 125356406571176) (lf 1008916279371497518) (lf 125356406571176) (lf 125356406571176)) (node (lf 184724396580942) (lf 108857825738778) (lf 184724396580942) (lf 184724396580942)) (lf 141303956185273) (lf 109962706640940)) (node (node (lf 130854635831471) (lf 9372081019704308629600) (lf 130854635831471) (lf 130854635831471)) (node (lf 140202699612319) (lf 127550328799300) (lf 140202699612319) (lf 140202699612319)) (lf 14167680481138641207360) (lf 1026937272601968724))) (node (node (node (lf 581639) (lf 1135012668878323776) (lf 581639) (lf 581639)) (node (lf 12752216242) (lf 792708304429219848) (lf 12752216242) (lf 12752216242)) (lf 1007723) (lf 3178821)) (node (node (lf 1270064574955216914) (lf 1117002670025932840) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 7896134315035445444742) (lf 127550328635404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023669) (lf 83572548526104)) (node (node (lf 10920940896786378440712) (lf 131954818629690) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 122609976631495) (lf 999895880608284720) (lf 122609976631495) (lf 122609976631495)) (lf 17114816731) (lf 131953476067380)) (node (node (lf 106114751783057) (lf 98418102239244) (lf 106114751783057) (lf 106114751783057)) (node (lf 8657838173) (lf 108857825820742) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171700928) (lf 1117015862219309152))) (node (node (node (lf 900812294115631238) (lf 1144037460319125600) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362592315) (lf 8781442887394336833544) (lf 4362592315) (lf 4362592315)) (lf 132507057823949) (lf 3244369)) (node (node (lf 10671562897) (lf 9297969755648862617644) (lf 10671562897) (lf 10671562897)) (node (lf 1679555) (lf 1071965570347876364) (lf 1679555) (lf 1679555)) (lf 8389599349) (lf 136349106659448)) (node (node (lf 7181131821) (lf 1117024661869101120) (lf 7181131821) (lf 7181131821)) (node (lf 6510256153) (lf 1044931877553274928) (lf 6510256153) (lf 6510256153)) (lf 140754468946164) (lf 109964250579008)) (node (node (lf 483379) (lf 130853897093132) (lf 483379) (lf 483379)) (node (lf 16443580645) (lf 127550328897616) (lf 16443580645) (lf 16443580645)) (lf 3195149) (lf 136355549569144))) (node (node (node (lf 1482899) (lf 7896161310237346398232) (lf 1482899) (lf 1482899)) (node (lf 17114325167) (lf 1062924286098538504) (lf 17114325167) (lf 17114325167)) (lf 13503584176538450182222) (lf 3457383)) (node (node (lf 1368227) (lf 1144024268058640428) (lf 1368227) (lf 1368227)) (node (lf 6376005711) (lf 1153043558988234764) (lf 6376005711) (lf 6376005711)) (lf 16443547861) (lf 1135014318682636312)) (node (node (lf 59927477723149) (lf 1135032463845720164) (lf 59927477723149) (lf 59927477723149)) (node (lf 1567320846287716436) (lf 108857825738812) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9445881521099734106302) (lf 116561655914580)) (node (node (lf 1515687) (lf 12013043772) (lf 1515687) (lf 1515687)) (node (lf 9076870068535266394310) (lf 1153043558988234844) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440927) (lf 774711504548495400))))) (node (node (node (node (node (lf 286725) (lf 810742500590780460) (lf 286725) (lf 286725)) (node (lf 1466519) (lf 129749620326451) (lf 1466519) (lf 1466519)) (node (lf 1908841) (lf 1153052355081388124) (lf 1908841) (lf 1908841)) (lf 3522857)) (node (node (lf 14295670937) (lf 1080987066072563736) (lf 14295670937) (lf 14295670937)) (node (lf 35738222010417) (lf 1071931485487595528) (lf 35738222010417) (lf 35738222010417)) (lf 132507192058031) (lf 3309933)) (node (node (lf 12148121763) (lf 9150593961442522431532) (lf 12148121763) (lf 12148121763)) (node (lf 647239) (lf 1153052355081388044) (lf 647239) (lf 647239)) (lf 974951) (lf 1144021518340046878)) (node (node (lf 7449485359) (lf 138554572865660) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701855) (lf 129749620588604) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841377) (lf 126457260564582))) (node (node (node (lf 1597587) (lf 864793392700719162) (lf 1597587) (lf 1597587)) (node (lf 12953526453) (lf 1112516664597741638) (lf 12953526453) (lf 12953526453)) (lf 136905372803273) (lf 3424567)) (node (node (lf 1253401) (lf 7084387486198430908456) (lf 1253401) (lf 1253401)) (node (lf 1459221260487139394) (lf 96763197653004) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 141303419363505) (lf 3219847)) (node (node (lf 11745435815) (lf 1080966177230372916) (lf 11745435815) (lf 11745435815)) (node (lf 14698602707) (lf 140746078945306) (lf 14698602707) (lf 14698602707)) (lf 1153058410315186360) (lf 1135001673426501676)) (node (node (lf 35737416622125) (lf 1144050660901109880) (lf 35737416622125) (lf 35737416622125)) (node (lf 9371954918371161129118) (lf 127550328897604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969569) (lf 1026938372113596502))) (node (node (node (lf 13356032135) (lf 16107765904) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026797) (lf 999873890375270408) (lf 35738222026797) (lf 35738222026797)) (lf 16846282987) (lf 3342661)) (node (node (lf 2080595991) (lf 1080990365681238056) (lf 2080595991) (lf 2080595991)) (node (lf 13490503816) (lf 6174572556) (lf 13490503816) (lf 13490503816)) (lf 2056439) (lf 98965711314996)) (node (node (lf 12416589993) (lf 1008916280579457088) (lf 12416589993) (lf 12416589993)) (node (lf 1108007568553951382) (lf 891809488611885104) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701) (lf 864793392365174842)) (node (node (lf 106114751733905) (lf 16576446476) (lf 106114751733905) (lf 106114751733905)) (node (lf 6913040483) (lf 1153030364848586822) (lf 6913040483) (lf 6913040483)) (lf 3252619) (lf 1144037463741677664))) (node (node (node (lf 17985536013) (lf 1135043455203901560) (lf 17985536013) (lf 17985536013)) (node (lf 8523341883) (lf 1062924286098374664) (lf 8523341883) (lf 8523341883)) (lf 139104127590605) (lf 3277149)) (node (node (lf 1581201) (lf 900825490133614636) (lf 1581201) (lf 1581201)) (node (lf 1794255) (lf 129749620490252) (lf 1794255) (lf 1794255)) (lf 8389566517) (lf 878307490654584856)) (node (node (lf 1342130966965354530) (lf 131955624050772) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8255152219) (lf 8707863098672456384560) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634747966) (lf 1026926277485690944)) (node (node (lf 1466531) (lf 98418102403120) (lf 1466531) (lf 1466531)) (node (lf 61029942616135) (lf 1071978764487606352) (lf 61029942616135) (lf 61029942616135)) (lf 3162383) (lf 1135043454868357240)))) (node (node (node (node (lf 548871) (lf 1008900884195442732) (lf 548871) (lf 548871)) (node (lf 1368215) (lf 135802974158916) (lf 1368215) (lf 1368215)) (lf 66527500738601) (lf 3326251)) (node (node (lf 2080579607) (lf 7084324435803647606824) (lf 2080579607) (lf 2080579607)) (node (lf 11806492703664705568816) (lf 108856348983308) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 140203773452463) (lf 3285391)) (node (node (lf 15369347241) (lf 1135039059036438572) (lf 15369347241) (lf 15369347241)) (node (lf 14966972615) (lf 1153018270220419098) (lf 14966972615) (lf 14966972615)) (lf 2023655) (lf 109964250382376)) (node (node (lf 7449468967) (lf 9150593983432754987092) (lf 7449468967) (lf 7449468967)) (node (lf 105785658228184424664121374) (lf 999907975236206660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969) (lf 136352865214584))) (node (node (node (lf 4630585349) (lf 1116994971833925690) (lf 4630585349) (lf 4630585349)) (node (lf 12953526441) (lf 129754385449040) (lf 12953526441) (lf 12953526441)) (lf 9150666052579048063144) (lf 3309885)) (node (node (lf 10268893321) (lf 9297996775047603634216) (lf 10268893321) (lf 10268893321)) (node (lf 12027664488512300269574) (lf 1071953475719790604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419314353) (lf 3359103)) (node (node (lf 15503581351) (lf 9298023803242437673012) (lf 15503581351) (lf 15503581351)) (node (lf 6241820741) (lf 96761587138608) (lf 6241820741) (lf 6241820741)) (lf 8523833435) (lf 131953072824366)) (node (node (lf 1369129474381430828) (lf 98415418048520) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510338141) (lf 1062971565098647620) (lf 6510338141) (lf 6510338141)) (lf 141304224751841) (lf 1144031966183538774))) (node (node (node (lf 1188972292462395396) (lf 131955623592020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 68723570860077) (lf 792708304429334536) (lf 68723570860077) (lf 68723570860077)) (lf 1639378441399517284) (lf 3162443)) (node (node (lf 14966579351) (lf 9150368781461153497132) (lf 14966579351) (lf 14966579351)) (node (lf 745551) (lf 130849266237452) (lf 745551) (lf 745551)) (lf 2056403) (lf 13422952587)) (node (node (lf 15637881001) (lf 8412724209487914467392) (lf 15637881001) (lf 15637881001)) (node (lf 6510272597) (lf 96763197915184) (lf 6510272597) (lf 6510272597)) (lf 70926889361469) (lf 1026922978950807610)) (node (node (lf 7084346957107568115856) (lf 12013142028) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1876069) (lf 1071965570348056646) (lf 1876069) (lf 1876069)) (lf 3547567) (lf 1135032459752079460))) (node (node (node (lf 148439304618014) (lf 6862945483724127797272) (lf 148439304618014) (lf 148439304618014)) (node (lf 12953575599) (lf 999873890375729160) (lf 12953575599) (lf 12953575599)) (lf 9298240007368016167116) (lf 3318163)) (node (node (lf 15100747921) (lf 9150449846254446313516) (lf 15100747921) (lf 15100747921)) (node (lf 1925315) (lf 127550328897548) (lf 1925315) (lf 1925315)) (lf 16980582645) (lf 963877532842246168)) (node (node (lf 7315267629) (lf 131956429357152) (lf 7315267629) (lf 7315267629)) (node (lf 14967070931) (lf 5369266236) (lf 14967070931) (lf 14967070931)) (lf 141304358985951) (lf 1116998270033264704)) (node (node (lf 11363716799950966136882) (lf 98418102599728) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131407277777123) (lf 1153049056546455632) (lf 131407277777123) (lf 131407277777123)) (lf 3293455) (lf 1144052853146370172)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144008873016803372) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825639465) (lf 129754385449028) (lf 3825639465) (lf 3825639465)) (lf 132506789404873) (lf 3309873)) (node (node (lf 10268893319) (lf 8412499016312405999656) (lf 10268893319) (lf 10268893319)) (node (lf 17248559289) (lf 127550328356876) (lf 17248559289) (lf 17248559289)) (lf 9372026984762365821102) (lf 3359091)) (node (node (lf 125355869667490) (lf 6862999539014284247086) (lf 125355869667490) (lf 125355869667490)) (node (lf 184724396580942) (lf 129749620391962) (lf 184724396580942) (lf 184724396580942)) (lf 113643749955258445950943288) (lf 1135014319756378152)) (node (node (lf 104465417232550) (lf 1144046261780856928) (lf 104465417232550) (lf 104465417232550)) (node (lf 140202833862863) (lf 1153030364848504900) (lf 140202833862863) (lf 140202833862863)) (lf 70926620958785) (lf 963886881576763476))) (node (node (node (lf 4764803079) (lf 1008911879311720512) (lf 4764803079) (lf 4764803079)) (node (lf 16711622809) (lf 140746079264848) (lf 16711622809) (lf 16711622809)) (lf 7449976939) (lf 3440961)) (node (node (lf 12416393353) (lf 1026930677478359080) (lf 12416393353) (lf 12416393353)) (node (lf 127007083520135) (lf 5369200652) (lf 127007083520135) (lf 127007083520135)) (lf 1153054011597586608) (lf 3539327)) (node (node (lf 57728186064937) (lf 8265006138411358617658) (lf 57728186064937) (lf 57728186064937)) (node (lf 6376054855) (lf 891809487940780080) (lf 6376054855) (lf 6376054855)) (lf 16980599003) (lf 837768496066019380)) (node (node (lf 106114751783081) (lf 1044933528968298504) (lf 106114751783081) (lf 106114751783081)) (node (lf 8657838175) (lf 1071986461069115460) (lf 8657838175) (lf 8657838175)) (lf 141303956250817) (lf 131956428857440))) (node (node (node (lf 110512261243017) (lf 131956428898400) (lf 110512261243017) (lf 110512261243017)) (node (lf 68723570810925) (lf 792708307382304776) (lf 68723570810925) (lf 68723570810925)) (lf 1639378441399468076) (lf 3342667)) (node (node (lf 1302673) (lf 7084360466799689891884) (lf 1302673) (lf 1302673)) (node (lf 876635) (lf 999907975236206604) (lf 876635) (lf 876635)) (lf 1728691) (lf 123158389719136)) (node (node (lf 8560118009301034123400) (lf 9298167925027583557696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6510272537) (lf 1071953475720052784) (lf 6510272537) (lf 6510272537)) (lf 141304224768237) (lf 1135014320964337722)) (node (node (lf 8855301943827497287824) (lf 7986708492) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15638241507) (lf 9445732873716808532038) (lf 15638241507) (lf 15638241507)) (lf 3227913) (lf 1117019164512288870))) (node (node (node (lf 1728659) (lf 1008916277895102488) (lf 1728659) (lf 1728659)) (node (lf 12819325087) (lf 9445624753240890982408) (lf 12819325087) (lf 12819325087)) (lf 9298226494919463764140) (lf 3359079)) (node (node (lf 1335331) (lf 131954818514988) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226382986) (lf 1044957166320730124) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549861) (lf 1035911486507892760)) (node (node (lf 33538393350157) (lf 1035953272043389028) (lf 33538393350157) (lf 33538393350157)) (node (lf 12839492374438441861204) (lf 130849266237500) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824415) (lf 1144019867797536832)) (node (node (lf 93696104730989123072213014) (lf 1071955129416925232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 128108608413863) (lf 1044957166320730204) (lf 128108608413863) (lf 128108608413863)) (lf 3195163) (lf 963857191340261406)))) (node (node (node (node (lf 1597575) (lf 109963243552820) (lf 1597575) (lf 1597575)) (node (lf 4362543129) (lf 108863664291910) (lf 4362543129) (lf 4362543129)) (lf 136905372803301) (lf 3473717)) (node (node (lf 10671546503) (lf 7084360464600666636328) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 96761050169356) (lf 581699) (lf 581699)) (lf 141303419363565) (lf 3408249)) (node (node (lf 1368103) (lf 1117002670428586030) (lf 1368103) (lf 1368103)) (node (lf 22549364817) (lf 6174670874) (lf 22549364817) (lf 22549364817)) (lf 1153058410315284712) (lf 109964250415148)) (node (node (lf 1071961176731410598) (lf 1080990369707769956) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 140202699579551) (lf 129749620490308) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002361) (lf 131955624009812))) (node (node (node (lf 10134560903) (lf 1144019868133081152) (lf 10134560903) (lf 10134560903)) (node (lf 137451705688242) (lf 74770817318920) (lf 137451705688242) (lf 137451705688242)) (lf 16040960235) (lf 3195205)) (node (node (lf 1270064576834289691) (lf 1080987067146305576) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8486430125394151096454) (lf 129749620326412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056437) (lf 86871083409438)) (node (node (lf 89464347826477860678582280) (lf 1080987068354265146) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 122609976631447) (lf 1044931877553078320) (lf 122609976631447) (lf 122609976631447)) (lf 17114816699) (lf 131954483036212)) (node (node (lf 106114751766697) (lf 12012978188) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010313297) (lf 999907975236288582) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171569856) (lf 1117015865977405536))) (node (node (node (lf 900812294652502150) (lf 131956831551590) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362592303) (lf 74771354583048) (lf 4362592303) (lf 4362592303)) (lf 132507057823917) (lf 3293521)) (node (node (lf 12953313425) (lf 7084387488397454164012) (lf 12953313425) (lf 12953313425)) (node (lf 1794253) (lf 1153030364848504844) (lf 1794253) (lf 1794253)) (lf 8121131109) (lf 136352529252472)) (node (node (lf 7181131823) (lf 1135039060378615872) (lf 7181131823) (lf 7181131823)) (node (lf 8120868889) (lf 1062946276331192368) (lf 8120868889) (lf 8120868889)) (lf 140754468946156) (lf 954870336271843392)) (node (node (lf 417827) (lf 135805658841100) (lf 417827) (lf 417827)) (node (lf 16443613413) (lf 129749620588624) (lf 16443613413) (lf 16443613413)) (lf 3244301) (lf 138554572365948))) (node (node (node (lf 1745043) (lf 8265096191712208519192) (lf 1745043) (lf 1745043)) (node (lf 17114325151) (lf 1071931485487497224) (lf 17114325151) (lf 17114325151)) (lf 13503516619794991923246) (lf 3539303)) (node (node (lf 1859747) (lf 9150539918246993887276) (lf 1859747) (lf 1859747)) (node (lf 7449747535) (lf 1071984262045827084) (lf 7449747535) (lf 7449747535)) (lf 16443416757) (lf 109964250300446)) (node (node (lf 15906250925) (lf 1144039663100477540) (lf 15906250925) (lf 15906250925)) (node (lf 1567320846489067604) (lf 1044943972181000252) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 9445881521099733975230) (lf 117661167542358)) (node (node (lf 1515671) (lf 12013240380) (lf 1515671) (lf 1515671)) (node (lf 9076870068535266394278) (lf 1062977062656868444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375401) (lf 109962438246440))))) (node (node (node (node (node (lf 548869) (lf 837764098355052588) (lf 548869) (lf 548869)) (node (lf 1564839) (lf 129750358917180) (lf 1564839) (lf 1564839)) (node (lf 66527500755045) (lf 9445777922907221852254) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 1745077) (lf 9150593950447406153752) (lf 1745077) (lf 1745077)) (node (lf 70922862567473) (lf 8707863076682223829000) (lf 70922862567473) (lf 70922862567473)) (lf 140203907735759) (lf 3342701)) (node (node (lf 15369347235) (lf 9298167914032467279916) (lf 15369347235) (lf 15369347235)) (node (lf 7449862223) (lf 96761050169370) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 783718703467708456)) (node (node (lf 7449485359) (lf 1144050658216755320) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451359) (lf 130849266434108) (lf 69825364451359) (lf 69825364451359)) (lf 70927023841345) (lf 16107765899))) (node (node (node (lf 1597603) (lf 109963646206010) (lf 1597603) (lf 1597603)) (node (lf 12416622761) (lf 12013240400) (lf 12416622761) (lf 12416622761)) (lf 136905372803241) (lf 3473719)) (node (node (lf 1677910025) (lf 900822191330246696) (lf 1677910025) (lf 1677910025)) (node (lf 1459212463387459588) (lf 999895880608120844) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 141303419347177) (lf 3391869)) (node (node (lf 15503532199) (lf 9297996781644673400884) (lf 15503532199) (lf 15503532199)) (node (lf 14430134419) (lf 127550328897562) (lf 14430134419) (lf 14430134419)) (lf 2056315) (lf 837765197531136046)) (node (node (lf 35737416622121) (lf 1144052859924365436) (lf 35737416622121) (lf 35737416622121)) (node (lf 9371954918370892693662) (lf 129749620588612) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358969537) (lf 131955758227542))) (node (node (node (lf 891803995751907463) (lf 136352864796792) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 68723839311931) (lf 1062924286097981448) (lf 68723839311931) (lf 68723839311931)) (lf 1941613) (lf 3162439)) (node (node (lf 4228112411) (lf 1117024660258488360) (lf 4228112411) (lf 4228112411)) (node (lf 127556839325832) (lf 122052099473420) (lf 127556839325832) (lf 127556839325832)) (lf 2023635) (lf 102264246198330)) (node (node (lf 11879653513) (lf 1026930679088971840) (lf 11879653513) (lf 11879653513)) (node (lf 1108003719927611542) (lf 891809489417191472) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889607277) (lf 109964250529850)) (node (node (lf 132504104607913) (lf 108863664209932) (lf 132504104607913) (lf 132504104607913)) (node (lf 15504023779) (lf 999907975236386886) (lf 15504023779) (lf 15504023779)) (lf 3318163) (lf 131956697292900))) (node (node (node (lf 147337511018500) (lf 1144050654458658936) (lf 147337511018500) (lf 147337511018500)) (node (lf 4228243487) (lf 891787497708224520) (lf 4228243487) (lf 4228243487)) (lf 139104127590573) (lf 3293533)) (node (node (lf 1843345) (lf 8265006130714777223212) (lf 1843345) (lf 1843345)) (node (lf 1925327) (lf 130849266335756) (lf 1925327) (lf 1925327)) (lf 7852564565) (lf 109961364463640)) (node (node (lf 1417261) (lf 1144030867007455316) (lf 1417261) (lf 1417261)) (node (lf 6241869851) (lf 8781650074967428808752) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894) (lf 1035935129564659776)) (node (node (lf 1466515) (lf 891811144321777712) (lf 1466515) (lf 1466515)) (node (lf 57731273252903) (lf 1153043558988234832) (lf 57731273252903) (lf 57731273252903)) (lf 3211535) (lf 1135043458626453624)))) (node (node (node (node (lf 286739) (lf 1026915282704957484) (lf 286739) (lf 286739)) (node (lf 2023591) (lf 12013142084) (lf 2023591) (lf 2023591)) (lf 136904835916005) (lf 3178801)) (node (node (lf 5838675991) (lf 8264916056523206393896) (lf 5838675991) (lf 5838675991)) (node (lf 12953575601) (lf 5368922124) (lf 12953575601) (lf 12953575601)) (lf 9372026984762366017742) (lf 3309935)) (node (node (lf 15369412777) (lf 9298276000423524368428) (lf 15369412777) (lf 15369412777)) (node (lf 16040714439) (lf 6174507034) (lf 16040714439) (lf 16040714439)) (lf 2023639) (lf 1026913083346157608)) (node (node (lf 7449600047) (lf 9150593984532266614870) (lf 7449600047) (lf 7449600047)) (node (lf 140202833862875) (lf 1044943972181000260) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590881) (lf 138551888011388))) (node (node (node (lf 4630618117) (lf 1135009370343440442) (lf 4630618117) (lf 4630618117)) (node (lf 12953526425) (lf 130853897093200) (lf 12953526425) (lf 12953526425)) (lf 8855486620552901755048) (lf 3350935)) (node (node (lf 10268893321) (lf 8265006128515753967656) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 1153018270220419084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1085498367919587504) (lf 3383707)) (node (node (lf 15503515783) (lf 9298167918430513791028) (lf 15503515783) (lf 15503515783)) (node (lf 64327672045637) (lf 999895880608219184) (lf 64327672045637) (lf 64327672045637)) (lf 8523833403) (lf 131954482987054)) (node (node (lf 1369129474381430824) (lf 891811141637423112) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53332690051153) (lf 1071978764487606340) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751809) (lf 1026943869671735392))) (node (node (node (lf 110510650499207) (lf 1008923973939626070) (lf 110510650499207) (lf 110510650499207)) (node (lf 35738221977645) (lf 74772159610888) (lf 35738221977645) (lf 35738221977645)) (lf 1639370194860933164) (lf 3195211)) (node (node (lf 14966841503) (lf 9297942734051098345516) (lf 14966841503) (lf 14966841503)) (node (lf 876623) (lf 140746078846988) (lf 876623) (lf 876623)) (lf 2056371) (lf 13423370384)) (node (node (lf 15637749897) (lf 8486511185782886891584) (lf 15637749897) (lf 15637749897)) (node (lf 8120885333) (lf 999895880608383024) (lf 8120885333) (lf 8120885333)) (lf 68726792364093) (lf 131954483085370)) (node (node (lf 8855301943827497320616) (lf 7986610188) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 59930430971973) (lf 1153030364848685126) (lf 59930430971973) (lf 59930430971973)) (lf 3383707) (lf 1135032463510175844))) (node (node (node (lf 11879456905) (lf 7822194189957278826520) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 1062924286098440200) (lf 12953575583) (lf 12953575583)) (lf 9298240007368016167084) (lf 3375461)) (node (node (lf 15101075609) (lf 9298023798844391161900) (lf 15101075609) (lf 15101075609)) (node (lf 1925339) (lf 129749620588556) (lf 1925339) (lf 1925339)) (lf 16712114405) (lf 1008889888743620632)) (node (node (lf 4094009357) (lf 1117015866312949856) (lf 4094009357) (lf 4094009357)) (node (lf 16846151899) (lf 122052099473468) (lf 16846151899) (lf 16846151899)) (lf 141304358887647) (lf 1116999922857476160)) (node (node (lf 1387172460663054386) (lf 96765009952816) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 128108608643271) (lf 1071986461069115472) (lf 128108608643271) (lf 128108608643271)) (lf 3326223) (lf 1144052856904466556)))) (node (node (node (node (lf 1138823) (lf 109962840899630) (lf 1138823) (lf 1138823)) (node (lf 3825639449) (lf 129750358917188) (lf 3825639449) (lf 3825639449)) (lf 136904835915977) (lf 3326257)) (node (node (lf 14429659287) (lf 8486285992607378423848) (lf 14429659287) (lf 14429659287)) (node (lf 17248559281) (lf 129749620047884) (lf 17248559281) (lf 17248559281)) (lf 9372026984762097385646) (lf 3391859)) (node (node (lf 125356406538402) (lf 9297969756748374245422) (lf 125356406538402) (lf 125356406538402)) (node (lf 22549241934) (lf 130849266237466) (lf 22549241934) (lf 22549241934)) (lf 141303956283625) (lf 810742500255236140)) (node (node (lf 1071961176731410598) (lf 9298276029010826690656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 140202833862815) (lf 6174670916) (lf 140202833862815) (lf 140202833862815)) (lf 14167680482238421467232) (lf 1008922874092453972))) (node (node (node (lf 188423) (lf 131954281414720) (lf 188423) (lf 188423)) (node (lf 9150449853405299277976) (lf 130853897093212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 893035) (lf 3522881)) (node (node (lf 12416393353) (lf 1035937876733116456) (lf 12416393353) (lf 12416393353)) (node (lf 127008023044231) (lf 6174507020) (lf 127008023044231) (lf 127008023044231)) (lf 1007715) (lf 3277185)) (node (node (lf 57727649128457) (lf 1080969476167958586) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232641470535) (lf 96762392510512) (lf 52232641470535) (lf 52232641470535)) (lf 16980598971) (lf 109964250480692)) (node (node (lf 97318524493969) (lf 1112516660436992008) (lf 97318524493969) (lf 97318524493969)) (node (lf 70925010329681) (lf 1153051255569743940) (lf 70925010329681) (lf 70925010329681)) (lf 141303956119745) (lf 131956428505155))) (node (node (node (lf 756688309946753158) (lf 1117015862554853472) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11658630518499585720364) (lf 8191147077034557440008) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 139104127639781) (lf 3178833)) (node (node (lf 1581215) (lf 900818893063749676) (lf 1581215) (lf 1581215)) (node (lf 1486246157188972610) (lf 1044943972181000204) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9224480056518695862450) (lf 125353990381668)) (node (node (lf 3959808045) (lf 9371954901322555981888) (lf 3959808045) (lf 3959808045)) (node (lf 8120885273) (lf 1153018270220681264) (lf 8120885273) (lf 8120885273)) (lf 141304224719085) (lf 1144021520219095098)) (node (node (lf 8855301943827363070096) (lf 127555362160652) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15906676963) (lf 9445777909713082318918) (lf 15906676963) (lf 15906676963)) (lf 3326217) (lf 1135033563021803622))) (node (node (node (lf 14161207443) (lf 1117002668952191000) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 74772965359624) (lf 17114325179) (lf 17114325179)) (lf 9298240007367613317292) (lf 3408231)) (node (node (lf 319523) (lf 1117002670294368300) (lf 319523) (lf 319523)) (node (lf 1933517) (lf 1062971565098647564) (lf 1933517) (lf 1933517)) (lf 16980549845) (lf 131954482806808)) (node (node (lf 59927477755949) (lf 131956697792612) (lf 59927477755949) (lf 59927477755949)) (node (lf 1567305453124927572) (lf 140746078847036) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 140204578824383) (lf 1144021520621748288)) (node (node (lf 1515699) (lf 1153018270220443696) (lf 1515699) (lf 1515699)) (node (lf 131407143526599) (lf 1062971565098647644) (lf 131407143526599) (lf 131407143526599)) (lf 3277083) (lf 1008893187614048286)))) (node (node (node (node (lf 1204363) (lf 1008905282241953844) (lf 1204363) (lf 1204363)) (node (lf 8120705081) (lf 135802974240838) (lf 8120705081) (lf 8120705081)) (lf 132506789388489) (lf 3522869)) (node (node (lf 14429708439) (lf 8264952085320225423400) (lf 14429708439) (lf 14429708439)) (node (lf 1630403) (lf 96761587040268) (lf 1630403) (lf 1630403)) (lf 132507192107185) (lf 3449251)) (node (node (lf 3154452519) (lf 1144024268192858158) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 122052099571738) (lf 5839167571) (lf 5839167571)) (lf 9445854497302812360888) (lf 1008900883859898412)) (node (node (lf 130854635823270) (lf 1117024664285020260) (lf 130854635823270) (lf 130854635823270)) (node (lf 9371954918371161194702) (lf 130849266335812) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002337) (lf 1117009268907638868))) (node (node (node (lf 11208302727) (lf 123158725263456) (lf 11208302727) (lf 11208302727)) (node (lf 137451705688242) (lf 74771354189832) (lf 137451705688242) (lf 137451705688242)) (lf 15906726115) (lf 3227973)) (node (node (lf 1270064576834265106) (lf 9298167911833444024360) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8486466157489704943750) (lf 140746078781452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007267) (lf 92368641548328)) (node (node (lf 11879653543) (lf 9298167921729048674362) (lf 11879653543) (lf 11879653543)) (node (lf 118211661586583) (lf 1062946276330995760) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171) (lf 1135006071473012788)) (node (node (lf 132503030833321) (lf 4563820556) (lf 132503030833321) (lf 132503030833321)) (node (lf 8657838161) (lf 1044943972181082182) (lf 8657838161) (lf 8657838161)) (lf 9482770506746634698944) (lf 1135030260728823904))) (node (node (node (lf 900812294652559497) (lf 136355549151352) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4362592287) (lf 891787497708158984) (lf 4362592287) (lf 4362592287)) (lf 139104396091597) (lf 3342673)) (node (node (lf 1253521) (lf 900822191598682156) (lf 1253521) (lf 1253521)) (node (lf 1925325) (lf 6174670860) (lf 1925325) (lf 1925325)) (lf 8121131061) (lf 138548129915004)) (node (node (lf 1342104577880981538) (lf 1144046259633373248) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120967193) (lf 1071953475720151088) (lf 8120967193) (lf 8120967193)) (lf 139105000128748) (lf 963877535526600768)) (node (node (lf 417811) (lf 140749501890572) (lf 417811) (lf 417811)) (node (lf 1099008067021611234) (lf 130849266434128) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260685) (lf 138554572824700))) (node (node (node (lf 14295670931) (lf 9150539907251877609496) (lf 14295670931) (lf 14295670931)) (node (lf 9371810785588751483038) (lf 1152996279988125704) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13503584176538449985582) (lf 3178861)) (node (node (lf 11611218083) (lf 8412724198492798189612) (lf 11611218083) (lf 11611218083)) (node (lf 663631) (lf 1153049056546455564) (lf 663631) (lf 663631)) (lf 9298276040562678857908) (lf 1008893187278503966)) (node (node (lf 15839133869) (lf 131956832010342) (lf 15839133869) (lf 15839133869)) (node (lf 1826911) (lf 1062958370958917692) (lf 1826911) (lf 1826911)) (lf 9445881518900173848766) (lf 123158725681248)) (node (node (lf 2023609) (lf 16576643132) (lf 2023609) (lf 2023609)) (node (lf 9076843046387410583718) (lf 1071984262045827164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408169) (lf 131952670801960))))))
set_option maxRecDepth 524288 in
private def p20582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a40314ccd865a32720c4cc41079e0622665c125032d08f60f1823c996308d41084c998a1e32625e0ccb105fe2f042a78bba99770bfc1848bbc8c2b19b430a8cba99630bfc6588b78997f05b42284cb185fe32c465f4cc9865a0dea651c3c1194532fe17f8cbe998f15e41d24cc5816e052c02f4cc38ade1252660c4ed0abd32fe5e08ad10be600bc5c445378a6e08f265ec2a309ad32ee0c181ac997322b412188a2996f0ec41bc4cb5845a0a6205ac0b5042132ce0588058996305dc5e04caf82ee05d456c45e38c5e178a331c6a50cc532b6287834699570efc18e4ca98bc618bc32f831c994f00ac03145f3859e2f9a1fec20309a60ff205dc0610bb2176c35186a50be6174c05d80090099146628c84d6994b00ac02645f78d1a17da651c56f074932860ca849897cf2f9c0314c9f8a9e05ec2288c1900c931c614882950421312616d82e117f7079c0f2802897cf3064228487187722baa3f6c02b026e31223f2c66d0c290ed61da87e507660ee45fd47e5876a2f841d68be6876b0ed41df83bb17b11a160908c0a874f19b434243a3874e0b941d14481890e120417a47dd81360d123bac50b04ee31c22bec50b0af908ee0f1823a8ee31f943ee87710b061dd23eec58b0b221fb23dfc7dd0fb1179602585d18bca1a8c2e847498e921efc43887ba993700cc03185db0d4a174c0254c8185fe31460318c358bc618bc32f831696d3178c21b862f0cab195416b4b578ad21962599c02f00c61b8e18a82758bc618bc32f423b84ea08ea35ec0e50d79148628485208d7b03a436f86bd018a1b4c583858504621b8c597c27105312c362848c508bab1a642ea4b078db6163c36945258a1208c4212852493f3142429246bd98ea0bcc17086df0d8e035c35e824b049a1b14360817f022211b42da89f90db51af635e80e905e20ba458389f901921b6c59785a7074927e607486d301c2326a4fbc5e70edb1a94340474b8a1230d237fc23518691abe21386fe8d5b1abc35647498f7e1db237fc5090466147a318c369019202ea062cb610c62327c17482f1161a1bfc0648b69074a08fc06280df01ca2ccc64082390ea61d2c3a2837304a21d2404387348dff18c437f463d8c8a018a318c0e7018b031435e80d9193d15a6352863c8313316c15440c5961a032406280c713f227dc5ab80e301d21aec364821d051a18d4318869f0d5e189435681f5023a06243618199032a11e413d85690dc52d5e58680c916d2030c17882e9074a08fc363823916651bfe64f86ff16ae0ee45b04c9f81a6035455786d30d760d6c5a18c9d853632560178c9500c131462158c5099370d7c35d4c9986420d1a64bc29b00c6325615386458bc618bc3224c9380c200bc5a14c918c961a642f44c8f8cd61a8c32b46378c6e18e43554c8d80a601c2645c2790329322609383fe8c6718cc1444c8784da321a637c509046631ba643c125036a0652642c5090846147a627c50918dd30b6266855a8fc309ec24947b58f6a1f642ca8768838f08b413881c70531187e30f8c4e8f871ed42c487e08ec304e40fa8c2d0bf9187e3b087c2847f09dc11f45cd8b9a187a0f6c1d903d91f763ee85910ed1320e36f85910d91180e3498602847f078c11f47c38eea16543e14c81803e14c42ad84f709f2022227ac4f50ab51d862c4858b0ec131fe244819898eb078c63a4c7d88ba045a3dfcc7d0f7e16443b04c7d8b1e16543b84c7b89f2156a63cc4f90a62156a63bc5cd0c6d31d6135823a8cf71a4c33d4c738a1213bc1e381fb0a3d1a5628484f30456147a2e7c5cf0d2a12e21e3c3c707fd186e354861a98e314f42be46218b9e18840fa46018c6a1a7c3004401825a12142004c6f89da147a636c53109ad31ae0c882108be3028c10845cb8b9617c2634c1e30a1614f426b473f849e094c39f47e9804205fc08a47e58fca1fa42c3876c90e3164c3f246758cea1abc2fe419b82e610dc22841998332081c0cd486f90e20d64437456181f604c22aec561097a1572633c1e30a6e0902632c50909de21fa631c1e30475269628489a498c3097414681f5185a18c2440c5091101269611984f10a45268e4ad89a30b0e269262fc5710b8131766208c4318b71a0c31fc6990c7d3166116815518af081c14c4c558462149215ec29f0579314e2848c5184661492627c7e90f7616343b643258a1e120417a8325073214ec1a282090af9221e25e84cd0661220e0f38099182921fe119852290fb21f443f8883069a221a626c2350a49220611a852290fb21ec440834f10f921ee1a9835910f5312e277851c9893018c623c1ab188b176c35286108c0f1a8c3034c4385360f3c01682a88b8b018c2ee85c50c7e0aa2620c3cf089d30fe2ef860b8d1a19922e3c5c70c1530f61b684d68c131a943044c3b830e01aa60dcc1b0c1130e601a804c986f10e40c28160986b13b42904c338d521a5a323c6a30c8d30c621b844e985f07d430c8c2d8d5e1882615c26d033d30a601d806a984f053c02d4c25859e0582611c5d918431a8c2f240af815e084260fc6a30be530762fa8c1b8d4a179a60cc6850cda17822a9c37309c6154a60bc311092d30562868127042108fe29e823e9827040c0144c118a161234607c12d080526864d08409118d3036093841b05620ffa0f5c21303b2093c0f54c0b878a0fa207fc0ff0051) (ReplayFast.packedGroup 6 0x180c30e45ff827217fc1e9466d85de11c22ffc66d0bfd36ee6d78314813b0c4404e4db986ce0dda6dbc5db02e601926dac509085935560a48d549b67196418a4db1852e075a693cd270cad36be2f7865e9b5b195c18945d78bae197a61ccc39055d36ae325865a9b5300ac6d3c69904ea018a6d2c3670c9930e62048c389b4730843074da1830630843038c3b1b3f002c6c44189853606226cecc211b21366e00c805c9a3300b468c4d99887a12526cbc14b028203fc03982109b2b00a403d81189b2705b46204d5f82660742181c3031abd363621b816d1b19364601d830500d1363e21b864c9b1b189c33f844e9b17061c0364d89886e05b40b04d878306361621b816098770c2c61d4219843214026c1c18b1851360629e82770af5075614081d4855b0d341564d7f813e0d22620c43718810c1e183862686730ce425c4d7d801630da6bdc5d30bb6343a6bcc07506760ca26bbc10900510f9618183e48ceb048433a8684992b0a7464a4d758036045a09ec6210bfa04f26b5c29f1ad535ce02282109847308c0304d71886a113a6b7c64500c135b60b9869690f70c3c43d4d6b887a33f26adc4f31ab535966b28c28992b0cb464a4d69861203240364d6780c6191632282a89acb35042f34d53805e060c6a98c289ac70abc0c083e109250cd619a82ac9ac30f341544d5f887219326aec3c70925341621e830f093634126a3c3091a8d356e11585209ab301d41944d5780460452648c2af192230a26aac17d03ad354e2f385db1aa305ac0314d4f82ce018a6a6c6770cda0f4a6a5c2730a6d352621c86269a6b10f40be8d349a8f03240344d458bb2350e6108cd49a83176c0334d3f8296015a69ec55709ad1ade2f085d90b8e308435b4ced82fa33b269dc6a70bce2e062ed806496db17640334ab596da2ad46668b809a7330946634d378b3a156a66ac30b19a919ee16c82e708e1189633d86249a6b127c2384ced893e01bc0a381d119e2075c0c88ced015f02dc0574d338682028a692c3631a4934c62f180609a5f12a41ec84709a5b1924695c5db00c134a627b855a9a3f053c02b439f89421a4c2b78d1e813b15bc1cf4099813202740144d27984201a22f5c5f70bd601a2692c3ad06ed348e2a484509a07060c68185e700d5340e30484370306340c3264cff99fe0aa2306c60d02c1348667780568c1b183432a4d1f85de123a1eac0fd07a93476037815303a9346e0178d19865a0a9a68bc0fb005102f61b380bc9a2b0a5c25281d49a2715bc2df43e587ca0aba688c033009533d61478cf49a1f00ac0304d0d8162015a685c02f054d342619a86b89a0f0c3c682c3f10925340e00981609a0300cc0344ced99ea015a66fc0ab016608421f6c30f05750f561ea83ed07953356019818b00d5331e019806a9947018c000806a991b10dc644c18302c532160a7805c98e7061c6144009819218c40048068981710d40c3847e90f70fc415e46b980760ab235bc06b00160582354cc210d4f060c61446a5830601aa243c02b19d90c9624383248d47131466f469f85f233aa34cc2f9062d1a5e14d8cd48d270c44651468d8622331a342c5050d0918e61af887a8a2b141460543eb8a0a0faa1f4c50507d10a9e14d82a6854b0a6c15242a985360aa2280c5010a29159e28185668acb140c2b242af853a0aba317c407130507be0ec81ee855b0a74156453783c614da302c6390c09172634f85c8802b18bc00a460d8c5e18322f7c62f0bdd1936352864c8ce71a4c33946898d521a5a338c6a90d4d19b635486708cd719b435c462d8cda18b2329c68d0d6d192e34c864a8c4f1a8c31346518d461a22327c6a30cd50b5e32882d68c9b193c16b46298ca60b5a313c64d05ad07d631481f48c4b189c0fa45c98c4a07d200ac5c9002930a61828c288dff142437f45258b6a1492632c1c9191931562868c888fbb0c9c3ee423384663212200c50d0801103e2078c72878f14341e341c78b52071a626c5091899312e2848c4a981f142462a487f8a1221fa15fc29f057d0ae614f82b88483078c120457b8a1615ea194c2a10651148e28485228a3f142428f451d8a1214722bfc50b0afd0ffe28683fe981b143460744038a1a100a1fdc50d07f507ae27481ea85770a7c15d43cb85460f2a264c50f18190d0e28783428697143c1a543458a1e0d121a4c50f06910ff626483fc8847108c632413187f204c267fc5690ba533f618782f499f701bc0208cf9816233de0a380568d1f19b43474cf5852633be01e8cee99e705cc0314cf1851e064c0ea4cef807e0842676cca5009608843b046758cea04e2619c02f186533ae0158c328baf18bc2eb4c33986a0182311c54f06f112e60fa84b91866188a674c14d0421339e00780be8b8b00bc2e24ce58b8e17e2660c5bf198217022fac6a50be927fe01180888bb71a942ed49fd93fa27fc10846658cca1a343204ce38a7615f2670c54f08a102ee01580ba988b31140d6490d82fe243266fc4cb088a0ffc24c43478a1e13041a34835907a20d42c4883891c308e44704b79860a2de233cc69f0cf1185e317861699bb0c8426b46978d2e12e266bccd7017d293e11c8a4e99b7006c08a4cd98036044a66bc00f02c9335601783cf0b892f062ba84d696f32f0417f8b7899a70c741bb8cd18cc61962340c6810d4a1962667c02f1953)) (q (ReplayFast.packedGroup 6 0x1b5c01081171bc21d12390c74b08d914ae131805505e60b8401087210a561f2c71a8c0f02fe11b421381168a5714ac36b472180aa1b5c6ad852b0f9516ce36b85b301ca1d922d9c26300aa1c8439c8d5b02161f2c2d9870e8e43090c71945b382fe1f1c23087cd048e16443a680c51c46069c39542638e421b5a02ac6d700aa098c2d9472183861f1a2d9c5b30e9a01543908c7518ce388c3b287cd0e56094c0d2879b153a05cc598479b8042045436b878183921f1a31bc021022a18dc03846f38de61c3a237c4f108dd1bce63287808b6716cc01081150c6e1c8436b8071036e055c39546378dae014c3c045b380aa1b5c131c7c7038605fa02ac7c70b021b5c255849d03321cac02a87cb0b661d3413187650a5703c407587af06be1bca131c263088e0a2c3e684610f350a2e10f84db048e14ac14586370aa116ce3e586d7047e31d4631824118ce16f410484cd01da0f04379834506ae1e9202ac4ab0dae01c425385b300420154713887f022d01563d7802109e6015408b4e37884e314a71ac5af04621d2a719c2510e9a319c3e6479b82ae1c8202ac78100aa1bcc1af835b0f9626943cd4e31828e0452717c4ed0a39339e2c385678a52159a3a9c27309291d160108d5b18a6045a39ac7450e6a09443a947d98c0e307c0b1815f05aa339a3e1c7c30fb135ee01580331af6013246dc49f11b538b629783850acd38ae2798e269c5300dc01c85c89a73176461085e10b8e34e2146c21b051a04e2713c22b0a4517de18285f69c4b0bcc170817d08e5388e1398c629a7705ac69d4b2f886e2f9a36ac29f054237f2369c6d50da600a2159c0a1056632622d3c2310b4e2cba710c4f11101386e1b382391c1e33944bc4a13973a0bfc5658a13167e386c18b86590cae176c6108183194509d613a80649c3f06ac10d81ac9c3b0b04020814f1c2f02c402e4e1382ea0192708c6570d3137a617f8033026e38426d1c6a5184237a26c1c2ff0d49343e3528da303550b4e14382d292f310e44bc4a6f806a384c34c4a198082016a50bc6571842360a509cacb1a1e2e7450b8a1305fe0c5c32c86570cb6176c61085d5143229bc65382cb080a373a50ccb9d05fe385c50a8a1900de02c402b803100d6060467a81cd02ce0192687cacb173a385c70e82ff062e19642ed8d0f14de02c402f4e1d973a01bc5378ceb85fe33aa70dcacb02de2dca4a5c58d1295386602082bc9c2f2e7470b814714dd385e099803305fe38445654e1585fe00cc18b8e138bae0132708c3170bae32922fccc4700c90b4e2a6825885a305ac565401185a200441698e0f047217e42e381649c1f08e405f4e0d828203ec0894e0b80e602b40444e09987e0192703c14700de075a702c3dd07ae135a60ec3af1839372e17e82fb175d19b616e866c9adf153c21a8be687d704841e283ea987300b432c86570cb615a432385d518720aa26b1c2fd06311ae618286b88d671acc2b346ab8d5635ba2fbc03b1842191c6b1806a85af10dc0b8823905ae18a42fb85c7017e003c6e542a7805a0a9a35cc647184200ec35c80690666375a157c035055d380e0bc80628be705e42f94e0187b20b7a698c3791a6219a26b9c0431ae509d613a869886370efc18d4dff93fe04626a7c5db1a9d1b8e371806099fb0a7c67e44b9878a12e26fec097195937ee0448df98046045a6fbc245103537d618286b89be70bfc6194df185fe0c52471c39704fa15fa46ec3450c71236e0be8dc491ab0fc40ca849291a705cc0b88a9c812b025447788db0486238a04ac09511ba092c46a4095848e09444694093812a024c0144def805a012a6f6c02f00c537ae17f806a8bcb0bfc01985e500d537a632b83168013307c6108309001135be1e782a89a8312746e246319ad218c42f380031a8125ae0178d6e90ef00ec6e3409b813600a243ac6710d6121ce439896b10ea0d4c43b496b86ae0d544b7487392d221cc1af896a98c3069c08f8c609bcf0bfc0364de58766307617d831a931f0bfc18b46ab96ae0c5a26fc2ef05ba1274236421989be08622e6c5cd0d5526360178c9693171434285848e931300cc026487d882e148a318cd69183a18c231cc87d0c7226241aa8351131926264c5835b131d18e61ae863906ae26226f1ccef00b937860a780709bbf22e44bb840d1305377621a82fd0c4d376e21a8c9e9bb305e42284dd781860e826eac03b055d374e1dc83149b9b176c6108dcd00c11996332837a9ba30a9c33283769b9f00ac0198cc700d232940258267011a068c08f84869b9b00040344dcb886e05926e4c3b9065a0c54668cb57054d323e01780608c03334418c44778226045420e869488df10ac43f42df88de0b7c23b412980522fec0948210851b180414645338a6614d417a4c5d880e14524c0c01b023125e60c2816290f70b04020887a92eb17042df84ed10fd171614d85c48acb14a42b248bb84a207b245bc58704c20a2a45ac975117622dc20388b492eb25e4206840b12e925e64c0840912f10e2e17d8313191e0e2a621cc4318ba18fc167865b062d371e17f83171b5e01aa6e2c43d08e5370e298857c996f0d8c65b46758bba176c31f86750551370617e8316982f15bc60b43e587ca36fe6d586989b7b0ef418940f98c4e19fc22840f781f203dc2ff4675806a174c324804b009a0abc11086748c07) (q (ReplayFast.packedGroup 6 0x320455a854b014e00bc0ea8b1c84b300bc053802f17c22f3c03182ff00761764599898d0c8e0ab20eac0670bc218b43ec82390302075412c46759b86125212bc2f9062502ce0b9802f03d202cc0528c9b04ad02ce0f48405009a06840178e8d016518f663581dd8a962ad2059c0b303b91586202802f14fe15840258ca7178a11e4182867483bb0524026802f0c7a0aa468583cd0e9902ce026802f058a07a40ee80a5193602cc2518a7d1d1e2ad2059c9b313622ad40598a7d1d1f349453b41dd880a068401781dd1d1b128c55a804b0a962cba635cca70bc20e9c0cd404b94fe28c451a8bf30096329a0eec2c5029206840178ab50ac207741f885c5086a3a322e2ce77131907760a485c5131a0f3419581dc8ac310140178a7f146228d4653804b0b8a26345f983cd06560fc40eec1dd1bf502ce05580b3029233c41f88c6b19be35cc2b04e8d8a962f9a745c3bf199d359e1e68d669d130ac431c4e878a12142c2e04cf7816201bc0a38cf700be121e02082c280970c2c01985d90bba30842ea806900d6121c025404d809a1e046b681731d0b36a45ed4c6b99e231aa741c25110093a0616588449cff01bc1608e7d808232ca73dc5630b7d39e617c87ca9ccb0c2c72ec18b0d6f1adc0314c9780c617842ec85c71842325a668ccd1062d325e732806a945310bc1f0887c809b05cc02684ad052e28a468e818103d22ad46d48c6183d200bc3ec8b1c94330b0450c4a2983d2095e6d48a7683d300bc6404165815e3482053c32d192d01360b98033005e329c2ee85d5009601342ed86590bc218b42e3898d065617141e6858116da10dc72e81e9156a05941968a29163a029c3ec823918c2095a73bc32d17bd0f6e1ed84f90235392e0c985710921121e0468267031a121a5b6c35b1be11f6611c87d916d911ee281850508f5342e01782a91a160f347254e459c8a2cca73ac02f1b4d39ce11c87d89ce30bec1d9816b166539be17d83b31665311e6238e029cc30bf47304e6d805e1aaa735c247035939a611282109ccf36dc32c4d4f805e2e0c34c83cd0cb2353c08a4e65801636124bcc23912f11836007860c9cc71224246842c9cc310d423e4e5f877236b23d2c7a5183914661088ce90a3210b269fc65b1bc902de05b8d3e88ab1a0422a4c5b84da0a62229c2a918b6114a344c7e50d113976025804d014a04cc6fd4e5b82e238e272cc4371c71395e6e48b468a7f14fc1204e55820a00a2729c3f9057d39463e886590ad23462727c02d05f2372265fc437197d39360b48c369c970cac6fd4e4982ee153c6c9c43508a11126152844906e935362ba85428d1306140b481ac8cef10241f4c3c51a9a0fa2221c6890cee110a153c569054d36361b18d8c8c87190c1d38d929b1319fc00286071b11391e0f081e5022d391617c82fb1691079e0f381e10111134e0f081e50986134c1ef81169c870b0c02e4e41829605041084e3f815a01cc05142d786ce0b5a71ec023022538ee0bb8ce09c73152c2284c3182da30c207cc43501f133a60a18ce89c670fcc2b04e2d83c2079408c4e27828a07c408d4e23987e019a239c2dd05de11ca70dc32106610546149815103ad383e28682be9bdf0b0c02d486985b221a261cc2f9006a30e26f0c2fb06d2189a183c36308720c1a6eac4a91c012c7e1b38363163d36d60178c509b530cb44c64d9f85ba35f617784749adf0bf43e54d5f81f604526aac2cb05790b9e16c82e708e934ce2868db49a5f05bc3e64c3385fa30ca5c1c02f17061a625abc2a916ae3072692c17b1add318610d8c6084cb13841324ca385fe328a68bc1691c350a2e2c8828a9a130bf46de439f86220e7a009c3671c1d0046009801099cf0c146844cbd82f6019264cc4a91aa9010e0218d32991b05f46974c7582da3232632c26119cd21f61828dd487d710241f5468589e221f2221c4090d09025e04b8c9887ab110c1ea47dd8a1e1f72119c4ef046521a6173847290cf0bfc612483d90ce20f42c88868984b0c5c5c1cb57055107766ad842c82cb076c0ee816f02c92dde0b383cd08e92afe31d8d1a8fc31f84247405999de016232fc02f03bf0bfc6e4401585fe0a6c0ef81dd006600b418b80150cbd21d601a8dee855f0be415747cd8f9a2e0a3f8c2350a411fa632c87d08f9b1f3437947d185fe374a3e6cb770bb6323c55f47cb805e37223c0c02f131e19642ed876d0ad2018c3c082a88f8f35f461d47af8cae308432c86090306367c35247a59b1e19623cdc32d1a491e06225819a8ecb0cac4c6474d9ab610c23a5c2a119791d1616683148e731fc41ab884e8a3b13c428e472b8302357a387c17319011bce32c898e8daf05cc6d446378926124413e84450b670e5c2be456598421a9219ac035066914ae1bb82fb0c0114060c182ff062e371c32c800b0c12362224bc183184a1a92248c49705ce124226dc29f008a345a19ac30106690996129844b0aa1088e26e840d04461402131c2651c59031604f80d080ab1b5c06280550f021c3a02ac055004204cc08a40c580aa18dc36b405584c605fc02a82630e721f2c29587650e8a1f342c880c509b616cc36b82f305c2111c23685650e56069c3794565833231fc23c87d104c214a42b288750aa11d163a284610f8d1d163e3805504c61d1436b8de109691d163e384610fd11ce602a82631ab6) (ReplayFast.packedGroup 6 0x397e01d856f0622324624a848f03020f846484da385fe368a3f4c0650bb61fa272cc579051e09fa598c17302d62cc25b7c60106ed125e0008005092d2ae65b78ab51be62ae2711c5db191d1aa60208c2687ef1aa432b43cb81fa0fdc1e54ddd830e371a6ecc18b1b8d175e18b85d71a21350e6e08d430cad1c3e015870e9b9f1f840ca4dcd886a37626c5c30b1b1536fe0ba8da89b6f122413d857a9997006c02d44c7898e284472041b98372332a6d9c26d04f203ca6d7c9a31b5e269e2c589a69b5f160c4ae49a78b22269a6d5c5830b12255226ac20509aa0d126d3c1b5045a316a68dc5dd0c7e346a6d1c3b3062a36ac673452b875e0d8c2954c9782f2060c64b4d67805e0a6c1b386270bb20182689c3c11a25314614f82c30d9d30de2f3876d197d1ebe3d783168c070bf46e943c982560f241ff45b78b6a107428f4217846213bc2db8520827707b4301813a83df085c0f74c1f883a312a221c505078a110a263c4bb098d284626a84c3066110fe2c1883a879710fc1e5415782ae209a4fdcd7500b90e561ca838f05e927862788520855f36fc15742cd931e19646db81d583aa27040ea82cd02de27ea166c1d5186e018c2f085d90bb6171c60f8659142227844fd8239059a374a61bc00300ca27ec50889e117ea17624eccdc10cb23144304874d800a30da0eac9d903aa1d340f281e102fa0462433c16f19011d364ec81d5079a1d3401788669a0f0c44661474d83c231844d4802d02fa0bfc70a8317026619643a6811a935f05f40a483d9023507564f989d9135e359c101820103ee08141ec8d0703a926be10181f703ca07847238119026605540b38d9d135626a401780630bc21f940d58181030a26e46828da7135d36760168e149acf080c0fb840502aa391c10181f7080a05540f281e303c2044c038816708ba119c410882b10c2092c0f489bc9ac304dc70a4d4f942e370269fc16b14c5341e4f88a1585fe00cc6d141e78162079a4f9c4c309aa02c419881e693b3276450a80f705fe27cc0c18d071a160c5a683cd0713e534e6414881f04962162362c6c70d8a090c3644d2b80563202692c827103a090c4194d0b8cb2195c2ed8c211945341e0b589d899ff0bfc3d7831899f30ffc24c4cd785f236ca40dc81b104a092c41d4cc7830621da65bc6591b9a195a64dc16f14c531860be8c18985b308472f4c19828e26da5ffc29f00822fea5fec2f9062a367432b419b8eda066a5facc1f00252fae60c8d70950300346ee4a798b8616fc28d85730421242e0b78a5c866b242c19a4a29800a3612269c9b702fa134a485c64b1a7d1a063408d7092130bf417d8af891232424448840b1215281e2608c2c940b260c4bf840b117103de05280f7080a33da07bc0f7140928060a2813f042103de07b802f03be012c0b78b8484b30d9c1bd40f782de2ad2052c0a5140e03dc12c8a29131a280401780b105fe39d459981df075601bc5e483bf0766298c0208c0117ea2ffc02b82970ade25d2514c02f093e32045318bea84b303dc052802f00c6177431f825905fe18cc59983b91501096653c8d1917b503de07b8a07014a00bc6b38153095234cc03781530162015c0188a19005e018c4c685d9065630840f38cf51a3a0604614806b05fe318207bca07014a2ff44c68259005e326c4c68ca70bb217742ea863f05520f344c482210266191c254804b01ee0b145148c6081ef139c65385d9184212a40d08cd51cee10f4683818101ee34e2611c1cf01e207425fec0a503d12dfe06f89fe859b0b341678cd694fb00bc711854d196d2996162843094c3007c0444a07814a281c530804b17d22984025802f03be2ff2531c43914f929864c68153009600bc1968bdd00c60bfc2ec8b330c8e0d340378df514322f2a503c0a5140b2814025898d065a2a0a502c04b005e329c2ee85db0cb218fc4c68a05193518ce4c6802f19360bfc3194a059a320d6c6f88bdc86fb15341be40a582de0292501c989079a33fa500c32d17b51cae16082ba814b02943958cf6890f02c402f848700ad1cae0b38153156a0bfc39584a9005e01bc05881d100ae06040188c2300d51cae55a8153009601bc0588a1900ae2dfc00d8d4e8167060405940a5956a1cac531802f05fe280450180a48e572ad4017872b03be2982395c14902ce2ad450284a905fe00bc03085d90bba30842ea8cc70e56060407281ce940b0bfc025802f140e299450280a59a560292395c9890e56331a263c4c7066131ae254867a98c30cb45dd4c399ab61484277811696db09c424a4b2f869a37d24dac191136929f60178e64936f07840f28112936b064c10849b38a3a08da41ac1e11cd11d362b48d608c670d6c599462d8ac620d42c5858d10ad12b614b84ad1a39186e61c86988ba719746e045618c3618ca0eec695022d07564db89b5042101366b98341057d012e025804d02e61a5c0ea81e917d907560178c8103ba00bc59740a780de33e2025c173009502962e985e71b9d012e053806f009a00bc03185e1074e012c0a485db0cb226340d0862d193602940ea8b6d0ac10756017898d03aa18b60178c8104b30cb453b404b880a06842518c810096396455a41d5990218f2053c173014d02ce17f898f1b5e01b2053c02f014e320455a802f1902128c2e28d2503163182053c149009a02cc50c802f04b2)))) (q (q (ReplayFast.packedGroup 6 0x78c0ea8197037e0f3434041bf9c8e06fc71641e3838228bc16689da835710244c4419d830e0c2c6874197833a27a40e08a2f032e04cc0c3830b1a1e06ac00086110bb6018c4e6419d832e04cc0e081d5088e12bc0a7819d1b3a279450d82fd030e00cc687419d937226ac0c3819d157901b617e84350cfe194423d86870c2e30840c38c0b187601b40d68e1f04c22a041c38e290a5a1aca0cecda103a9065e0f181970382080c1008219144e0b3c0ce8263141d0b3e2ac84ae84c7391c0e08a2f030e133c10083cd083a098c253845d08b215ec51988cd11a2160c467426386160a6c51684351ae219fc313836713c508660f181c1040608040fb8205043227f43f489bc843308640ea8a3713b610dc64f421983aa08644e9896117d508660ea84351c760e9c2e941e3838227d44f481d5086a08641d3865d1b8227a20cbc197153a07040cb89e903aa111c2578405059e133c26189ed0abe153c0f14197838216e40cb41e387fa098c0f188b28b7316e44ed81830bf116e6101820105fa0614687819d00621c243838bfa843325842274197832e086426784c3156a157c1fe4219956a0b3c31e821904c716d42d588b284330b3c0cb81c1095e18f420284cf0986078c2af88b283c716040f181e10b5216c42dc88cb115a228c46488bf04321a6c06b86ad04c6222231ec63d0b6a16e40f181e10e4e227c450835f01c221aa393c24b115222ac070835f10d918f60f181e1113a092c4524197838228bc16784a7032e28aa1fec1e303c232e40f181e1048e094444d41978382129c1fe84c3040608040fb8185032e222c44b845d112a101c2918898859f0704101820103ee12c422381d5145e27a45198197030a0a6455a8287112507260e489b68383070431e818312860b3c50e803b060a1a9c68785e70ab2176c3048a2d1452380a167c1c1059e18f44a18203040206840ca87269287060c0ea82ff086e325c002800102c21fb660d8dea8e4f060c0f18bff0e4e278c11c8ab48c7b273428081d4859f070416789cd142a26a2167c1c1059e18f40ea89c70fda28aa31ec2cf038207dc10181a102aa25844fb41c1838218f44f489e7137518f60e08943145a12944ef8a2d059a28cc31e89b08383250c51682cf13e212940e08a2d13bf273417f89de83830b3c0fb84c3094a147c16681c1145527c64f489f113760bfc73689e493ef30c433f86871842181c2f184971c0525861e68e468fdb060c3f64943888e127c498c1d513d115660f281e1026631f408941c1946628b426784c303c6078460c81c10ab22ad42a585131262250c121896093bf10dc4ef83bf062619643b68e391379271e0ea89b0859f128c24d84a1138e0b3a4d6cc211bd51ebe17d87ae859f28b44d689e9139a28cc4d8802b194e17841d38c97059e348c51349ad935a277c4dd89a90066360c6108657195526b64d689e79a5626aa4d6c1e9135a0bfc0158c96938f126c51684a3029e391c1e6887b13ce060c4e389cd143a283c0178305192d271e4fb89c703d2282a4fbcc2913ee30c24f3c9bb13ce27a45c189e49c2b208c121882e934f0efc55745d7805a00cc17f83171b8e175c70a8657023e088461089a700d217f4310c267011a18821ccc39919c5216e42b88590b06216a205c40b10bd3a5e0b68173153d3a562a1874a9d2709c42be4e918a7630f2747c02d0baf0bfc2eb4e8d85e20bac0144e538282357a6beccdb00b50dce1b98c0085e70b8417984748acf0b9c1c48d7d07490e161c282690acd25fe1b683a48ff3056c0b48aaa8feb10141ff88b48c5f18bc4bb438985b20b741d2438387120e0c3fc83810fe9214e3e68ab9076e2ad21c1c383070a214a427c26d03291f660b787d88fef01141878e528713216c42783890fed21761ec84308817102c42e462f8c5e25fa6bfc847081a1ff24d0c0b10595267e20689049187230c4d0899e965b153c6bf48b9917210244bf42d185a205dc0bc8ab0953b2ad454e898f0cb2176c6478b2c8d031a046e04dd79842189c03483611bad39d601d83e4813b0bbc04e4645805a19146534c9180760c146484e6785fe18ec31f8c210c8e196c6c88df507060c52708c5f71c2135fe55a8e671afe2ac2733cab51cce012c73a82f90d5600b451e8e7780de02c40a382c300bd39d65b5804b1565399e5b8804b15750c1e14d830697d72fac0324d7f9cce263a2b9c57304f20e92672c92f048625521c9c3931afd267626884cb06e1231626884bf0661230e4ce88c3080e23124cec40d0816267266bc7dd00520adc050834899271f3411c8b2a96c303240c18ce4968700040ef4b2f993a176c5978cd6955f2abc5b08b431a36324c5574e3f819a033c7204d2d805634b443e4cd38772334a642c041058232126d7c6b905de17da597cb2f0bb1339605e8ce502bd269e08f81a30271268e12a824d1241249e1228253049e249a4afcdaf1346269c4af4b3182de2cc26d7c5631b5d36ae2c58daa9c67050c719428b84b60a2a181c29d0605302e1858c0a87970f5c1e545b7846216da0f7c4eb03dd35e61b68d789bab00f471f4d0389e2386a5c2c17d1ba928b60ea8a2c91ab0c3c46a4b7382da340a29cc53905e92af630781aa82b72ad455e8b72817f01840328367000619340ad80be965f191c5974abd957a197c5c24e6987062ae2732c3b31571) (q (ReplayFast.packedGroup 6 0xf7e58687930b6612f4357878884f70aa42c983de83bb09ec0ee41e583720aa42c981e507bf233471b83df03bb07743d88391872211da1efc2a9119a09ee212877e83bb0f3401381dc83cb09ec0dc82a90bfa1cbc38087d50f4e141c0488789161a1c446ad821b023e079439e439188ba0f7a144c2a109e109ee0dc88c904bf039c36741b9855216440dc8751047e227a0dcc2a9050206e444c82a901c622720dcc1db05020aa42c8889d113e0e44467870304be188410e808d051217240dc848309121c4c091870883730474154862105460a7c201871302460484384870b04f606e21c8c2a90c420a8c14f85050a0e1c4c3d4848308060e44103857e85130aa42c888cf0e060874123825f113e0a0431086350512068463f828103061c22467c2a901b222722d9c27d0b6523363ef85930f71227e44f85910b161fba465c0ed0d95107627b82a106610f7e15184ef083a0f7a38ec0270e3a0462464c29f084a0b0a3eac2a1053e1f52278c4f1066104e6110813891770d443d348b9804e08c461c48b384da2db23f5c0eb00b90e5e1cb877487f70a8c14f83fa8f831fac45987c50b061f02459c5890b1e1fba3f5c7e70fd616143de48ad85460a7c2428c0c91572ad411c8b12915322a43f7858d0f8122a62c985870f89227644e87e70b2a1f02452c025011122861a787a2913f1fac2c387e68e67062c3994477846611da44ec5910b261ef244cc6f90b221b922afc16b0abd0fee24183fa8faf07ec62b47d587220d0a3b3c4090e211ca628585310e95028610980a08e2b0a7c02982c68e131c24394470b8e161c5223bc02708ed1c7611981128e271c743eb470b8e161644389471d8faa16443b346d78eb61e342c887908c431f7c3ed85910ed517f63f185870fbd1436182800488a71e341a9c3530ef90b6e374835f0f19083e286820b041e142c65042a985522abc38e829f15d2331c56e42a98e3a0a7c5748add007637641544139823e18842fe813885531b5c38e889300de292c016829f05b62ba456e84530552226457f8b0509460b8c1768e1091330f3401d83cf07ca2c0c69a8b04912b35ec696840912d51c7636b871d112a225e5978c8e912b1c7436b8c9517c11c7614f8bc51be61b5e5d08acf0dae2abc14f8b9502d6060c68586988daf0a7c449806f159e0bb416d86d7176e32340be82c71a5e1c7236bcba111262b3c0378a71053e1b5c5ca4453853e2b7417582e31cce114c57d489391260a7c16286ce9127314400e80b11a3d222e14f82c28f3f1e643cf888985420a7c1af83530dd637f43ca40ad815a010a43cc041007a32b2395c0410e5521be2b5854290db08cc23b486b805a2d5a401c681078e123a3f6c50d0a1228123a6c5af03951d161b78e048e67060c5a047318f9a05d455746a1850e23aa34ec20707fe1f82270ce2b134a022225bc8b912ed112e020812f07fd0996184836316e506760bc819d030e000462342238896138420682230d421a74339867107a612dc132406d80da364a393c86f06b60d7c47e47098e66164439842298296017c665822902251c1e4c3897306be0d6443c808312cd1ae611681bd053116de27785b68d5b30d403244e99ae60afa09dc4e902751a6e11282988d0f107c1614681891e04b424a465592922614123893a8c7b0f241ff82a3005104f612e811f043604f22bdc43d0936123a0b0c4a70aaa11b2002c1790306325c21b80050002058460d86a48abf15ec2af4617805e346c70146119322264c2c889508337066c32c45f981da01722dec4830b790ae6287850d0571174e025815a8b7326644cd859112ad115e22b846505e915ee2bd88ef0b0623b22bdc58b0b0e243a2afc91311e216444884559844a08b408b452d805a3092269c20703f20552267c11f034e04e21bac6410c7e182c32d874506e9130e17f81df1ba6000469344af886a0bfc0b9818b0d6e001400087ed1b0912ae0bc8d710cfe1a1c61085e31876000470141ab99aa17b4347843903160c2c0d5847c871b0e340c085630929125e02082c100b9114e31d863f0d72196c1d58256889f0cec15f4045808a0fe415e43fd87722dba1c3c43702e23382031c6590cae176c3048c21092e018a167c16b0e9a3542166c02f06ce3742131c16b005632a210cc311093a330a0f2c1d904be30bc05041e38b3a370a0e5c2310a3d07261388ce28143139445d409b8142026a0c4c189141e0b344e0419f83aa283a0c4c18903aa27cc0cf8a2d136227340e4817d005a067c2698e2d0266280a0e0c435061619520c4c19f009610dc4f989a9005a07040c489d7029226f44e9854f12c2114a0e4c405014906fe2b78cc0833f26ec4f68ccd13c9058e0b181c902d606fc0cf8447126107260e48a2d033e058c0b689ba8393111c0ea89cc838305cc0e0419f82c6059c0f281e1033e0524089419f833e06fe5168163037e07060b889bc837f05cc0b1419f82c6059c60c84cf098608040fb8447093e12ac0ea857b0a3e28cc165819e835700b466a85e70bd215a42ea81ab0551067e51782030402067c0c58817123e24740e5858b1231065e0ea8a1c82c706fc0e081e3032e062c21c8c61028e28b472383cd156a113c33f860702c608e44f141c1832e078c0df89cd136200ac10c81c1040608040cf818b0392200a10cc30b02fa28b421a8e5c837f) (ReplayFast.packedGroup 6 0x4bc01441ef803a338c29c857c83db377c1e38a0483d716f42e141e5830221da0d7c90111fe1024447409f84a20282042c337067100963f281ae803b0094449821b00a60072013c3af17f900961758027013e0a8414f81eb04f6021401281e5195a145c10b82050e960d0c2b683c10b7d079610e81ed03ca048401281eb004e07bc3e941ed804e09ec3b541e5843a027c13d808503d6009428b802703da079210ec0270e21079601386f7013e07ac13d8085004a0bb4171821d034207943d38355003a1ee420b85a5091e066210ec1eb080a027c13d80850b020a320f7c417003907b615182a104c2096c3f18c690e9d0096013809f04f6021401285ba83cb009c0d3872e804f07ac01384250039009e10e81e5003a097c0f68027046a045a0f6c1eb03da107c00e41ed83d60d2c0f68025813e09ec042801d0b861f6c0f787d500490d2e0f5809f04f602140f685ba86633074183865685d707bc00e42db824a124a154ca170fa1086e10d801c83cb0a8414f82eb0f3e07943de834d1bfa1ea20f6c4210039027e00e809f043a224c0f6821a85130d8c17d87a484f70394449426f86ce2dca0ffc1ff04160a620f6c05103d9097e44984290e2908760738892813f027c508826e84370a7c16241ef91260a7c0f7409f803a224c14f809f03df0144162409f8a1614c404f88a483d7222c00e416187b20582050c4e5014217342a841b9830e00bc6b2409f85460a841984097834a15840f5401d8f12058c00e825f013e025c2d1827b0109025e12f80970efd027e3ad877f0f26027c04bc78d05b61dfc14f83590ef6025c1a9409f8b1a0aa42d58791013e094439b80810dd2021c1ad877a813f163415485ab0f22027c35a8c770d6219c429485530ef622dc10d821d0e1a1ba42138e20813f31940dc837f07021bf40f7877c803b097c449801d013e03ac3c4816305121ca204fc01d04be1dfc3c987890b620aa42c48e350f1900763c8801d013e16a43c4409f8f22007412f877f013e114c2da87888663078427c84d6863f14c42768d3683db027c20e81ec85d707943cf86d506b22282144c4f709da079213dc4ed0e5109be27b8728846b0a8427e8330843f1a0431e848e842f142428585ba804b00943d3421583fa08340aa41e58f3e07941ae835b0f79079637881e50df107b610a86ed03da1baa10ac21503da0d543cc42158f460d6c3ca409f85d60a84171829f068632b404f83a483df0a8414f809f069507b61a8834d0de10216042801d0ee50136102804c83cb0d6444440ad80e602b20b0c44102c107760b4897883b3142c74841bd84a6268a0dcc585070904ee276874c808b0c3c022401d8a8a0072077ce8714f1023e1828e5e809b07f4026408b98c233b2012c3570ded0076042801d004a022c3b1876b011e08d43ad842513f1023e3b586e5011e0d6c3ae408f83721d6a045c025010a0074144808b0eee1f543af88cb0eba0d44372402581d2007404582eb05420b8c14f802504120804138826f04d603bc3e287570e0a0e94279834b0e861eb41258e68804b009400e82310531009600e8025037a22e2012c01d1ab61c7200ec085003a0aa4047858f0ec6039c365401d8552023c2c780e9004e007401280e50da502a62e580a8811f02143b780e50db9022e04282a90ac6022c3e0808f0b061dbc07886dc811f158c154808b010a1dcc04787c081df0bb4175820b04d63a52047c0f10dc1022e154808f011603bc144879d1ab607643a084eb181e085c202813b0f210766154808b01de0a243ce84e3011e303c10b84050f1204ee586841705521f7c28185290e7a1f2438887d303b208541e2813b0daa1e9c18f85cf0c3219bc0f6854b07a504ee19588a481df1f7c2c287b88117023c2928791011e149404582890ef5022e1548585011e140c150829f0efe303c20984270f0a1c340908d5b0e6e076410a80ef0efa32b436a839301161ba437e81ef04d230ba077c2a90b0a1dfc1a880ef0dd1023e042876b11921d6a042c2a9010a158c2c3889f0bfa23243c8408585020aa404787ef03ba18843f381e50f9e0214202840707f61c4a042c08f0fde0aa40ee82810fce087c0f287cf0dae188414f8085091209ec384867d0c0a0b0c21484cf0e15021604787ef0552077444e82810fce087c0f287cf0dae1f543d58621053e36043aa8357069e0b1416186fb0f42012420a8429010a1c4c385813b0e8109ee31084790912120c3848713024614520f2c2a90502077436b81dd05520a04310829f0d0d077604781dd0f22108444541dd811e1f7c04781dd084a1e420eec08f0d2a1e445868027022d06e6212851c8277102409082430275023e15485930372079404788a9119a36dc25e86af03b9023e0f281b9051209ec1c888c9115a1e4c3ea8db7097a149c29e87f10d5e1c343bd87830dd21df43a3878504360484271808f0a0e0c7c0ed825b09710e4613d82a905460a7c2fe879d0f921f5460884e30f121e9c3e98b0d0a0e0c7c3b383c51ab61cf40ec80a10c3218742e786730a8e0f4a13dc2a909de1fc41c885fd0f3a1bdc3ea88ba83cb06e415481e504f60a241ef83970bfa23243c9439785da0b8c14f87d5072e238c2d985270886100c20783910925110e171888b1192105c31b440388f21e24386877b0f061df43a3848309c60c7c0ed84430f09))) (q (ReplayFast.packedGroup 6 0xd943258ae9004e37d443e808f07ce0f8c0428ae084eb004c0bd8aa284cf373c2494261822e0f24461425791ca014c40441e582d22d320edc207078e1f820bdc169156902fe2fa85db017d032e0b586ac802705ec01d80cb0026076c535802f03ca03dc052817d07ca2a1424f835683cb004c0658d5314a9076e06581db00261bcc2ed890b00c905ee34f8012827b05ec35640cb8196004c0b982748197079400980cb01ee2e9c154813c83cb032c09e84790886032c09e81e5027a004c73a8b7102b3056437941e58722004a065c13d00260be4065816b13b1076e73c8012827b04f400981db01ee284a0edc15d0026225c5d48b75039b05bc3f441c388ea059c356413d998e04f20acc16f170104f600982f901972a740b786ac817305ac6da409d887a127424740918852135a01ac5750d45009e1e8832f0549004e34c813d013a00d40248027039a004c15582f9053a196432b8c210c8e30a46c88df510fa0604061833307c2056418882ef0aea15e421b8d8f1bae0eac0488a91047a02e406582c9094613ba065c0e7104d024632b81cd06220a7404e803505f2009c3238df5066610dc6eb83ab10fa0f846108c290302364406182ef0ac6004c272809104ce048c32e866b0cb21db409e84791b4a032c2fd8679153615242cb8c5d0899056657584371b4a2a4a09ec335013b368c013801305f205640378147013a04f45798437063619643b68e5b156d04f617c8013039a009c0ac806f028e368c04e81c3088e06843e883b90cba195c3358c210c8e30a46c88df510fa060406180910666141c1f082ef0aba158c11f81e50a92200441785970b32076c289813c83cb009c17c825b0f99070e575825b1571027600981cd05f2129468a8181185217a4610864b0cae37d418a8333075602743e88aea82b3009c17c829d148610dc3e884cf0cb1009e00981a102b209840138aef1b462bdc0e18b03077a095c32c8663152e0d9c0f241c38026073427282ea804f004c0e6843d093e0574521802706d629120aec17d093e10f4045806f028e12ec262898b1b62156c43440279486009c51c4159839a004c15582f9053a0de402483f715de368c3e88af70cb2195c1888c210c8e30a46c88df510fa2a5c0c080c306660f846d282ef086605640ae85790aea17dc11e84a30592237c0e1882689df20ac073893c87ef004c0e682f9087a127c56283f7158e13bc18883bd0bee36b21fbc03b183a195c6108d4715150de600981cd159627140458a3e80270fdc009837887ef073417c8da300262a945778aeb011e2bcc1fb831a80271f4432b8c2109e61a9c00944f38d4e2a7a1bcc501154907961bc854d02b5004e54e8013151107360e68d4f16020be414e8af107720c540f28658884f0d9c31141e5886e369454c41cd9a9e2bc46a781cd03ca110c5248e4f159907966a782f9185a109a0e6c9dd088e075457e84f302fa2b340e6861b14910736155806f028e37bc67a81e5039913ce6638aac84c300b4130444380de0e02220c4410885107e21c84ce825704ac31e436586ca107a278c73910ad13be563808f159d0bbe18883a905de1262272c4a507821392275c1750d5913961888dae86d7023c188836b1495138e05785f0899f369451c44bd86ce334a25cc251103912a66e48af0890315542dd4219887a086223fc1790d5911de61b86a688af1a9c30a85ec888b0b5422241bf885206fa171c2e31839115666d8dee88a70b1c3fe437f879e0dfa13dc31104f5112616e82d90af2033c1d4444587720cb42244429862210a2221c36f05e910ee2528c1688530dbc22282f4884f1a9c5564425951610e46d24421832a124220fc43b0c991076188898b082b30f417a44138306342a0cdc31b0a96066a00ec01d1ca9104600e84568133007404c409b803a026a049c01d0125103e00e8cd6872b00741ca4403803a35da1fdc01d0a6504a600e812887bf00746ca43d3803a365a1e2c01d09010c9600e8324872f007460942f5803a0bd207fc01d01fd00a600e802883df0e6c0f743939b821964167c5db0c120b3a1c8ce7501490e1e0a3817d07b2389c1c2c0e11a410e060a3817d09520f6464c81d11ca630aa1bfc32d05490dae2fb83bd0cae095a1abc43d05f21a646128657079a19ec2fb43538cca0a921a8c3c90931003e0c1800e869b0cb466940c185fe096a007c23906d203246b485e70bea182400780c0869705a421c818703ba171c30386090bda18a4307868b1b1630ec6b4836b035a387c23f80c71c520a1c3594339877233fa181c3030bcd0cde32c86570c1230843e3400b8cb2195c3048c211876002c72642ed98420bae32b87d085c7002432b408f887a023a009c2f90d3219642fa801300063722157c3cf08aa0c5a047c49d011d009e06480268023345c1b380110c19057e0b4823903061a9c2f385f50c12004c007c00f02bd02f62f580bc8547150412042a186c60ebc1bc429f80220b5a146c32d0772374213dc56f1005027604e808e84c30be46128cd10d32186c1578a6f078a139c32d81210baa17fc110887483630a1c0d8425f82d6320209cc5551a7901a601982ff0cae196c61085d500d601a44c481391a21096e18b86590eda0e1a093c12708220f1a11ac4fb19b908765dd83ad1779086e2c3858b10c9081641488310b1220b2095c01d0256) (q (ReplayFast.packedGroup 6 0x2dc0a08267110602241958a11098e115e06684fb049f115c12782db1569093e12782491bed093e40c824f10490b6e54e8ab90a560b6a22bc45709c913ee0b383d30d8a1392128c4f7034f09444a081a7048625720d3c92d1146069c48b425184a2092c123892a84a313ec128893689f7248444d81a7122912362468ce5127d12362468251049624d2246c923048e24a211ac235091a2ad40b48b5089ef2cdc5518da91699139655a8ab905f614ac3568ab6891b08d45cd8e8515c50f7e23682df05c2007217cc0c31d010b6e0b58ab685532c945d082f915d10a3e340819509290a361278245124902ee05d8ab484f3206c70a824704a2206205dc0bb157109562e1856b1a7908d611a8c9d175614ac5d2423595ea14ac57641d78202042c01482e108e1051610a814502a9074e1488c5b04e23662098c30f031215e4098418984fa09e424a4145982a0b6a061c01900e102ee2e187cd076e1842059c4f718d90066187849f02fa02ec00c84ef0502141200cc0bb02ba02cc187843d093e262c0d0818902fa00641d881f303e235cc043855303420624187843d093e262c0f88d7302fa34d417083df02020b2c7158ddf046902ee0598ab5061e127c0be80bb03260a341478d990ae215dc2bc80df01ce030c27a83b504a9030e16f8d291bfd02ee0ae817d01660c3c21e849f131606840c483cb0032074c1ee82a9076202240eb8133028a280427e8d731c4a14e42a8853d0aaa14c406180d90f862ba45f08b25017629fa0ebc0890342062408981d703a2006c14980d70a8d0ec64d083b0855306840c4801901ca035406f81d7011205145008d730a79074e0be830f087a127c4c5815d0342062400c80b305be260408d8133027e28042928cdf1bfe0cac27b85390a7a035406c80d7018a074c15f8181091a17041548ac314d22e6401584e485532ad427d8c9d15be0aa457042ef82de2b0a11ac2ef15c502ce187843d093e262c0d0818902fa057405983dd046a01ec043810f010207c42778d730aa7100c16585230f161b9c1ae8778846b02cc1ee830f087a127c4c581a1031205f41e5855303f2064c14687e109de366406f80e7020615c42bb851f1c0a13d403a8e25011200a411a82b510e5154e059815d061e10f424f898b034206240be83cb0032158414980e11ae6154a2b0c17d03420624187843d093e262c00c80b307ba05741e581d7028a04fc6b98cdf0aa702244438551846a06f20ebc1a103120c3c0eb81cf0226035406f801b16fe14e411b8547936a14f670d80a28a73340c0de453388ca13d41fd802102250ec60228cde81670c3c21e849f131606840c4817d1a6a0b7c1708c670166389c299801909b60ec410845338326033c72c4525827e28041d8ccdf07610a162b783c10b8102ce24f817d05be0c3c0598193051a0a046cc80df023227fc2b88284816705f47138d3505c2127c16f815d061e10f44c581a103120f2c00c8d7309b60f7c1088cdf0166028c19f82cb0a2a27fc0f984d70aaa0a0e1da828301ce25b228ac4f71c3502ce24f817d0186035406b80b303a5141e4ca89910b162542140c49f032636642b88c7882630c3c24782b10751006600c802300e6280408981f1042226d409841bd85960aea04ac281012a06f449682491271141608782de89fb05146b9839684ab13f412a892f049e2552281c96b1745095612a8253125113f646c890704a2239a277c49f032613ba05ac9ff1c1602d2140c281124e025227dc81f101a095412488590a6e20a2279c80b103a095412488490a6e209a277cd9904e2073a1a9c32d06a5139601983091312174403544cf805a3582262c2c51a4912ee11f87530479129606785790745113622688ae88af201440382431011113645f85871181110e24e83c2883b00ac0ef43fd9b5229b21cec39d057d02ee1b380ba871b0bfc610864f071a379a1fbcda9164d0f9e1408e7a87cb2b8c2898ae887c70f8c59a42d3956a22ac59b8ba1172e2c4c0c182d287c72dac588800f17190f4601782ff03d22ddc61243b1819a010a1c8c7f704210de66e48657000215921bbc367065a0ff21b5c3c709210d967398b1c86af060c11cc23905a50cd65208aa315c62a3c574813704720a1c453822d12650a360c9828f03a504b61e08311087a1274683856f013a04b46d9819480070d9c19683b9051a000c1bb42d382d20b4c739862a865f2cdc5518b0b05f300bc3ec42ab99de01dc01442a1987e0a820afc46b07f631ea013c02702be05f424f82ab087a0f64700814918d605741628c91063e10c2142c5311a51000e330800317e9057e00982f9151e0a14551815f15690be614280131a76325459b428580262b7c0098b4d00260a12175c42908390aa61d88ae8804f004c01382a914ee0bac5ed8895172d0bae013801315bd0aa60098027055205745a640278556009c19782f9058e127c009817d05d62ad2197c02705560be41638013156a127c01d8305087a0cbc5708a8f017b08e406480bc865f004c55a831119222a3c11f823912750be60ae802685df02945cd402780260aa459b8c95004d0bae0b788f48553068469d8026850b354c5cb4283878620fa13ac07506e1023e4ce82f4810b167c6e1402780262b0c56f8ae3154609d455a8013139e272c01d8305053a1a9422b85e70bd20a0c14382850ad2) (ReplayFast.packedGroup 6 0xd7435d40c388860282048c0a1093a008c34a81f302c600641e5830f00f6021c07280d501ce01c4020820101220bcc01480f50202030c6bc8bc10acd030e1da80c3046a2abc06881ef111e267c47f40c3861e158c241823f057e0ccc06180cf01a603fc4aa8245127d03fe12682531269034e48389050b22239a067caaf01a206bc0f740c3956a2ae41c5836306d22c3a048c30f040207cc082801d1d1a020c1da8d7917820e92041c7970f760d74377407f8476033c06681fd0422135c19d87f6804b01fc46e40238142127401180b1004a11846ff88871a51009606180a1093a008c0698c53008232cc0998083016200640488dff110e09040128db3093a0f2c187843d01fe071c06b84990ace132409640258756036407483c30af209fc0c08279156a2a743e6831d107a197410d80248123008c02080d31966030c050849d18a6020c058843d003204c404841a7876a1232048c463093a058c1e5830f087a02446d980ff038e035c135849909921294096c383076a34e455c40ff81e608ec13e81d681230f2c22380e90786024403e888701fe090436d86c90d8e0a2c36f4091811213fc6bc801f0121034e06180830412008c02080a1061e014c07280d501ce38641f68485090609fc1518241074a13341a240d1955e05a43e640c38106008c058843d00320104050849d1a1a046c08b8dfb0a3a221c0b3846308c20084195824119fa039406a80e706460dc42bc827f030202b424680c3077e0b4c197898d151e08e456f40c38552030c1dc8af281870bfc0e140ad956a1f341df82348107008c058843d003204c402080a1093a058c63180830296390414c8e0b0656030c056845701e502b606c80ad0785030e7058041061e014c06a80e71c320fb405684831a06145444381a7076a08d43e64083816201040b18d0d022e37ec28e80e501aa039c07d823703a602b410840238142127400c80c309a6008c0708dfb0a3a006406184d3022e0084050811b08c635ac01180e11bf60c8c195843d04da0c3c1388499093a03a423082a300e2059c1048273094a0ac41c4885b040a0944455898d07ca211a011c0190186134c050849d022e046c2318461004235ac151807104f20cd454e8023010603cc13e851d03ad008e55a81170046046c0b38089134204b46268250818710f400c8131014212740b1830f18c603440698c5901860ec40798335130237fc28e82cb057a0fb4241851504f21f3441e821b10650cd60b3846104f2006454e8ab5075604b20fec36f1a9904b618e86590bb6019455d8a3d099e2ac2069c0d118c610f400c8131014212740b1830f0236045c6ba816708c61184011802101f635ac66f8dfb06560c8c038819501a603a414c81fd046204b424c827307460ac41c4885b04a22ad4169898d06690e263e68d3904a20b4c4c68ae884a309446bf884086430ed442d4273868a0ed427841ef9656324c6008b61180d04b6187848307320afa069c0f30a3a08dc10880430785034663180a1093a006406a80d901ae034c096821501a238dc24e830f03de260408c8dff004209cc0eb845f07f634a2139c30f09060e720f7c49d087a118c23081d704f20e6c3e6874919f9075e13c81d6825b034c06b80d901aa318c24e830f0236045c6fd846308c200846b582790f9a07bc28e812c847b21244238583109508d62dc8dab132e161c4a942018a1e383a0ebc12d0f99074e195811b110e0ed40b38461047a12342724131861e083a096c62d1079028621e82f9008208d468680a100f6075a08ec76904861cea050c2f9008208d4686830f00320474058843d0fc239f415880a1089204b4098846d161a0dbc694885f0fe60d7442640a1846a10f4187811d03120be4058801903f2074c07980411a1a262c10083cb088e0f0c2c08571092a09cc190887f09da09e4415882110c220dc431852f01410c86190807501120cac36c80ff049d0d665ad8aa91b522cf2190c4811a7a16ea11ac2f9061e10f408e80410fc202c4073823500f6021c0eb805d1c563a2211ac2f9008210f4187811d0312039c104823500a60fb41ac8321068a14542bc838908d90d6617c8041046a014c1f68019061e047407381f903a602c404487dd0af225d44fc896d12ca0d644c14251877e0ee4600423580320be4020843d061e047407381f903a602c43f0805d023637ec15881670656221c34284a50976139462f81a7876a34a4246411d85f20104187843d131600641e58447034e07840f981f100f6021c04081d707be015c02e8e2b01aa039c12883f90d02230c298811d09ae35e411a425180820c3c4c582670562138a08ec479023a136c1fc805509ce0fa437a835b0f65069e17c8019087a13ec0d381e7861e262c0208d0d1966050413382b11baa079a0d3c4fb061e10f44c582f90162006407281a7015a09440f3ce41098e079a128ce47022e37ec07d8195042208644d941a781ce0394187843d13160be4058804100320f2c0d3814100a606541f68d9909aa1f74720808909c20cfc44382550af9069e07380e509f60c3c21e898b05f2318c05880410032391c02e811b022e37ec0b3802301f60cac272819504ce366415884e3046e0c7c2468251034e13f40328c9d0bb22cec282c009161113f6438852b154913ee187843d13160be463180b10082006406a80d71a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc1a7896881ff13cc06840e395ae02945c740d98d2a072c04a40d1956a2acc5bd8ab916d601360178b56803310f4187801909360fc43f080d1009a078410189af11a9013618783f10af614c424d843d0fc2262c1ec83cb01b201342b78ce9085a356c2768d75089e135a06cc49b061e10f41f887e10af6262c1ec8d050796370c04281e30b42398c12a814d19d20cfc27440d1888e03440ea819f139a333451340d18032126c21e83d908da0b8418783f10af61f844c583cb01a201342b7857519d210b46ad8df91aea0afc19d84db0a31034600c849b087a0f6423682e1061e0fc45c282670fee1f7426d40c3893a344a05dc8b3051d02de0388827106621241458846815b06242bc83a881570db43a240918db20baa044c69518a6046a041c849107e164c419407d804221b43a440738202204202ac4d3042a055460a8125093100a61468948803f239446b824311bd007604888f280330154014801f061e010400e8019079610f4039849d0b6e02c468680b71966321c08181c7053203a424c84c9094a0ed431c807d0da501ce187843d1166035c0f3402981ca007e02a8041003a007c0878d0d003e015400e8e2b00820424088801900e6127422c808100f6021c01480e70e92020c068872680e7007c02a801d021e38ac0208109061e04441e68019087a008c0398545010201ec043805d0052039c31c87b501060ac4393848f01a215bc04480ab05de079458f835281570ecc1dc850310e102267328ab480e707c408881e1061e080421e8dc508e60b84201807500e638140fe85430fba15dc1c8401f861e0154020801d07ba006405680bb0156127422d8459183e02c4061801f0112386c15f848303e5030e24e80d88157015400e830f016202ac23280c309ea0fec4438a6081870154020801d015a02ec00c8d0d0156319c232842301620a142aa80c3003e09d46b540c381fe0222055c0ad00aa010421e801d01763434211830f1b8a11cc1708c490046025405581d68177043468640ad80aa007400c843d088e02ec061849d08b611640738c1f015a025411f82a3048233f4293861f01a21c5c38c809f0e4902b63e68749046e02b2061c0bb003a006418780e70186038c232853309ea08cc1fd87b501a21c8a071c30f003a10f40118095156a1f3462583bf0c21030e02a80b101760c3c0208201003a030c2aa80e313e63812071c04107ba01d404483231c36104415d802100a6044a061c0e700aa02c405d830f0082080400e80191b8a344c2df8c49047e15ac04a8e0500ea022419580c281770c3c02a80410402007400c843d020e11a4233845d004602c406a80e701c6312c05d81fd13e60f741e5830f087a0bac178823b1c0902ee0d380ba81c70f7468985bf0b8615ac29181f71c0a01d404480290656030c08e873481b308dc0f9405585f2127400c80d903fe006417c849d01b2316400e85b708b2116c22e8163061e10f407280e901c6038409881f10532316c13884990346015420141a38d821af435f81a30d8504c61e5830f0226022400d80210aa235ac2a084290a7606f411c80d1040a0924126882281b3006421e81310032007417c807108b2117424e81ef03e2020403d869501b21b2436086df0db6164406840d980320be40b1849d0d2a007422d845908ba10f42238d6b08060a8c6b981d30af20f0c06c41ef803a0be422d801900e2116422e843d048e02540f782a319fa1cfc36442478032007417c807108b2117424e87cd048e0084641811304661b6a123c019003a0be4038845908b6117424e816307ba0f2c2238d6b048e006c08984d304660a8c0e981d919c5091e00e82f908b635ac00c807108b2117424e84470546307c18781d30906355211dc33b074108e640988050496201a071c07b1c79031611f828e81570c3c21e898b003a006468980c3065608e426d808901c602ac062423980ea21bc702414589a608b40a241d3825a1f3406881d31012204c145880683e704b40f9423780820c3c2418325057d086e41b885f0b16218a0f9c7cd01a207be4048e831025075e3e681c390c2217c2c88836837b1f34429885a820320242c8881281ff0cac12740cf926e24ac125895c818b16fc2e185711961030e55a82db09c9028618e8ab4812325140d2891a80ff0ef41db8aeb008b07a45d14043974237b45744023847e1d4c631401d80460204050849d00461a54187801d08be31ec1fd8043110e033a021c45f061e127463d83fb0a6a14c423086950032039c07280d50c3e0e941da80d10e3d0076050849d00461a540f881f302c600641e5830f087a024403d8045008600741798d9f09b6055466d8115037a03d403f80d7053209c4346832101fd01fe09880f300fe031413e81c2803b008c048807b008a010c04380a1093a1a540f8816300320c3c21e8131003a35cc6d980d904e2030a06ccdb3061e03cc13e80c38932015615a82b710e5007608581050d2a007436980550d7e1b6c36886df081a2c1c1b940458082015c080810b05e600a2021c0e901b2008c043807b0122028424e869503e207cc0b1801907960c3c21e80c31af2010c16580450572084426b857906de033c0968cfd01a2118c405412382460fa20e9c82d10ca091c41c41c381fe04b641e821b087e20e207fcaaf01a207bc40887fb081a203a067c6db0da2) (ReplayFast.packedGroup 6 0x73c0c881ec803b0064161801c809b35d46fc8117025603ec133401d818a007421e849d009a040423682d91166262c170810703120442062c019003a127421e810108da0b6409882c3018904c60fc85710d3a16ec25f8522818b009c00c804d02fa059c00e849d087a040423681e505b2262c1708107018a04c40c4c14b19de0f4a098c189040a04c413c41898b86377c1d58188840b08ac0588de28263037c4fd4123840e09c4136836a820300740268107021a040400c82c30223127400c802702221fb45124111852a0a4400c8cef1bc603ac6f7410180320b0c0138019009a007424e821702ce07940868111020e111c0808cc500b609e404f827719dd04060138019009a007424e816703ca039c08085be820f01340be801d093a00640a64101847e1952026c01d093a006421e82df1a8221a44c581db020204c402682e1034e15ac7028295020e07da026c01d093a0b7c6a082e1087a21a44c5801903b6069c2b58e050262072408083cd004e01340fb81230b860b0c0d881ed01da07ec6f141f79c1a0812026cbbf15ae2f245e8804d171d07260a58103055639020d8c05b045233ba0d1cad515a22b4c1718a8c8263040400c801d093a009c163812d807e23d2091c22b020f01d467784028203007424e843d10d2262c0458019003a127416f8d41034e08fc0138297058e0f3409840d3968a0edc5a440cf8d2a0b0c6298c4d13f5003e0078a8c80e7272450683d1143d0076039816702020064013801d037a01fc0f2811d050e033c2a6883b01d22162067cbbb171607a4569401d820201cc00e80ce81432ad455984130141033e07280270032059c0de81ef03ca01fc067877501a6039c083411d968a2a847228b34820f0064013843d0c22118c24181fd050e253c4a6840712a5034e34a83c30919033e013801902ce06f403f81ef087a033c23181fd03ca034c073823481a70a1c28880d3026606c430987e50ca619742cd854d063a2eea069c695022e0f241e1844d129e10244a640cf887a11b44af82d9091e0a3c34083ff03f212fc28f4073803a041c0808019004e034c067877500e60b7c0e3845481b3101c0914073833e1a540f9803f00e5033e013801905ce394c17980d9023a046434a81f3007e033a06cc027003207cc044812c81a7007416f81070202006401380d90eea034c07581c719b6390a069c1f3033e1a5401f807f0786034a0cfc09516d62ad4559803f03d101fe03f885315a22ef45c48a7d1775036601380190202041c00e81f305ce394c17980d901e2047402981190d2a067a08cc43d0232321c1a8411d887a355c66d812b109e126206cc01d0112036201fc11d007d03661e183b5046900fe54e816b156500760808019004e10f41ee801d007e059c234845d021a06f40f783cd03fa034414388370ffe072c3eb83c7081500fe00e8107020200640fb850b007e072413880d9040a06546e283c5038e068a06cc1fb02820e1201fc02700320f341ee877501b210f401f81ff00e60474068403f80320f5c01f8205028237ba0fbc0270032007421e81a7189607fc161823c819f20444098583102900760808019004e10f40fb801d02ce0444234845d079a03440de877503fa039414380ce803b039400e4169858605a2102c3c7040905a66f1805d044a336200ec0190586007208ec16902de2a8200ec02700320f340fb87750202041c08e810f087a088c6e281fd09120f0c00e422387ae385c01fc03f0896081621e82d908b6099a101c019058507fe5e28add07a22e520fbc019058607da0fecb4515420f4459a41f782020064625802701ca07cc0aac0e702a907ce56e87310379069e21e82d908b6200a0c4cbbf15ae333c5c7415780e2078434a81cb013d041e00c82c9020d047e5df83bd1791041e08f8107020200640138189034e07cc3ba82711d26132c0ab81670d721f5c3fa81ef17ad055e16f8489102e055c40541f3834e047c00c8101004e078611e81d3978a2b7453a8bd71bd22aba0cfc3b5033d062608f8101088e074c0d3811f0032009c0c48167047a06f20c4c027003204040838189034e047c21e82e703e6069c0f041f380aa2124423823d1066202c111845283df2b5c5e48bd1171e29f45be413794ce2e3c09b8b3483cf2acc4c68b6a80ab089c02a41e5956a2acc55c8e6f16d506f65e28add037a2f5208fc01905921a5400c8101004e069c08f87750b4e09e40f1cab515662dec5b5841d14bd047e0d3810700320404223847903c608c40e584d9097e31643eb8c5b07fe21042298817023e19dc42141e3834e1a540f0c447013f212440e884b106614a42c3809e837b0bec356418992f6251c0c4858712f90556383819f1b56252a083c02700320f340c48107058e055422d81a7037a1b3411e81c9078906f60838019058e040422381bd03a71dd405b41bd834e009c00c83cd0312041c09641a7820201c20cfc97312e2160c4b74189978a2f3c53a8b9510d62f5200ec3b50039058e4e48a0d143e28840268a2282ab0064080814d858e0422098c65501a104960738872823b0254068410980e22112083c10107ba072c34a8019058e0f340138071109220cc25c80d0820310f424f817d10d2262c045810081b30364068410182fa127c4348019087a0b7c40181db0afa133416383c31896221c1da834312c6)) (q (ReplayFast.packedGroup 6 0x15400f8447004e00640cb801b087a01da041cbbf14e62f5c5a58ad7023e098a03bc2c700e220cc0e9814d08c2117c03b808318de211a041c6cd0b2a162c41f8395109501f600f80270032127c0be807d028e38c408d83c90d2a230c071407d80320b1c0be849f003e111c01381970036038c02c8c6f0c5e016e62a84bf0996156a02cc11b0d2a377a02ac447004e00640cb801b00aa016402d816708c206f40f2807f029a0474143883700a6252202dc059088e009c00c81970036015402d803f037a079403f811d050e095a02dcc6f02660b1c26980711b86211c419884b0b162f145ca8d9d14e9016600c8055028e0b1c24f828280ab007c22380270032065c00d805b08c2046c34a8059022a0f2401f81bd03ca07bc448807d050e015203ec8e90812223203bc2c700e21ff4083883280e7156c1e183b50a62141a02dc05b00b2007c00c8027029a017c0b381bd03ca07bc02a828712b2256c20688b080bf10f433d84711aae336c1708e530256099a02dc447004e00640cb8e2f0035016600f8447004e00640cb801b087a127c0be8d35039e19ec6ab8cdb05c2064c6e1821e803f111c0138019032e006c21e845907ba007c18888030aea156a01ac019004e073c0458191058e028200fc019088e009c0cb801b003e00d202ac0d3023900d622c8467079a03440f9803f00fe1a8408e401f888e009c00c819700361164233801f028e073c0c882c308b2051c051401f803e04fc00c8127088e009c0cb801b058e116421e80350412082c0ed8193008e0ba424883970a6201d470240358032049c22c8dc3006900f60db80fe806b1244014c1b71089007e0138019058e111c0cb801b08b2119c05b401d8052007a00dc019087a00741888055003612742b788b3100601f4147401b8406009c00c843d006a016446d801d00aa0c44041846d03fe006c0e380e50479006e21e801900b200d446d805b003a0154188820f0fae025400b801b007a0bd42ac821101c20db402f80f1195a129201ac05911b6016c02a801d062210f4039820f002e0f741eb8019087a00d41618094806b0c440a08127190e00d424c857900ed02563f58dee80b30064161809500b6006400e831100aa0b8404f84631ca6303c01380ab02960314067823d0a1615e40578058819f2f1456e8b950cbe2f3a062c0dd01e2071c2b340ab99b61fac6be409f80fa10f445982df0d361ae4026409585c2016c02a801d0032069c234850b0af215d470281c9012303840b4405b80aa007400c8027087a303c164805b11b601c43668091072a078203ec49f02fa0b7a02dc07d00320b2402a8c0f003a0c44013844708f2016c0848071108e21040f084dd0912120c40b80d91085016e24f80e300b6377a03ec019003a0c4402a845b00b611a4164802700fa028c0c880e503a10246424883f108e163c0ff40838fae072c2d38231097e316c67c407d80320b1c04a810880b710f40a2817d036a04fc6ae82de80ab00741888019087a015424e856f0b76200c340848f1c560ffc25f88c5110221fc6fd4055840610f403e849f003a0c4402d809108ea083c041810b004e00640ff8055088e033c05581890af2055404f4091804e006402d807d08c60224062809080ef01dc26b40c5893e00fa048c8f911ca23dc2c880968107080c21e807d093e0074188805b00aa083c0138019019e020c0ff809101571e3c3ac85910f15024621e831105ea0db4058805f00ba27ec43c81f119de039c25240838032015402d843d00fa127c067801d0622083c01382e108c6394c6ab8cdb012204ac02e84990af202ba03ec027003210f402d846d05be0074188805513160b8403e85790586020a04bcbc5172a07a456e40838312033c6ef808280fb0b7c0be843d08da0b7418880190d02123c14783ff041202b42688cac80b700641618019004e10f404b849f08b611740ff807300b608cc08780c50ee1016e04b845d08b6015400c8027087a07fc039801700fa016a039c01d06220064013843d05ea01cc055407d802e17e403e40b7839e0644051cc4b014307b40714097803a0c4421e898b0032200c2ba8e0503b6015404b8077829605047208e3f19de02bc19e80770145025e013801900aa0074188843d131602ac04b846905ea07fc62587be812f0c4421e898b0116200c2ba8e050156076c6e281f703620b840f88cef1bc6100c07680db064e0e82048c401091222d456b8bd70abe2d2a041cbd716fa2f242a6898480ab00641648019004e10f40418091093e025403888331092210402a880b08c607fc0fe8593050e028202ac01d109220cc24f8311087a111c04b869500aa211c2448591102e06945574097909220cc129881d013e084c244881704ba025a04ac45b07ba0f5c24f8019003a009c2238071016d0246080801d062210f40418019021a08cc08781271006124c08481b7047e02540eb4083803200741888027087a0244080849f00e2114c41988490d9a041c23181ff05ea020c2c3838f1095041e420811b10161a540d48847081a2d2a080c2df02fa042205bc15703b21b341e2409187ba006400e8027088e024424f80b70af2055a05bc091093e111c080869518c602da080c45d07ba127c00c8027088e055c062c23f033d02461ee83d7003a10f4062817d08d201c404840c598960064013810901c6) (q (ReplayFast.packedGroup 6 0x31ec01f823f098a00f2023c49b0af6106410d4021802e006c038801907b2126c0108a650053009c00c8029063e059c11f8d5b04f200f65598b6b1b522dea010c017003601c401380190936008410d8035978a2b745ca8a750e6218ca010c01f0622005c24d843d003600641ec828f03f21c840fc820906220b7405683470a41007e013801903c6007c0108025803601c400c802502161312012c0170286009c00c801b007e01c41ec849b087a19ec133841b1015007e633801e8043008400b83d909360064532401f804e006400b801b03c6008403883d9093638040e1801f0b7608fc13c810b14c9008600b83d9087a126c0138019003601c401480210286106413382d908da042c215831f03c612446a58d248043005c1ea8447004e00640cb8509004a13b424d801b063e00842aa84d70b5a078c1ec82c5085e01c40148c67098a041401a82e505d2103c0438d58806b10f46cc828f010236ca012c01707b2126c00c82c5085e0fcc013801b00e200a42238197087a11b416c81e30042146c0118279020a10f423682e105b2142401a85a5004a0a3a01ac5bf0ae2337c108809901e500860388020804b10f41048207008e00941ef4029802e0f6424d8019004e380433d831f0af6105c01f880a80430f0c1da8854803f2f145e78add172a107453a401b802e0f6424d8405088e009c00c819702fa26bc0a48c6b0cda073c69984ef03220b1442e8d5b0456084400d80cd0d25006e010801f17120bfc00d401d802e009c00c8405003a00865c580a515a500760108ad1177a2f145c4801d1569008617f801b003f02940d1401d82de29f200dcb1116d6299c5c680330179005e00c8017093a006c16180e51089006e00b849d006a0a1400c8017093a006c16180e71089006e0138019088e065c00d8017003a10f424e8021007e151400f80350052170416187870c5e23d462a848b08d6023a01ac029088e009c00c81970036005c2ab887e805300d400b849d00520a1201ac447004e00640cb801b002e127401080290a8a007c1618dde8053008422380270032065c00d80170b3a127400e85571c56148c08b81fb03f20f24210402580f637e2010c0190586009c00c8447032e006c00b849d003a119c096401d802e0a5c00b849d087a05f400e867b1a6a0b840138019004a08642b7848f079238c416380e300520082012c017093a05f400e867b088e009c00c81970036151401281471c620f2404e831f1186007a012c017093a10f40be801d0cf6262c22380270032065c00d8d3505c20b1c0718021004a18bc42283c9036e12542b880851402024c04d8872804b10f422380270032065c00d8017093a155425d817d0b5a16746cc81b71016209c419883f048a2ae455a83af16f500866ab8cdb025612da00ec017093a006421e827b02fa005c24e8e070039007e5df8bd1171e2b5c5e48363005e0ebc698401d888e009c00c8197079a05f400b849d058e0074081810f024e392c00f802105d2058c07f8a010126026c0924021804e006400b849d003a049c725810f058e0f340be843d007a124a00fc017093a006400e81271c96043c1638447004e065c00d83cd02fa167401e8490803b009c00c80e3058e0f340be8447032e006c00b849d039e1fb40c980d1006a14dc715801c802f005c22380270032065c00d801f0622009402a80570042050402d84611b4e071c3518c7b0231008602b83110042118422f8076804310f4459805f0d360134010811680af0c4421e8459100615d427a4055804e0064012801f088e065c00d801702760b1c03888470d9a015c420805518b21ff202bc43d07ae0f7422c846505d500960ae849f003e111c0138019032e006c00b813b058e038c0128ddf038a2112012c43d07ae0f74232878705d5007e22380270032065c00d8017003e016402b805b08c2009401f81f300fe03a44064025888e009c00c81970036005c00f802500b2015c02d846100a603c40f9803f00fe23ca02dc22d00f2369c35c827100b6124203cc43d0cf622cc14c405780b2009c00c8447032e006c00b801f004a07cc03c8461022a336c1e480e1007e015c03f81ef01e206ba03cc13b00be059c3eb81ef118609841ff84cb18f501660138019088e065c00d8017003e11640918cb5088e009c00c81970036116400b8123003e0f340b184670122009609d8447032e0b1c0388847004a210402a8453045a08542698c151086101c0414055826e10345df8a7315ae10745e44025858e1164422401f82ba05f424f8017088e009c00c8197003610f416380e3003e19ec02c88b3036a19d200fc49f002e111c0138019032e006c0918dc3003e049c0da8490803f006421e849f088e009c0cb801b002e048c6e1880305d20f7407182c702fa04ec0f68a05041a03ec09781910256156c0898c2300f21334012401780320b0c22380270032065c00d801f00aa01f400b846108be01dc637808b012e1cc456e408b88be118400c8027087a00fc47b88e50e3616542c588f3072a23ea03bc311087a046c08a84f9041e008407e84410829005e03b807d00aa0c4422380270032065c00d843d002e050402d8266802f111c0138019032e006c00f8055062201f403b808b00be059c04b804d002e1ed416185f90d99013621e815f0099022e21e8c4f03f20c7c147407780fa) (ReplayFast.packedGroup 6 0x2060c38ab502ea18c46d48b12809f2f7c5f28b9f065a0eb41668b22803700bc00d40459b962c5c5d78ba9019232dc60e4009809e00240228b5316ba2aac17d87cb167d01660098aa0809f0024022804f00b22a7c54e8081167101665518173153a2d341b183ad00f1013e004804500b2013a040c17306c60ebc03c4059853601641448aa480b305cc737404f85362d345518363005e05cc1848b6900cd0026022804f00b22e746f2865700122c5202cc04f008a01645ee801317960a6c1d98df10cae30845948369019237846c584330102300a041c00118750166022805905f60de460e407780021a9203ac0090cc21e6a02cc045009e2b940178d510bbe182c3cd404f8106013c022805900ed00fe01f8c7280b305e403a804f008a37b42ec864700b2185c03ac04f008a2b0c5c483010009013e04180751c3a0114042829b009e2b8c56f83cf06123632043c69717b501d6022804f00ea2902042c04f1585020e3d7804481030c3c1c6407f8302342a03ec16d02fe240a03dc54507cd01d6019807480f33824311407795a200ec03ac26515bd01666738bba809f0c240024045809e011402c8b6516c62cec55382ff1cd90166027805915ee2eb4039c02f04bd017e17f8004808b01140278b65154e2cec02f8a5702e618ca02fc0131c3a2d2202ec1791b69016e058849680ab00046ee4045809e01540228af717ee2a1c01581df175901160278055008a2bac5638e51148901160bc80451a560ff202ac04f00aa2bdc5fb801317a621ec60482fd0f962eb202ac04f00aa0bfc43d82c1029e1aa424b80ed00b60174438896c80bb061c0bc84ab079a10bc1f08e610d161a442ed85ef1945016e57c8baf0f962fe202ac055009d0166280804e80af195c6108b431875015600982ff000a2b52028c179086a061c18584ab033a30ec6058c731b16387c23e812107d600dc1348624809f2f645cc8be3169e185c570404d884e0ab41bd40478b8e1f940bc8437007a060c7358c88807f17bc0e0403d82f210dc65f81831b122f9a018c1770a9e2432014c3cf065a190c1524027966e0c1c55f401f9a7e2e6200ec175188a37b200dc1df16bd00661de86e2802f2f0c5cf8d5315cd003e00b849b087a007c188800f1166006400d83d9017615bc2d38299045a0894117885d1aea007200fc01b0032009c01f801e804714fc011402598960222010c3cf0bad007e01283e2803b0b140728d1e8037003c00b83d9093605f45c289af029231ac33683db050234cc6af8835003a156c00d80cd0a6203a41d2401d802e0f6424d81491a6605f45c28c6b088e009c00c81970b4216bc6cc843103760e1c162401b82ba0072007c0170936006c0a7843d003e008400783110ade0a3c14282190622005c1ec849b1a660f5422380270032065c28b80c30b5a155461e8572801f009c00c801f007e003c2a2804f004b32ec01f8025005236a45dd83b3178d00a601f803c801f005c00d83d90042053c24d800f085a007c013801903d60eac65d803f07c6009601f803d1bda2ccc2ec8bbd00122c62007c01709360f6400d814f0042007c69983d5088e009c00c8197087a146c28b8025082e003c2b8856b0b3a135c23682d905c200a4249400f802e145c28d802700320f6401f849b029e34cc1ea8447032e10f42bd849105b20b94174846d02c2151426b804f005208241a48d590656263400781e680530654677820d00ea04a2012c0270032007c01f803d004e006400b849b0036053c00f83d90042111c0cb8d330a3610bc1f9804d0ae2011c01f8545009e00a417283611b3206040588ded0bb200bc02e8031004a26b410e8d308053009c00c80170936006c0a7801f07b2008422381971a66146c21783f3009a15c4023803f0a8a013c1ea85170aaa135c058801904120d2400b814f0051013e5c48b8b15822e341508064809b053c0578de2808f10f400b849b003e0f64010801b08da0b6401184df0a2e009c00c803f029e34cc1ea8447032e0a3c2a1820909ae0d241f180b1005200f60078ab28053366c3b283288043009c00c8017003e0f6424d801b029e34cc1ea8447032e0084218842d07e600fc0148097007a281c02380b30a6215e463d80b5022d011e50383110032005c1ec814f093610c421e828f043608240288cad015a0dbc6948c7b1bf500f60138019002e007c00d814f07b2126c0108431007e025c21e803f0386013c028803d008e2b4c5598aa106ae2a32023c98d065637ec03d83de807b2e24560803585fe1ab2014c3b5078600a442a85070c2201442988dc300e634a410484c111b900a65e28add199e2e52010c01f002e0f6424d801b029e10f4010831f08da0b646ad8d75022e03ec133841713f6037c6134025978e002458d4021802e006c00f83d909360084276814f1ab6148437f81fb03f227ec0ca84170921003e56a800f1541008600b801b003e053c1ec849b087a11b416c857b051e105c0fc8021199630e2010c1f9002e006c0a78d5b13c22dfc61c401f8036005c0be849b1c0d006e00b849b003e008400c82c507b210c4188801b004e10f401f8023004a00f2010c01f062210f400b849b004215bc34082191316006c013801907aa111c0cb85171916030c2aa85ad12fe135a010c01f002e009c00c801b00e20c440108035008e15d424d80290386)))) (q (q (ReplayFast.packedGroup 6 0x2b0c56f801f065a011400ccadf07762ad400c82870d12199a022c023001e2e7c011800f15ce33345ef401986fa2ad200bc017003e01140098b3515420bfc0178019168d011600b8b37168a008c0078b55031600ec1828aa300d6388c2f3403585fe011200bc023001e007c00b8013006a2b4c56d8ac1006f015c684403585fe013c0098b93179a00bc00c40178046003c00b8adf15a22b9c5478c7306ce0c0a00bc023009e005a011c023006e00d45558b3f005e00e60ef8b5c806b00dc0118039153e3a5c01a40398046007c01b803905fe0c6c32c85690162014c554837f1549014e64280588073008c00f81731d1500de011801f006e014c56583bf00262e4401c814f190a21ec50c80ed01d62ed445e8951030e0c740d48d0a80730efc2c08bb10a2632ac0128063159500960b380251306264401c885e80a700dc011801f00a60efc17f8df10cae308403b81df15dd014e00f802f05fe0efc371403980a603c446381a912b500de280802280630bfc18b86590ad21db433182af08a21114576402380462a8c5a9817309ed008e0118b9d003e2b9400ecab5050e060c00e4023803e2ad4143854b004616042ae8adf12ba0eec07489928047007c55a854b0079007e0118031003e2abc0078037159e2c146ee800103be2bca01bc00f05fe2abc0278c050f962ee200fc037004600c4007801f00720bfc54f805d95120ddc55240398782006c17e803880932cf43e58b5a8073263c32c85db0072323c59c40398f960ee458487b7017d006e00d8b40806f007c0118031088e0754007805d00ea01ec1e080b101062b345648a8b137e270c0248ac51b8237741dc8657007200dc42a896d110a30840298d8b117a031c09a80a903e9020e17f80830536377400081df13aa2744548834b156d020e17f807d95320c5c32c866315e20ee41968db880eb01041868201078201d203dc02305fe032a02ec023002600c4007805d05fe2b6c5608ddd00023724569405d804600c400782ff0726004c5c9802f1b922f32018c03100ba2d7402e803100462a9454e82ff02790176018802300ba2aac32f8b3e80bb00c4011805d153e2a2403cc32d0979017654e817300ca177c30583b91b52109c584404d80ba2e2a018c04d004601ec018807880f72c0c5db873103d101e60268af3009a1f340bb8035004500c6026803116062edc3988da88063157401887cc80ab004c5468b7907721804213404d809a007c1e080b10fe621541af835506b6211442f8851109a11bc1598d0c809b008c026850102b50136026802300aa2bbc0ba803480ab1404011404d8046007c026805480db2dac5598b790f9501560ad83c100f5013617b80230162007c026836700fa321402a806d00f20d341684079869a00d4565406d82ee153c0418079159a26fc0364079877201e2041c54f02ee0a6c04182ff055e03e457e408382ee36a203ec01f00460bdc0268013195e015403e8b911b522b6203eccaf0a9e2de403e8367053603e43e58ada809b02c40268c8500aa0bfc0418a970f962c52041c1770a9e020c5458ddb162d020e15783f7152901561e0805480fb28240368b9280f70ee403e404d80262c4432f8a8c8047008c59b804d169901d6160872b00ea3862026cccd1545008e026802315862ad40078ae7151e0a6c18589cb139e0d2a03ac34106760fbc1fa8c71027203ba026cab50046003c0268051809e2e7a026c175009a00bc03385e10b8e003c0ee85c4809b003c041404383722eea00bc00f002d008e0118aa300862d541858b53086a2d345858d67166d011e2a7829d06ce369431386490cc20132021cb4d15462d4c021887b16a235b459b4043968a0c1414e8b0b16a60b5c55a4023803e008c021403f807e2a3a021c04715ce0c2c0c38ae500860c3455a8adf086a0104724867f0d06194431f847d07c20af456182c106fe2b8a023cae5008621ec5718ac3079e2a3c55a8adf0a9e0d9c1a9404395ca2a3c5688305007609bc56f402380462fc451a8a3102f22e8402186970bc217645f687e50d1e30840288bf310f601d2011c023008e013c5f74047803e008c0238179078201942f083a70fca1a3c5ef81871b9a302c03d81ac8107013c5914047956a05e42a780650bc2177c1d3860b1c922c8c1b3837b065a2e7a011c02317ba2ad402385e11979011e0238ab48047007c1888ab502ea020c590817f00462382041cab50103153c01e403f86ce00fa03acaaf17e22f142868ae880ab0354072869305e206fa008c439030a004200fc01f0012003c02a8aa3153e2ab455383b31ac61964331879b1549015600f8009001e01d402a8acd158e0ecc18e81870cae30846b48a8a80ab007c03a8009001e24240408af900aa2baa040c009003e01d400780811bca195c6108331030e35a4548405580aa3722040caf10986032454c4075803e2b8456f8ac300ea2a3a022c0131cad009e0098e1d1669007e013801f0012003c0228b67167635bc5ac4045804e007c004800f008a2ce45a086030a0a195a022c2fb076600bc3714027803e00240078027008a013c5d74045805e0e4c0ef8bf8804f007c0048027001e0bec1d98de50cae308402280830dc5009e738801f8012003c00f8b55169e009c5a6404f830e0c2c21c816b059e1adc2f38082803f003c027801f001e013c0408d3f172d) (q (ReplayFast.packedGroup 6 0x2fa201ac00314f500c60018b52805b000c59b402980062d32013c00315bd00960018bdc8047000c534402180062e2200fc003172d00760018b9a8037000c5cf401980062f7a00bc003162500560018ad08027000c53b40118006294a005c003158500260018ae2800b39dc000400380060004001806f000a000c0078381028e0042003c0a500010016003800b01ee00140ad800700462bba003c003002e001459f8003002633ec5c84005800600040028cfb000500160058005000e03dc0028013171a006400a8013141a000c0a382ff00de0ecc2578b93094633c4004831500fe347200cc1730009001e00189f3000a03dc0028015002612bc5c984a300060bfc0378007172a066c5b540178342000200ac003028e01bc008c48700050016002800b8002000a002c00b0536004c00180111cfe0bfc5698dd30cb2198c2b484450009004600580030022029c020801315ae2cb41bf83b9065a0dd2008c013000633ec569400b958a03045584009894600240a389f300de0a4c67a81b31c660592004c14713e601bc70381510709001e0a98cf1052e12b41e08e87050a064428d8164800b369454640038016002400182ff000a001c05c8a46801314040014007800e00140078008800f001c002829b1486370432c82fd083d001e1c98002800b285400240038022001c002800b0006174c51e40038016001400380110006290c0258a82800703dc0018a3880230014005800f002228e46198a508023003c0088009949200bc0044011986601e4521400983be2a12003c0051476001c0028a590f02002a003c00514aa003c0034005800a002c0048e51154900260028009134e002c0168e5113d627bc0088b5d05fe3204010852c80230014005802d001e005c5af400980120014005800f05fe007400a4009800a002c0168009003200d2004c02d007200b417f80110d560054004804915510066002800b005a00e4005800500e2234c008801502fe0f0417b86c118860d6425083f1037e035c1cf401580362ab2008c43505fa370432e868f08f6195c610802d0d5600cc6ce8e8f002a371c680808d0442063c0c68760800b002c00f800f01ee002c00880051ca2002a008ce5105fe007c007800b005a27544e88aef0d5600440348df0800b007c007800b005a27544e8800515de0bfc3558aed07e200640c0843b15e601a4655401f8016007c0128e511a5605bc5c34025803e002c01682ff0951007e00582fd003b062c00cc03300d636ec019802d0bca01ac1ad82a70bcd002e00c800b14d5006600c801d0e1e003c0158c8102de056a00ec00b158900660058d431751005e17e86e280230ecc43840079476296c17e83b9149a1b8c18c8659000e02fa006c171053d002e0058a3f00660034566818b05da37aa006c2ff1562003c12d8aca801733ac0e68a5c80131284004400580262b4a000c005001600040138b3680170014000800d002e002c006c0011546003454e800f19362d52006c001000a00440068017829e004c02d8aa08023000454e8aa316a605cc5a6802f0a9e019c5f385df05aa182c66440058002001454f80110002001417f805c802300140008aa2800b00040028b3702b22a72006cb3103d10016002800b80022a740178866800b00045a88a9d02de298c6f68b550bc2003c1d38c4116a500060058001158a00140278ba8800b0044005800105fe2b14007800514250006008800b0002005c56682ff0fa2377432c800d084a2b3200bc0110016000400785011595000600b800b00220bfc00c8ddd07720004371401989d62dd200bc00b001e284c02f80108017006400b800f0022007417f8ab700162bc200ec0730021006600b800f0022006417f81df06ee00046ee8a988033197c008400b80160c5a00bc0b10022004c00c8017190a2de4569804d1795005e00c80b1190a00440098b7900da005c05c8ad8802f01542a780168033004400f80190a02007200cc01f0022006419c815a803300942a78031193e0b5400c40259b52008e0018a96803f05b459887f8803b07a457740198a9e0cb41bd86690bc6384c0184017805e17cc23f4011802e2b0c011801715862e5c0088b9d0a9200f200bc011003a2b7c00b832d001e00645734017803a005c0088581003e12c443d8ad115be2b942a48476803b0074008401f896a003c259401180222b0c00f8023801e014200fc01115862e7455a8081172d0046008801f15d2005c2538ae509422b9c14d8e1d15a200fc56f401f82d6005c008801f1b522f7c70e8042803f12846d48be0802305ec00f8ae300462b9c1858adf156a0044547402395be003c0148ae4803f007c0178ab502ea019c2ec81751b7e2f7c0c58364803f003c0118179003d008e6668bdc803f003c4c6832d010e2f7200bc023003e005c0078581004a269c01b8a9f154a2ab417f829b062610e432c8da5151100de011800f003e06640128017006e2d0459c873305fa342421c872d0cb236945844037803e005c2c08025134e00bc17f86e2804b005c5518017169a333459b4017803e011400b8023001e014c02b8025158a34240058ab0804b160401b80b1077e32146e08aed004a0cda02bc01f0046003c00b8045009e014e17f805300fa2b32029c2ff0b0201cc5d483bf1b7a196405885db190a2ecc03280258a260092022c045009e) (ReplayFast.packedGroup 3 0xf400080270026002473f8015060a0132009c4050095001e0008022800b0014027800700760014666801280770014003803a802700ec01480a50356004a01dc02300560122003c00500960144003830b08f200040378e7f07020084509803b086a005c023804280a3007c003c405000d012e67b8000800b00140258026800b001467d8000800b009c002830b08f200040378381007e013601c800d0085012e01e800b1a3218ec14d830b00720d9c6a440499a8a018201bc0350096008a00ec01d009600da001c003149d011600188aa8087000c55a404180062b9a01fc00315c900f60018a408073000c54740378006))) (q (ReplayFast.packedGroup 2 0x36a42f085dd079a171c2ea8ca5026605fc08a80f51b0e00a2003c00301ee284c21b8043193e007a001c001007e002c0218027065a34642a786410c16096401c4001801200340008007006a00440178e030bc2171c63a800300850036004803701ee284c009801d1cfe00841828043002e003400f4009807e) (q (ReplayFast.packedGroup 1 0x10466680188003003c0008003000e0024509802d0056380c2f085c7008a31d2004c0010006001c004803102d636a40124009805600cc0b98cf30c8a) (ReplayFast.packedGroup 0 0x280010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20582 : (runProg 6 (evenMask 217) (s20582,get4 s20582 0) p20582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h78 h80 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u74 Z698 74) 78) 80)
  have u70 := (R u80 (R u78 (R u74 Z708 74) 78) 80)
  have u94 := (R u80 (R u78 (R u74 Z709 74) 78) 80)
  have u110 := (R u80 (R u78 (R u74 Z710 74) 78) 80)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s20582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4797 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1383 91),(R Z6517 u94 94),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2645,(R Z7839 u110 110),Z2645,Z2645⟩,Z3510⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z5029,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨Z1606,(R Z6870 u110 110),Z1606,Z1606⟩,Z2834,Z3811⟩,⟨⟨(R u82 Z911 82),Z5489,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 Z1969 37),(R Z7034 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4240 u56 56)⟩,⟨⟨Z1148,(R Z5780 u36 36),Z1148,Z1148⟩,⟨Z2388,(R (R (R Z7706 u94 94) u104 104) u110 110),Z2388,Z2388⟩,Z3264,(R Z4566 u36 36)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4834 u8 8) u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1402 27),(R Z6580 u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2687,Z3572⟩,⟨⟨(R u91 Z558 91),Z5349,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6973 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2890,Z3862⟩,⟨⟨(R u27 Z945 27),Z5587,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),(R (R Z7374 u77 77) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3101 u108 108),Z4346⟩,⟨⟨Z1201,(R Z5863 u56 56),Z1201,Z1201⟩,⟨Z2430,(R (R Z7747 u98 98) u104 104),Z2430,Z2430⟩,Z3294,Z4616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4862 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z6723 u70 70) u104 104),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,(R u101 Z2734 101),Z3637⟩,⟨⟨(R Z644 u5 5),Z5402,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1854,(R (R Z6992 u70 70) u98 98),Z1854,Z1854⟩,(R u121 Z2933 121),(R Z3990 u8 8)⟩,⟨⟨(R u82 Z1018 82),(R Z5703 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2214,(R Z7650 u98 98),Z2214,Z2214⟩,(R u121 Z3150 121),Z4464⟩,⟨⟨Z1242,(R (R Z6062 u70 70) u98 98),Z1242,Z1242⟩,⟨(R u80 Z2471 80),(R Z7773 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3315,Z4668⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z4899 u8 8) u56 56),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1560 27),(R (R Z6833 u94 94) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2794,Z3742⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5450 u56 56),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u101 Z1893 101),(R (R Z7011 u70 70) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2951 57),(R Z4044 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5750,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2276,(R Z7677 u110 110),Z2276,Z2276⟩,(R (R Z3210 u94 94) u110 110),Z4526⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6254 u77 77) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2594,(R (R Z7807 u104 104) u110 110),Z2594,Z2594⟩,Z3378,(R Z4718 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4802 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1388 91),(R Z6533 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2651,Z7846,Z2651,Z2651⟩,Z3519⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5206,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1627 u16 16),(R (R Z6920 u70 70) u77 77),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2841,Z3818⟩,⟨⟨(R u82 Z918 82),Z5494,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z7333 u77 77) u98 98),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4260⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z5789,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨Z2401,(R (R Z7733 u98 98) u104 104),Z2401,Z2401⟩,Z3270,(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4842 u8 8),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1423 91),(R (R Z6607 u104 104) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2692,Z3578⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5356,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6978 u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2898,Z3875⟩,⟨⟨(R u91 Z973 91),Z5601,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2112,(R (R Z7385 u77 77) u110 110),Z2112,Z2112⟩,(R u57 Z3106 57),Z4380⟩,⟨⟨Z1212,(R Z5954 u70 70),Z1212,Z1212⟩,⟨Z2434,(R (R Z7757 u98 98) u110 110),Z2434,Z2434⟩,Z3299,Z4640⟩⟩,⟨⟨⟨Z141,(R (R Z4866 u8 8) u36 36),Z141,Z141⟩,⟨Z1505,(R Z6729 u70 70),Z1505,Z1505⟩,Z2758,Z3644⟩,⟨⟨(R u7 Z739 7),Z5415,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6997 u70 70) u98 98),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u121 Z2938 121),(R Z4006 u8 8)⟩,⟨⟨(R u82 Z1028 82),(R (R Z5713 u36 36) u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2221 u108 108),Z7655,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3172,Z4478⟩,⟨⟨Z1246,(R Z6068 u70 70),Z1246,Z1246⟩,⟨(R u121 Z2529 121),(R Z7783 u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3327,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4903 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z6840 u98 98) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2798,Z3749⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5459,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u101 Z1897 101),(R (R Z7015 u70 70) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2955 57),(R Z4084 u36 36)⟩,⟨⟨(R u21 Z1097 21),(R Z5761 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z2291 37),Z7681,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3236,(R Z4538 u56 56)⟩,⟨⟨Z1307,(R Z6462 u104 104),Z1307,Z1307⟩,⟨Z2616,(R Z7812 u104 104),Z2616,Z2616⟩,Z3385,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4810 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1393 91),(R (R Z6546 u98 98) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2677,Z3546⟩,⟨⟨(R u27 Z531 27),Z5321,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u80 Z1642 80),(R (R (R Z6926 u70 70) u77 77) u110 110),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2854,Z3825⟩,⟨⟨(R u82 Z927 82),Z5507,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1998 101),(R (R Z7353 u77 77) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3052,(R Z4300 u56 56)⟩,⟨⟨Z1181,(R Z5847 u56 56),Z1181,Z1181⟩,⟨Z2414,(R Z7738 u98 98),Z2414,Z2414⟩,Z3277,(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z4848 u8 8),Z88,Z88⟩,⟨(R u91 Z1427 91),(R Z6625 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2699,Z3614⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z5369 u56 56),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1799,(R (R (R Z6982 u70 70) u94 94) u98 98),Z1799,Z1799⟩,(R Z2909 u104 104),Z3882⟩,⟨⟨Z985,Z5650,Z985,Z985⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z7640 u94 94),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u121 Z3132 121),Z4412⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z5998 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2438,(R Z7763 u98 98),Z2438,Z2438⟩,Z3305,Z4652⟩⟩,⟨⟨⟨Z185,(R (R Z4879 u8 8) u56 56),Z185,Z185⟩,⟨Z1513,(R Z6777 u77 77),Z1513,Z1513⟩,(R (R Z2777 u38 38) u56 56),Z3666⟩,⟨⟨(R (R Z776 u71 71) u77 77),Z5430,(R (R Z776 u71 71) u77 77),(R (R Z776 u71 71) u77 77)⟩,⟨(R u37 Z1882 37),(R (R Z7001 u70 70) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2942 121),(R Z4014 u8 8)⟩,⟨⟨Z1033,(R Z5734 u56 56),Z1033,Z1033⟩,⟨(R u44 Z2227 44),(R Z7663 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3180,Z4504⟩,⟨⟨Z1250,(R (R Z6077 u70 70) u110 110),Z1250,Z1250⟩,⟨Z2555,Z7787,Z2555,Z2555⟩,Z3351,Z4690⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z4963,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨(R u91 Z1586 91),(R Z6847 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2802,Z3776⟩,⟨⟨(R u80 Z823 80),Z5463,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u101 Z1902 101),(R (R Z7025 u70 70) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2975 121),Z4096⟩,⟨⟨(R u21 Z1104 21),(R Z5772 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7693 u94 94) u98 98),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3246,Z4546⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),Z6478,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2626,(R Z7816 u104 104),Z2626,Z2626⟩,Z3437,(R Z4744 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4826 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1398 27),(R Z6560 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2682,Z3563⟩,⟨⟨(R u91 Z550 91),Z5337,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1654 u94 94),(R (R Z6930 u70 70) u77 77),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2858,Z3854⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z5532 u36 36),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7362 u77 77) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3093,Z4326⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z5851,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2420,(R (R Z7743 u98 98) u104 104),Z2420,Z2420⟩,(R Z3288 u56 56),Z4596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4856 u8 8),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u21 Z1455 21),(R (R Z6715 u70 70) u77 77),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 (R u21 Z2716 21) 37),Z3620⟩,⟨⟨Z634,(R (R Z5378 u36 36) u56 56),Z634,Z634⟩,⟨Z1812,(R (R Z6987 u70 70) u94 94),Z1812,Z1812⟩,(R u57 Z2929 57),Z3891⟩,⟨⟨(R Z1011 u18 18),Z5661,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2188,(R (R Z7646 u98 98) u110 110),Z2188,Z2188⟩,(R u121 Z3142 121),Z4446⟩,⟨⟨Z1234,Z6022,Z1234,Z1234⟩,⟨(R u44 Z2446 44),(R Z7768 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3310,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4887 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1524 u14 14),Z6826,(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2790,Z3690⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5436,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u101 Z1889 101),(R Z7006 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946,(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u21 Z1046 21),(R Z5739 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u44 Z2235 44),(R Z7673 u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3206 u94 94),(R Z4514 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6090 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u82 Z2580 82),(R (R Z7803 u104 104) u110 110),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3372,(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u74 Z488 74),(R Z5020 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1596 91),(R Z6859 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2806,Z3787⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5471 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1959 37),(R Z7029 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2979 121),Z4112⟩,⟨⟨Z1111,(R Z5776 u36 36),Z1111,Z1111⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7697 u94 94) u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3257,(R Z4554 u36 36)⟩,⟨⟨(R u91 Z1379 91),Z6491,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2639,(R Z7835 u110 110),Z2639,Z2639⟩,Z3447,(R Z4783 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4799 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1384 91),(R Z6519 u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2646,(R Z7840 u110 110),Z2646,Z2646⟩,Z3512⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z5033,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1608,(R Z6871 u110 110),Z1608,Z1608⟩,Z2837,Z3813⟩,⟨⟨(R u82 Z913 82),(R Z5490 u56 56),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 Z1970 37),(R Z7035 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4244⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),(R (R Z5783 u36 36) u56 56),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨Z2389,(R (R Z7711 u94 94) u104 104),Z2389,Z2389⟩,Z3265,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4836 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1403 27),Z6584,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2688,Z3574⟩,⟨⟨Z560,Z5350,Z560,Z560⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6974 u70 70) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2892,Z3866⟩,⟨⟨(R u27 Z954 27),Z5591,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),(R (R Z7375 u77 77) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3102 u108 108),(R Z4354 u56 56)⟩,⟨⟨Z1202,(R Z5869 u56 56),Z1202,Z1202⟩,⟨Z2431,(R (R Z7754 u98 98) u110 110),Z2431,Z2431⟩,Z3295,Z4624⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4863 u8 8) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1501,(R (R Z6725 u70 70) u110 110),Z1501,Z1501⟩,(R u101 Z2738 101),Z3639⟩,⟨⟨Z724,(R Z5404 u56 56),Z724,Z724⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z6993 u70 70) u98 98) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u121 Z2934 121),(R Z3994 u8 8)⟩,⟨⟨(R u82 Z1019 82),Z5705,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2217 u108 108),(R Z7651 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3155,Z4468⟩,⟨⟨Z1243,(R (R Z6063 u70 70) u98 98),Z1243,Z1243⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7774 u104 104),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3316,Z4670⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4900 u8 8) u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1564 27),(R Z6835 u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2795,Z3743⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5452,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u101 Z1894 101),(R (R Z7012 u70 70) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2952 57),(R Z4046 u8 8)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5754 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2278 37),Z7678,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211,Z4528⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6262 u77 77) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2597,(R Z7809 u104 104),Z2597,Z2597⟩,Z3380,(R Z4720 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4803 u8 8) u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1389 91),(R Z6534 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2656,Z3524⟩,⟨⟨Z512,Z5313,Z512,Z512⟩,⟨(R Z1629 u16 16),(R (R (R Z6922 u70 70) u77 77) u98 98),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2849,Z3820⟩,⟨⟨(R u82 Z920 82),Z5496,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z7335 u77 77) u104 104),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4272⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z5793,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2403,(R (R Z7735 u98 98) u110 110),Z2403,Z2403⟩,Z3271,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4845 u8 8) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1424 91),(R Z6614 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2693,Z3598⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z5360,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1765,(R Z6979 u70 70),Z1765,Z1765⟩,Z2900,Z3879⟩,⟨⟨(R u91 Z977 91),(R Z5604 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R Z7394 u77 77),Z2117,Z2117⟩,(R u57 Z3112 57),Z4398⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5982,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2435,(R Z7759 u98 98),Z2435,Z2435⟩,Z3301,Z4644⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4867 u8 8) u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1507,(R Z6730 u70 70),Z1507,Z1507⟩,Z2771,Z3645⟩,⟨⟨(R Z747 u16 16),Z5417,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6998 u70 70) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u121 Z2939 121),(R Z4008 u8 8)⟩,⟨⟨(R u82 Z1029 82),(R Z5714 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2222,Z7656,Z2222,Z2222⟩,Z3173,Z4486⟩,⟨⟨Z1247,(R (R Z6069 u70 70) u104 104),Z1247,Z1247⟩,⟨Z2537,(R Z7784 u110 110),Z2537,Z2537⟩,Z3337,Z4682⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4939,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6842 u98 98) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2799,Z3750⟩,⟨⟨(R u80 Z820 80),(R Z5460 u56 56),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u101 Z1898 101),(R (R Z7022 u70 70) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2956 57),Z4088⟩,⟨⟨(R u21 Z1098 21),(R Z5765 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z2296 37),(R (R Z7688 u94 94) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3239,(R Z4540 u56 56)⟩,⟨⟨(R Z1329 u18 18),(R Z6469 u110 110),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2618,(R Z7813 u104 104),Z2618,Z2618⟩,Z3386,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4811 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1395 27),(R Z6557 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2678,Z3548⟩,⟨⟨(R u91 Z541 91),Z5329,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u80 Z1649 80),(R (R Z6927 u70 70) u77 77),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2855,Z3830⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z5508,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z7354 u77 77) u98 98) u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u44 Z3069 44),Z4304⟩,⟨⟨Z1183,(R Z5848 u56 56),Z1183,Z1183⟩,⟨Z2415,(R Z7739 u98 98),Z2415,Z2415⟩,Z3280,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4849 u8 8) u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1429 91),(R Z6626 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2700,Z3615⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5371,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1800,(R (R Z6983 u70 70) u94 94),Z1800,Z1800⟩,(R Z2910 u104 104),Z3883⟩,⟨⟨Z989,(R Z5653 u36 36),Z989,Z989⟩,⟨Z2170,(R Z7642 u94 94),Z2170,Z2170⟩,(R u121 Z3136 121),Z4416⟩,⟨⟨Z1229,(R Z6000 u104 104),Z1229,Z1229⟩,⟨(R u44 Z2440 44),(R Z7764 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3307,Z4654⟩⟩,⟨⟨⟨Z186,(R Z4882 u8 8),Z186,Z186⟩,⟨Z1515,(R Z6821 u104 104),Z1515,Z1515⟩,(R Z2778 u38 38),Z3668⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5431,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u37 Z1883 37),(R (R Z7003 u70 70) u110 110),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2943 121),(R Z4022 u8 8)⟩,⟨⟨Z1034,Z5735,Z1034,Z1034⟩,⟨(R u44 Z2229 44),(R Z7664 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3181,Z4506⟩,⟨⟨Z1251,(R (R Z6078 u70 70) u110 110),Z1251,Z1251⟩,⟨(R Z2563 u18 18),Z7788,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3352,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5013 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1590 91),Z6852,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2803,Z3780⟩,⟨⟨(R u80 Z828 80),(R Z5466 u36 36),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u101 Z1903 101),(R (R Z7026 u70 70) u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2976 121),Z4098⟩,⟨⟨(R u21 Z1105 21),(R Z5773 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2341,(R (R Z7694 u94 94) u98 98),Z2341,Z2341⟩,Z3247,Z4548⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),Z6482,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2627,(R Z7817 u104 104),Z2627,Z2627⟩,Z3441,(R (R Z4747 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4827 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1399 27),(R Z6562 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2683,Z3564⟩,⟨⟨(R u91 Z554 91),Z5340,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6931 u70 70) u77 77),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2886,Z3858⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z5544 u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7364 u77 77) u110 110),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z3096,(R Z4330 u36 36)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5852,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2424,(R (R Z7744 u98 98) u104 104),Z2424,Z2424⟩,(R Z3290 u56 56),Z4598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4857 u8 8),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z6719 u70 70),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,(R u37 (R u21 Z2720 21) 37),Z3632⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z5379 u36 36),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1813,(R (R Z6988 u70 70) u94 94),Z1813,Z1813⟩,(R u121 Z2930 121),(R Z3974 u8 8)⟩,⟨⟨(R Z1013 u18 18),(R (R Z5668 u36 36) u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2207,(R Z7647 u98 98),Z2207,Z2207⟩,(R u121 Z3143 121),(R Z4454 u56 56)⟩,⟨⟨Z1235,(R Z6054 u70 70),Z1235,Z1235⟩,⟨(R u44 Z2447 44),(R (R Z7770 u104 104) u110 110),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3312,Z4662⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4888 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1554 27),Z6827,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2791,Z3691⟩,⟨⟨(R u80 Z808 80),Z5441,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u101 Z1890 101),(R Z7007 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2947 57),(R Z4038 u8 8)⟩,⟨⟨(R u21 Z1051 21),(R Z5747 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u44 Z2236 44),(R Z7674 u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3207 u94 94) u110 110),(R Z4516 u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6094 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u82 Z2582 82),(R (R Z7804 u104 104) u110 110),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3373,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u78 (R u74 Z491 74) 78),Z5021,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u91 Z1597 91),(R Z6860 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2827 u56 56),Z3789⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5472 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1960 37),(R Z7030 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2980 121),Z4116⟩,⟨⟨Z1115,(R Z5777 u36 36),Z1115,Z1115⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7699 u94 94) u110 110),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3259,(R Z4556 u36 36)⟩,⟨⟨(R u91 Z1380 91),(R (R Z6494 u94 94) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2641,(R Z7836 u110 110),Z2641,Z2641⟩,Z3463,(R Z4784 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4800 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1385 91),(R Z6521 u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2647,(R Z7842 u110 110),Z2647,Z2647⟩,Z3515⟩,⟨⟨(R u74 Z501 74),(R Z5038 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1617,(R Z6872 u110 110),Z1617,Z1617⟩,Z2839,Z3816⟩,⟨⟨(R u82 Z914 82),Z5491,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z7036 u70 70),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4252⟩,⟨⟨(R u21 Z1152 21),(R (R Z5784 u36 36) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2392,(R (R Z7720 u94 94) u110 110),Z2392,Z2392⟩,Z3267,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4838 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1421 91),Z6588,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2690,Z3575⟩,⟨⟨Z565,Z5352,Z565,Z565⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6976 u70 70) u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2894,Z3868⟩,⟨⟨(R u91 Z967 91),(R Z5594 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2102 121),(R (R Z7376 u77 77) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3103 u108 108),Z4362⟩,⟨⟨Z1203,(R Z5870 u56 56),Z1203,Z1203⟩,⟨Z2432,(R (R Z7755 u98 98) u110 110),Z2432,Z2432⟩,Z3296,Z4626⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1502,(R Z6726 u70 70),Z1502,Z1502⟩,(R u101 Z2740 101),Z3641⟩,⟨⟨(R u7 Z735 7),(R Z5408 u56 56),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z6995 u70 70) u98 98) u110 110),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u121 Z2935 121),(R Z3998 u8 8)⟩,⟨⟨(R u82 Z1026 82),(R Z5710 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z2219 u108 108),(R Z7652 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3158,Z4470⟩,⟨⟨Z1244,(R (R Z6064 u70 70) u98 98),Z1244,Z1244⟩,⟨(R u57 Z2490 57),(R Z7775 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3322,Z4672⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z4901 u8 8),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1566 27),(R Z6836 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2796,Z3746⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z5454 u36 36),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u101 Z1895 101),(R (R Z7013 u70 70) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2953 57),Z4080⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5757 u36 36) u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2284 37),Z7679,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3233,Z4530⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6454 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2600,(R Z7810 u104 104),Z2600,Z2600⟩,Z3382,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4806 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1390 91),(R Z6536 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2662,Z3525⟩,⟨⟨(R u27 Z518 27),Z5316,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1631 u16 16),(R (R Z6923 u70 70) u77 77),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2850,Z3823⟩,⟨⟨(R u82 Z922 82),(R Z5504 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1995 101),(R Z7342 u77 77),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4276 u36 36)⟩,⟨⟨(R u7 Z1167 7),Z5799,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z2406,(R Z7736 u98 98),Z2406,Z2406⟩,Z3274,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4846 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1425 91),(R Z6618 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2695,Z3603⟩,⟨⟨(R u74 Z593 74),Z5361,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1787 u36 36),(R Z6980 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2903,Z3880⟩,⟨⟨(R u91 Z980 91),Z5606,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2128 44),(R (R Z7633 u94 94) u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z3117 57),(R Z4407 u56 56)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z5990 u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2436 44),(R Z7760 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3302,Z4648⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4872 u8 8) u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1509,(R Z6767 u77 77),Z1509,Z1509⟩,(R (R Z2774 u38 38) u56 56),Z3661⟩,⟨⟨(R u80 Z757 80),Z5428,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 Z1879 37),(R (R Z6999 u70 70) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2940 121),(R (R Z4010 u8 8) u36 36)⟩,⟨⟨(R u82 Z1030 82),Z5732,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2224 44),(R (R Z7661 u104 104) u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3174,Z4490⟩,⟨⟨Z1248,(R (R Z6070 u70 70) u104 104),Z1248,Z1248⟩,⟨Z2541,(R Z7785 u110 110),Z2541,Z2541⟩,Z3339,Z4686⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4940,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1584 91),(R Z6843 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2800,Z3756⟩,⟨⟨(R u80 Z821 80),Z5461,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u101 Z1899 101),(R (R Z7023 u70 70) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2973 121),Z4092⟩,⟨⟨(R u21 Z1099 21),(R (R Z5770 u36 36) u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2313 101),(R (R (R Z7689 u94 94) u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240,Z4542⟩,⟨⟨(R Z1330 u10 10),(R Z6470 u110 110),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2621,(R Z7814 u104 104),Z2621,Z2621⟩,Z3388,Z4730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4812 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z1396 27),(R Z6558 u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2679,Z3550⟩,⟨⟨(R u91 Z546 91),Z5334,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u80 Z1651 80),(R (R Z6928 u70 70) u77 77),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2856,Z3833⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z5509,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7359 u77 77) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3074,Z4308⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z5849 u56 56),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2416,(R Z7740 u98 98),Z2416,Z2416⟩,Z3283,Z4592⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4852 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1430 91),(R Z6627 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u37 Z2703 37),Z3616⟩,⟨⟨(R u74 Z605 74),(R Z5376 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1801,(R (R (R Z6984 u70 70) u94 94) u104 104),Z1801,Z1801⟩,(R Z2911 u104 104),Z3886⟩,⟨⟨Z1007,Z5656,Z1007,Z1007⟩,⟨(R u44 Z2175 44),(R Z7643 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3137 121),Z4422⟩,⟨⟨Z1232,Z6014,Z1232,Z1232⟩,⟨(R u44 Z2441 44),(R Z7766 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3308,(R Z4658 u56 56)⟩⟩,⟨⟨⟨Z187,(R (R Z4885 u8 8) u56 56),Z187,Z187⟩,⟨Z1518,(R Z6823 u110 110),Z1518,Z1518⟩,(R (R Z2779 u38 38) u56 56),Z3670⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5432,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u37 Z1885 37),(R Z7004 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2944 121),(R Z4024 u8 8)⟩,⟨⟨Z1040,Z5736,Z1040,Z1040⟩,⟨(R u44 Z2230 44),(R Z7665 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3186,Z4508⟩,⟨⟨Z1252,(R (R Z6079 u70 70) u110 110),Z1252,Z1252⟩,⟨(R u82 Z2571 82),Z7790,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3353,Z4700⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5014 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1591 91),Z6855,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2804,Z3784⟩,⟨⟨Z830,(R (R Z5469 u36 36) u56 56),Z830,Z830⟩,⟨(R u101 Z1904 101),(R Z7027 u70 70),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2977 121),Z4102⟩,⟨⟨Z1109,(R Z5774 u36 36),Z1109,Z1109⟩,⟨(R Z2350 u38 38),(R (R Z7695 u94 94) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3251,Z4550⟩,⟨⟨(R u27 Z1377 27),Z6486,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2630,(R Z7833 u110 110),Z2630,Z2630⟩,Z3443,(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4828 u8 8) u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1400 27),(R Z6570 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2684,Z3568⟩,⟨⟨(R u91 Z555 91),Z5341,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6971 u70 70) u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2887,Z3859⟩,⟨⟨Z936,(R Z5548 u36 36),Z936,Z936⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R Z7371 u77 77) u104 104) u110 110),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R Z3099 u108 108),(R Z4332 u36 36)⟩,⟨⟨(R Z1199 u71 71),(R Z5853 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2427,(R (R Z7745 u98 98) u104 104),Z2427,Z2427⟩,Z3291,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4858 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6720 u70 70) u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u101 Z2729 101),Z3633⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z5399 u56 56),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1814,(R (R Z6989 u70 70) u94 94),Z1814,Z1814⟩,(R u121 Z2931 121),(R Z3982 u8 8)⟩,⟨⟨Z1014,(R Z5689 u56 56),Z1014,Z1014⟩,⟨Z2209,(R Z7648 u98 98),Z2209,Z2209⟩,(R u121 Z3144 121),(R Z4456 u56 56)⟩,⟨⟨Z1238,(R (R Z6058 u70 70) u94 94),Z1238,Z1238⟩,⟨Z2449,(R Z7771 u104 104),Z2449,Z2449⟩,Z3313,Z4664⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4894 u8 8) u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1558 27),(R (R Z6829 u94 94) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2792,Z3694⟩,⟨⟨(R u80 Z811 80),Z5443,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u101 Z1891 101),(R Z7008 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2948 57),(R Z4040 u8 8)⟩,⟨⟨(R u21 Z1057 21),(R Z5748 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2239 44),(R Z7675 u110 110),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3208 u94 94) u110 110),Z4520⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6096 u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u82 Z2585 82),(R (R Z7805 u104 104) u110 110),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3375,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u78 (R u74 Z492 74) 78),Z5022,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R u91 Z1598 91),(R Z6861 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2829 u56 56),Z3792⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5478,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1961 37),(R Z7032 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2982 121),(R Z4216 u36 36)⟩,⟨⟨(R u82 Z1134 82),(R Z5778 u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z7701 u94 94),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3260,(R Z4560 u36 36)⟩,⟨⟨(R u91 Z1381 91),(R (R Z6510 u94 94) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2642,(R Z7837 u110 110),Z2642,Z2642⟩,Z3508,(R (R Z4789 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4801 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1387 91),(R Z6523 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2649,Z7845,Z2649,Z2649⟩,Z3517⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z5039,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨Z1621,Z6875,Z1621,Z1621⟩,Z2840,Z3817⟩,⟨⟨(R u82 Z916 82),Z5492,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u37 Z1972 37),(R (R Z7332 u77 77) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4258⟩,⟨⟨(R u7 Z1158 7),(R Z5787 u36 36),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z2398,(R (R Z7721 u94 94) u110 110),Z2398,Z2398⟩,Z3268,(R (R Z4574 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4839 u8 8) u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1422 91),(R (R Z6606 u104 104) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2691,Z3577⟩,⟨⟨(R u44 Z574 44),(R Z5353 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6977 u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2896,Z3874⟩,⟨⟨(R u91 Z971 91),Z5596,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2106 121),(R (R Z7384 u77 77) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3105,Z4374⟩,⟨⟨Z1206,(R Z5871 u56 56),Z1206,Z1206⟩,⟨Z2433,(R (R Z7756 u98 98) u110 110),Z2433,Z2433⟩,Z3297,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4865 u8 8) u36 36),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1504,(R Z6728 u70 70),Z1504,Z1504⟩,Z2753,Z3642⟩,⟨⟨(R u7 Z738 7),(R Z5412 u56 56),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6996 u70 70) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u121 Z2937 121),(R Z4002 u8 8)⟩,⟨⟨(R u82 Z1027 82),(R Z5711 u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2220 u108 108),(R Z7654 u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3160,(R Z4476 u36 36)⟩,⟨⟨Z1245,(R Z6066 u70 70),Z1245,Z1245⟩,⟨(R u121 Z2516 121),(R Z7782 u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326,(R Z4678 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R Z4902 u8 8),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u27 Z1570 27),(R Z6839 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2797,Z3747⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5457,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u101 Z1896 101),(R (R Z7014 u70 70) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2954 57),(R Z4082 u36 36)⟩,⟨⟨Z1095,(R Z5760 u36 36),Z1095,Z1095⟩,⟨(R u37 Z2285 37),Z7680,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234,Z4536⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6458,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2604,(R Z7811 u104 104),Z2604,Z2604⟩,Z3384,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4807 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1391 91),(R (R Z6538 u98 98) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2675,Z3545⟩,⟨⟨(R u27 Z522 27),Z5320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u80 Z1640 80),(R (R (R Z6924 u70 70) u77 77) u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2853,Z3824⟩,⟨⟨(R u82 Z924 82),Z5506,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1996 101),(R (R (R Z7347 u77 77) u94 94) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4290⟩,⟨⟨(R u7 Z1168 7),Z5820,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨Z2411,(R Z7737 u98 98),Z2411,Z2411⟩,Z3276,(R Z4582 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4847 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1426 91),(R Z6622 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2696,Z3613⟩,⟨⟨(R u80 Z596 80),Z5366,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1788 u36 36),(R Z6981 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2908 u104 104),Z3881⟩,⟨⟨(R u91 Z982 91),Z5636,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2134,(R Z7638 u94 94),Z2134,Z2134⟩,(R u57 Z3118 57),(R Z4408 u56 56)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),Z5994,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2437,(R Z7761 u98 98),Z2437,Z2437⟩,Z3303,Z4650⟩⟩,⟨⟨⟨Z174,(R Z4876 u8 8),Z174,Z174⟩,⟨Z1511,(R (R Z6771 u77 77) u104 104),Z1511,Z1511⟩,(R (R Z2776 u38 38) u56 56),Z3663⟩,⟨⟨(R u80 Z760 80),Z5429,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1880 37),(R (R Z7000 u70 70) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R u82 Z1031 82),Z5733,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u44 Z2226 44),(R Z7662 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3178,(R Z4500 u56 56)⟩,⟨⟨Z1249,(R (R Z6071 u70 70) u104 104),Z1249,Z1249⟩,⟨Z2553,(R Z7786 u110 110),Z2553,Z2553⟩,Z3341,Z4688⟩⟩,⟨⟨⟨(R u80 Z396 80),Z4957,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1585 91),(R Z6845 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2801,Z3775⟩,⟨⟨(R u80 Z822 80),Z5462,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1901 101),(R (R Z7024 u70 70) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2974 121),Z4094⟩,⟨⟨(R u21 Z1103 21),(R Z5771 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2316 101),(R (R Z7692 u94 94) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245,Z4544⟩,⟨⟨(R (R Z1331 u10 10) u18 18),(R Z6471 u110 110),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2623,(R Z7815 u104 104),Z2623,Z2623⟩,Z3390,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4816 u8 8) u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1397 27),(R Z6559 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2681,Z3551⟩,⟨⟨(R u91 Z548 91),Z5335,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u80 Z1652 80),(R (R Z6929 u70 70) u77 77),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2857,Z3835⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z5519,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7360 u77 77) u98 98),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z3089,Z4318⟩,⟨⟨(R Z1196 u85 85),Z5850,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2418,(R (R (R Z7742 u98 98) u104 104) u110 110),Z2418,Z2418⟩,(R Z3285 u56 56),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4855 u8 8) u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1446,(R Z6666 u110 110),Z1446,Z1446⟩,(R u37 (R u21 Z2710 21) 37),Z3619⟩,⟨⟨(R u80 Z608 80),(R Z5377 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1811,(R (R (R Z6986 u70 70) u94 94) u110 110),Z1811,Z1811⟩,(R u57 Z2923 57),Z3890⟩,⟨⟨Z1008,(R Z5659 u56 56),Z1008,Z1008⟩,⟨Z2181,(R (R Z7644 u98 98) u104 104),Z2181,Z2181⟩,(R u121 Z3138 121),(R Z4432 u36 36)⟩,⟨⟨Z1233,Z6016,Z1233,Z1233⟩,⟨Z2443,(R Z7767 u98 98),Z2443,Z2443⟩,Z3309,(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4886 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1521 u14 14),Z6824,(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z2784,Z3689⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5433 u36 36),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7005 u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2945 121),(R Z4026 u8 8)⟩,⟨⟨(R u21 Z1044 21),Z5737,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2233 44),(R Z7666 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3195,Z4512⟩,⟨⟨Z1253,(R Z6086 u70 70),Z1253,Z1253⟩,⟨(R u82 Z2574 82),Z7793,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3359,Z4704⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5018 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1592 91),(R (R Z6857 u104 104) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2805,Z3786⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5470 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),(R Z7028 u70 70),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110)⟩,(R u121 Z2978 121),(R Z4108 u56 56)⟩,⟨⟨Z1110,(R (R Z5775 u36 36) u56 56),Z1110,Z1110⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7696 u94 94) u98 98),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3252,Z4552⟩,⟨⟨(R u91 Z1378 91),Z6489,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2632,(R Z7834 u110 110),Z2632,Z2632⟩,Z3446,(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4831 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1401 27),(R Z6572 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2685,Z3570⟩,⟨⟨(R u91 Z557 91),Z5345,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6972 u70 70) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2889,Z3861⟩,⟨⟨(R u27 Z941 27),(R Z5550 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),(R (R Z7372 u77 77) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3100,Z4342⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5857 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2429,(R (R Z7746 u98 98) u104 104),Z2429,Z2429⟩,Z3293,Z4612⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4861 u8 8) u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6721 u70 70) u98 98),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R u101 Z2732 101),Z3635⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z5401,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1817,(R (R Z6991 u70 70) u94 94),Z1817,Z1817⟩,(R u121 Z2932 121),(R Z3986 u8 8)⟩,⟨⟨(R u82 Z1016 82),Z5691,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2211,(R Z7649 u98 98),Z2211,Z2211⟩,(R u121 Z3149 121),Z4462⟩,⟨⟨Z1240,(R (R Z6061 u70 70) u98 98),Z1240,Z1240⟩,⟨(R u44 Z2452 44),(R Z7772 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3314,Z4666⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4898 u8 8) u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1559 27),(R Z6830 u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2793,Z3696⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z5444 u36 36),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u101 Z1892 101),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2950 57),(R Z4042 u8 8)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5749 u56 56),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2242 44),(R Z7676 u110 110),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3209 u94 94) u110 110),Z4524⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6098 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2588 u98 98),(R (R Z7806 u104 104) u110 110),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3376,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u74 Z495 74),Z5026,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1603,(R Z6862 u104 104),Z1603,Z1603⟩,(R Z2830 u56 56),Z3810⟩,⟨⟨(R u82 Z910 82),Z5488,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z7033 u70 70),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2998,Z4226⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R Z5779 u36 36) u56 56),(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨Z2382,(R Z7702 u94 94),Z2382,Z2382⟩,Z3262,(R Z4564 u36 36)⟩,⟨⟨(R u91 Z1382 91),(R (R Z6512 u94 94) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2644,(R Z7838 u110 110),Z2644,Z2644⟩,Z3509,(R (R Z4795 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20582 ok20582)
