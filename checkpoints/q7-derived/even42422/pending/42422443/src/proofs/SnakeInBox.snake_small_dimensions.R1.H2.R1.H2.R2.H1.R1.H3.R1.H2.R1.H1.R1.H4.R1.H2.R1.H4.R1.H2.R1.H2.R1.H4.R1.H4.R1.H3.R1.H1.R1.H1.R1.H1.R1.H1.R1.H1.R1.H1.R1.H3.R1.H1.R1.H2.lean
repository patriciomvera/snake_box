import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s15141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129752305074196) (lf 57349) (lf 57349)) (lf 131403519221903) (lf 15772459235) (lf 3408215)) (node (node (lf 1269899) (lf 1900648) (lf 1269899) (lf 1269899)) (lf 35738222026781) (lf 16040943843) (lf 139649252048936)) (node (lf 1269787) (lf 12027664488512300269574) (lf 16443416757) (lf 9150620980841263448104)) (node (lf 11208532131) (lf 6241869907) (lf 8658067577) (lf 108861046964236))) (node (node (node (lf 1335443) (lf 108861986488346) (lf 1335443) (lf 1335443)) (lf 105564995961000) (lf 130307766132901) (lf 3424633)) (node (node (lf 95668115988618) (lf 120958090969136) (lf 95668115988618) (lf 95668115988618)) (lf 95509714830349899919622172) (lf 7449927727) (lf 139653010145376)) (node (lf 15944730714125) (lf 14027399305) (lf 17114816731) (lf 6493920521460625080328)) (node (lf 3154452519) (lf 12839492374438441861148) (lf 1157564759124410560) (lf 140746884644876))) (node (node (node (lf 1220741) (lf 96768029491236) (lf 1220741) (lf 1220741)) (lf 1564857) (lf 131407143526599) (lf 16912572540)) (node (node (lf 117110136283283) (lf 130855172161606) (lf 117110136283283) (lf 117110136283283)) (lf 12953575599) (lf 7449747505) (lf 810731499300421656)) (node (lf 121506572230797) (lf 7449731087) (lf 141304224522429) (lf 96766150443016)) (node (lf 89464347826477860678582308) (lf 105784551419033653416149022) (lf 3260687) (lf 130851414065166))) (node (node (node (lf 7305658333200028598407) (lf 129754184122416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953526441) (lf 66527500738601) (lf 86871887822876)) (node (node (lf 10268893319) (lf 130856782774366) (lf 10268893319) (lf 10268893319)) (lf 141300197728441) (lf 2056419) (lf 1026906483658686492)) (node (lf 122606218076303) (lf 14832804051) (lf 140204578824415) (lf 78074720927756)) (node (lf 33538393350157) (lf 70925010329681) (lf 3391803) (lf 84672327663636)))) (node (node (node (node (lf 286727) (lf 8707854076080038838292) (lf 286727) (lf 286727)) (lf 1071953480082833550) (lf 15772442787) (lf 3293533)) (node (node (lf 1206988891270258698) (lf 122060555403356) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 68723570860085) (lf 8389501029) (lf 16643981356)) (node (lf 102814874558611) (lf 127008023044231) (lf 136905641238713) (lf 864793387331960876)) (node (lf 88255274414894044227608610) (lf 14967087323) (lf 8658034785) (lf 129751768203276))) (node (node (node (lf 1409359877) (lf 129752707727386) (lf 1409359877) (lf 1409359877)) (lf 33538661720085) (lf 16443613413) (lf 3416479)) (node (node (lf 10403094675) (lf 130853695766576) (lf 10403094675) (lf 10403094675)) (lf 139100906021021) (lf 140203773485231) (lf 136354877866086)) (node (lf 1946329101) (lf 1925339) (lf 9372081034554964132026) (lf 90169080578056)) (node (lf 15503532199) (lf 123709890977949) (lf 3178761) (lf 8707908114877520871436))) (node (node (node (lf 4764803079) (lf 120957285662756) (lf 4764803079) (lf 4764803079)) (lf 1564823) (lf 1044962122311188646) (lf 1008911878976176192)) (node (node (lf 117110136316053) (lf 8781650087062056714310) (lf 117110136316053) (lf 117110136316053)) (lf 12819325087) (lf 8657936433) (lf 1134990677302935576)) (node (lf 846763051944411276) (lf 15034097864) (lf 9445872513900345131228) (lf 108860778528776)) (node (lf 101716705222821) (lf 123710025162911) (lf 3162395) (lf 122055320911886))) (node (node (node (lf 1188972292462395396) (lf 127555966140476) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 16711622825) (lf 136904835915945) (lf 102265050841116)) (node (node (lf 10671546503) (lf 130857722298476) (lf 10671546503) (lf 10671546503)) (lf 1153027620231151800) (lf 8121131109) (lf 9297969746852769595420)) (node (lf 999886538786652302) (lf 16443416725) (lf 1153061709118423230) (lf 8117234002149041668108)) (node (lf 59927477723173) (lf 8657838173) (lf 3440961) (lf 103364025614356)))) (node (node (node (node (lf 1138821) (lf 114359544709146) (lf 1138821) (lf 1138821)) (lf 26941189365801) (lf 130307766132963) (lf 3309933)) (node (node (lf 10470137994) (lf 127558247841886) (lf 10470137994) (lf 10470137994)) (lf 35738221977629) (lf 139104127639781) (lf 105565599039546)) (node (lf 6862900449933387776138) (lf 126458200121478) (lf 136905574121656) (lf 9297996781644673400884)) (node (lf 125906229436579) (lf 14967070931) (lf 141304359002305) (lf 8117414146134136815628))) (node (node (node (lf 2483200005) (lf 9445795899922336022554) (lf 2483200005) (lf 2483200005)) (lf 101716973625493) (lf 1892455) (lf 10604339230)) (node (node (lf 1220629) (lf 122058407919676) (lf 1220629) (lf 1220629)) (lf 1135012671898730676) (lf 139654017630382) (lf 6198808653873847435288)) (node (lf 6241361933) (lf 5436465223) (lf 141304224768237) (lf 8707601867903835865096)) (node (lf 15503581351) (lf 139103322218653) (lf 3195149) (lf 8707529813608332689422))) (node (node (node (lf 10134560903) (lf 130852890460196) (lf 10134560903) (lf 10134560903)) (lf 8120639541) (lf 7047274597) (lf 1117015862219309152)) (node (node (lf 7822230220957885309074) (lf 140751448047696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 17114325151) (lf 7047094321) (lf 8412471988117571960860)) (node (lf 1302559) (lf 14430150867) (lf 9445872510601273245884) (lf 127552476479496)) (node (lf 128104984289417) (lf 1008928926708973726) (lf 3227941) (lf 8560280120191559106574))) (node (node (node (lf 900803497552822404) (lf 129755660517446) (lf 900803497552822404) (lf 900803497552822404)) (lf 1414197357364871227) (lf 1049465172316979368) (lf 136349911810076)) (node (node (lf 1253401) (lf 8707908159957497610334) (lf 1253401) (lf 1253401)) (lf 15369674953) (lf 16712114405) (lf 8486529180390187106332)) (node (lf 6509813789) (lf 122609976631495) (lf 70927023841401) (lf 84671790792716)) (node (lf 61026184060943) (lf 141302345490641) (lf 3227975) (lf 96766955749396)))) (node (node (node (node (lf 1204359) (lf 7305757414586021543962) (lf 1204359) (lf 1204359)) (lf 4362477613) (lf 130307497681061) (lf 3482023)) (node (node (lf 9961593105864873598986) (lf 103365904662576) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 33538661785629) (lf 138554371817700) (lf 139650862661696)) (node (lf 1286173) (lf 128107132035271) (lf 16980599019) (lf 76974940848136)) (node (lf 1026913085091496068) (lf 16846119067) (lf 141304224751809) (lf 122055186694156))) (node (node (node (lf 10000375941) (lf 1343524) (lf 10000375941) (lf 10000375941)) (lf 1098981675520925844) (lf 128108608643271) (lf 12886040640)) (node (node (lf 83418980840616371656237060) (lf 120959567364166) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 4362592315) (lf 8657952873) (lf 8412471985918548705304)) (node (lf 86322065875085) (lf 6375989319) (lf 141304224719085) (lf 1114120)) (node (lf 26940786647049) (lf 1135028616763703452) (lf 3326221) (lf 108861181181966))) (node (node (node (lf 11208351879) (lf 103365904662576) (lf 11208351879) (lf 11208351879)) (lf 12953526453) (lf 7047274537) (lf 10200907800)) (node (node (lf 2080579607) (lf 130856648556636) (lf 2080579607) (lf 2080579607)) (lf 8657575985) (lf 1666398940121808978) (lf 810733698323677212)) (node (lf 6375596047) (lf 14430134419) (lf 141304358985951) (lf 8560289124092278980616)) (node (lf 8560118009301034123400) (lf 1843297) (lf 3391797) (lf 8781695092272004923406))) (node (node (node (lf 122891) (lf 130855843250256) (lf 122891) (lf 122891)) (lf 137451705688218) (lf 7449976939) (lf 105564391079976)) (node (lf 84122707067016) (lf 15302459524) (lf 16980549845) (lf 1026930677478359080)) (node (lf 1297089471254331416) (lf 118211594469526) (lf 70927023808609) (lf 90169349013516)) (node (lf 97318524477583) (lf 140752589668572) (lf 3178833) (lf 108861583835156))))) (node (node (node (node (node (lf 155653) (lf 130851816718356) (lf 155653) (lf 155653)) (lf 131403384938639) (lf 15369789603) (lf 3539287)) (node (node (lf 1155085) (lf 1933420) (lf 1155085) (lf 1155085)) (lf 68723839311931) (lf 16846282987) (lf 11677319212)) (node (lf 85232590831888008332066826) (lf 12027736546106338197510) (lf 13872528070710125199416) (lf 837768490630152236)) (node (lf 15235063971) (lf 8255152219) (lf 70926889590849) (lf 1146892))) (node (node (node (lf 729663413244969092) (lf 120956614574106) (lf 729663413244969092) (lf 729663413244969092)) (lf 12886352040) (lf 16443580645) (lf 3449251)) (node (node (lf 783713206178758790) (lf 122057602613296) (lf 783713206178758790) (lf 783713206178758790)) (lf 106115557187741) (lf 61030076833839) (lf 126459138850916)) (node (lf 51129237069845) (lf 15638012041) (lf 17114816699) (lf 81372987424776)) (node (lf 11342766243) (lf 12839492374438441811996) (lf 1157564759124213952) (lf 8560280119092047478796))) (node (node (node (lf 1351813) (lf 8117360116132747804708) (lf 1351813) (lf 1351813)) (lf 1515687) (lf 131407143297191) (lf 17046790270)) (node (node (lf 99516339658901) (lf 140750776959046) (lf 99516339658901) (lf 99516339658901)) (lf 12953575583) (lf 7315726417) (lf 864774695634173976)) (node (lf 121508719730843) (lf 1712209) (lf 139104664527069) (lf 8191147077034557440008)) (node (lf 97318121824421) (lf 105785658228184424664121374) (lf 3326223) (lf 96766553096206))) (node (node (node (lf 1122313) (lf 108864268189756) (lf 1122313) (lf 1122313)) (lf 12953526425) (lf 8121032745) (lf 92369446043676)) (node (node (lf 14429659287) (lf 129757942218856) (lf 14429659287) (lf 14429659287)) (lf 141300197728433) (lf 2056403) (lf 1134992876326191132)) (node (lf 122606218043535) (lf 14295916693) (lf 140203773386943) (lf 9445372553860781031436)) (node (lf 59927477755949) (lf 6510338129) (lf 3309885) (lf 8117261028144852451348)))) (node (node (node (node (lf 548871) (lf 8707908119275567382548) (lf 548871) (lf 548871)) (lf 1071961176731410574) (lf 1053968771944571042) (lf 3342685)) (node (node (lf 9887652997285959254020) (lf 127558113624156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 33539064438813) (lf 7315693613) (lf 16912449580)) (node (lf 120409073885339) (lf 126458200129735) (lf 141303956185273) (lf 1135009369000722476)) (node (lf 88255274378863047984037892) (lf 14832853203) (lf 8658034753) (lf 130851279847436))) (node (node (node (lf 2483101701) (lf 140747824168986) (lf 2483101701) (lf 2483101701)) (lf 11363716799950966136852) (lf 15906676901) (lf 3383707)) (node (node (lf 14161191059) (lf 140749300564016) (lf 14161191059) (lf 14161191059)) (lf 106115557138589) (lf 139654017663206) (lf 138555109113976)) (node (lf 4093878293) (lf 1794187) (lf 2072701) (lf 6493992579054663139336)) (node (lf 11745419427) (lf 139103053766869) (lf 3211529) (lf 9445777877827245113356))) (node (node (node (lf 1543626759) (lf 122056797306916) (lf 1543626759) (lf 1543626759)) (lf 1368215) (lf 1071984270166769830) (lf 1116998270033264704)) (node (node (lf 117110136348821) (lf 120960238452816) (lf 117110136348821) (lf 117110136348821)) (lf 17114325179) (lf 7315529777) (lf 8486529178191163850776)) (node (lf 990878240020267148) (lf 1712328) (lf 9445872513900345131196) (lf 8781541966586139164680)) (node (lf 97318121808009) (lf 140202833862815) (lf 3277083) (lf 127552879132686))) (node (node (node (lf 9740061028098481635332) (lf 129754989428796) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 16711622809) (lf 136904835670185) (lf 123155772080156)) (node (node (lf 14429708439) (lf 140753327095916) (lf 14429708439) (lf 14429708439)) (lf 1153027620231151792) (lf 8121131093) (lf 7084387479601361141788)) (node (lf 999903581552459926) (lf 1098999269653364884) (lf 1153061708313116862) (lf 8559955859918876213260)) (node (lf 59926403915789) (lf 8657838161) (lf 3547567) (lf 108861583835156)))) (node (node (node (node (lf 1204357) (lf 1261594) (lf 1204357) (lf 1204357)) (lf 3288719401) (lf 15638241507) (lf 3285391)) (node (node (lf 1171471) (lf 129757942218856) (lf 1171471) (lf 1171471)) (lf 68723839311925) (lf 138554371817700) (lf 123158187999296)) (node (lf 8043492070650799079562) (lf 14027399367) (lf 140754200363192) (lf 9298276011418640646208)) (node (lf 125906229469349) (lf 16846151899) (lf 141304358969569) (lf 8560136003903971360780))) (node (node (node (lf 9463472261) (lf 96768029491236) (lf 9463472261) (lf 9463472261)) (lf 103915996881045) (lf 61029942616135) (lf 11275427880)) (node (node (lf 83417800140907063963435012) (lf 129754989428796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9298023808194401697948) (lf 7449976937) (lf 702645107706527768)) (node (lf 6241624093) (lf 6376005711) (lf 141304224768221) (lf 9445471630853560107016)) (node (lf 15503515783) (lf 1135030266232520916) (lf 3244301) (lf 84671925010446))) (node (node (node (lf 11208302727) (lf 140748495257636) (lf 11208302727) (lf 11208302727)) (lf 4362543129) (lf 66527500755045) (lf 1144037459983581280)) (node (node (lf 7822230218758660702340) (lf 122060555403356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1581121) (lf 8657707057) (lf 8486258964412544385052)) (node (lf 2080595983) (lf 14698586323) (lf 2089087) (lf 129751499767816)) (node (lf 6789194545579406164104) (lf 1144037465621479582) (lf 3309861) (lf 8781641049076476379150))) (node (node (node (lf 900812293645844612) (lf 140750776959046) (lf 900812293645844612) (lf 900812293645844612)) (lf 138001394393243) (lf 1117020816129196200) (lf 13423067166)) (node (node (lf 1677893641) (lf 9445804944504986124382) (lf 1677893641) (lf 1677893641)) (lf 14295834757) (lf 16712114389) (lf 9150611967044938924060)) (node (lf 4362330137) (lf 122609976533143) (lf 8658083965) (lf 8117261023746805940236)) (node (lf 61026049777679) (lf 141302345474257) (lf 3342663) (lf 8707655917696434176020)))) (node (node (node (node (lf 1335431) (lf 103364428267546) (lf 1335431) (lf 1335431)) (lf 105564995961000) (lf 15369789605) (lf 3391859)) (node (node (lf 96217938911367) (lf 108863462883376) (lf 96217938911367) (lf 96217938911367)) (lf 68723570810925) (lf 16913375460) (lf 123159530176596)) (node (lf 1946378253) (lf 114912455614601) (lf 16980599003) (lf 78074452492296)) (node (lf 8412526037914533249156) (lf 9224371956933029675162) (lf 141304224555201) (lf 127552744914956))) (node (node (node (lf 11074117765) (lf 127554355527716) (lf 11074117765) (lf 11074117765)) (lf 1098979476296204436) (lf 131407277777095) (lf 15033524320)) (node (node (lf 99516071190675) (lf 122059079008326) (lf 99516071190675) (lf 99516071190675)) (lf 8523358271) (lf 7449944145) (lf 8486258962213521129496)) (node (lf 103914386186389) (lf 7449731143) (lf 141304224719069) (lf 120955406614536)) (node (lf 31338833158153) (lf 1135030266232471708) (lf 3162383) (lf 1163278))) (node (node (node (lf 13355835527) (lf 1441840) (lf 13355835527) (lf 13355835527)) (lf 12416622761) (lf 66527500754985) (lf 105563317338136)) (node (node (lf 5838675991) (lf 140752253354076) (lf 5838675991) (lf 5838675991)) (lf 96718788228421268288241712) (lf 2056437) (lf 837755296490553372)) (node (lf 52228882915343) (lf 981902380739747986) (lf 141304358887647) (lf 9445732839631948070920)) (node (lf 8560118009301034107016) (lf 53332690051153) (lf 3359031) (lf 9445777878926756741134))) (node (node (node (lf 221195) (lf 140751448047696) (lf 221195) (lf 221195)) (lf 1548349) (lf 16040960235) (lf 125355600674856)) (node (lf 101165338640532) (lf 125358554284164) (lf 16980549813) (lf 1117002670025932840)) (node (lf 1297089473536049180) (lf 122060220711062) (lf 70927023808577) (lf 9445471633052583362572)) (node (lf 131403519221927) (lf 140752589668560) (lf 3211601) (lf 120956211920916))))) (node (node (node (node (node (lf 286725) (lf 140747421515796) (lf 286725) (lf 286725)) (lf 131404458745999) (lf 15772475619) (lf 3195229)) (node (node (lf 1206980094170578948) (lf 1949806) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 33539064504365) (lf 1126030764565946594) (lf 12080021548)) (node (lf 102815008792731) (lf 98531217821735768159698950) (lf 1693423836756607032) (lf 864790088797028396)) (node (lf 124255955353763) (lf 6241869851) (lf 8658067521) (lf 122055186694156))) (node (node (node (lf 1089541) (lf 122056126218266) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 134705812644005) (lf 3187075)) (node (node (lf 1812111379) (lf 127555160834096) (lf 1812111379) (lf 1812111379)) (lf 103916399665309) (lf 69826438324271) (lf 136354743648356)) (node (lf 33537051025421) (lf 1044949476249747592) (lf 16846250171) (lf 84671522357256)) (node (lf 11745435815) (lf 123709890978005) (lf 1157563659344150720) (lf 8781641047976964751372))) (node (node (node (lf 1105927) (lf 8707655926492527198244) (lf 1105927) (lf 1105927)) (lf 1515671) (lf 1071984270166999238) (lf 702645114081869848)) (node (node (lf 117108525703317) (lf 8781641079862801956934) (lf 117108525703317) (lf 117108525703317)) (lf 17114341567) (lf 7315726385) (lf 1026904284635430936)) (node (lf 103914386137229) (lf 184724396580942) (lf 139104664527037) (lf 8560081958509419560968)) (node (lf 92919941079177) (lf 140202833862875) (lf 3227925) (lf 8117414147233648443406))) (node (node (node (lf 9740061028098481635332) (lf 1540156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 16711688377) (lf 128108608659657) (lf 10469343260)) (node (node (lf 10671546515) (lf 130857453863016) (lf 10671546515) (lf 10671546515)) (lf 141300197695665) (lf 1859795) (lf 6862999529118679597084)) (node (lf 122608365592719) (lf 16443482325) (lf 1153061709118554334) (lf 6936642381429482881036)) (node (lf 59926672416781) (lf 70925010313297) (lf 3350935) (lf 90169885884436)))) (node (node (node (node (lf 286739) (lf 8781713109969049321492) (lf 286739) (lf 286739)) (lf 1071961176664227982) (lf 1876069) (lf 3162463)) (node (node (lf 85771370446980) (lf 129757136912476) (lf 85771370446980) (lf 85771370446980)) (lf 68723570860077) (lf 8389500973) (lf 17046683692)) (node (lf 102815008776339) (lf 117661167575174) (lf 140754200461544) (lf 1135012667535654956)) (node (lf 88255274414894044026257412) (lf 16846135515) (lf 70926620958785) (lf 96766418878476))) (node (node (node (lf 1409392645) (lf 8560280126788628873242) (lf 1409392645) (lf 1409392645)) (lf 103916265447589) (lf 16443547813) (lf 10201686040)) (node (node (lf 14161240211) (lf 8560280138883256778800) (lf 14161240211) (lf 14161240211)) (lf 139101174472885) (lf 131407344877742) (lf 139654620758136)) (node (lf 6241361941) (lf 1925259) (lf 70926889361469) (lf 90169080578056)) (node (lf 15503515811) (lf 139103322218709) (lf 3227913) (lf 9445804899425009385484))) (node (node (node (lf 4764852231) (lf 127554355527716) (lf 4764852231) (lf 4764852231)) (lf 104465954029718) (lf 1071983720075411622) (lf 1144019867797536832)) (node (node (lf 6641530511650192507012) (lf 127557308317776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226783) (lf 8657903697) (lf 9150611964845915668504)) (node (lf 990895282651873420) (lf 1835217) (lf 9445872513899808129212) (lf 120955406614536)) (node (lf 128104984289445) (lf 140202699579551) (lf 3211553) (lf 129751902421006))) (node (node (node (lf 1188972293469052934) (lf 130854501072956) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 9150449853405299277976) (lf 1117020816129425608) (lf 125354795368476)) (node (node (lf 14429642887) (lf 140753461313646) (lf 14429642887) (lf 14429642887)) (lf 1153027620096901296) (lf 8121131061) (lf 9297996768450533867548)) (node (lf 999903581552459918) (lf 1761367) (lf 1148555359906676926) (lf 9445399575458545303564)) (node (lf 59927477723149) (lf 123710025212113) (lf 3162439) (lf 1212436)))) (node (node (node (node (lf 1335429) (lf 127553684439066) (lf 1335429) (lf 1335429)) (lf 4362477615) (lf 128108474425509) (lf 3375473)) (node (node (lf 9961593097067773902854) (lf 140753058660456) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 35738221912093) (lf 15906717924) (lf 136352327729216)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 8389615675) (lf 1117018065336205412)) (node (lf 810740302977712260) (lf 14967070875) (lf 141304358772929) (lf 9445624755439914237964))) (node (node (node (lf 11074084997) (lf 103365099356196) (lf 11074084997) (lf 11074084997)) (lf 134702322458773) (lf 61029808365639) (lf 1138732)) (node (node (lf 83418980732527781374738436) (lf 140750105870396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1135012671898730652) (lf 8657952877) (lf 756688303235072024)) (node (lf 33537050976269) (lf 7449747535) (lf 139105067180253) (lf 96766150443016)) (node (lf 1384489) (lf 1008927827197329564) (lf 3260685) (lf 8707601871202370748430))) (node (node (node (lf 13355786375) (lf 8707854084876131860516) (lf 13355786375) (lf 13355786375)) (lf 8120705081) (lf 57731273498665) (lf 1144050654123114616)) (node (node (lf 7822230220957683957892) (lf 127558113624156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362575921) (lf 13577380159482921549872) (lf 9150341751067296202780)) (node (lf 6375596059) (lf 14295916691) (lf 70927023726687) (lf 130851011411976)) (node (lf 8560081976655523119240) (lf 1144037465621446814) (lf 3375401) (lf 8560289127390813863950))) (node (node (node (lf 7379454317793297612932) (lf 1704016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 104466222637210) (lf 1117020815994978472) (lf 11274649640)) (node (node (lf 3825410069) (lf 9445795942803289505896) (lf 3825410069) (lf 3825410069)) (lf 15302557896) (lf 16712114357) (lf 9150620974244193681436)) (node (lf 6509813785) (lf 122060220809414) (lf 70927023841345) (lf 8191048000041778364428)) (node (lf 61027123585039) (lf 1153045214564942032) (lf 3162443) (lf 103364025614356)))) (node (node (node (node (lf 1204363) (lf 8117414153830718210074) (lf 1204363) (lf 1204363)) (lf 11879694504) (lf 134706081112293) (lf 3252619)) (node (node (lf 86871016292486) (lf 8191246178216592326704) (lf 86871016292486) (lf 86871016292486)) (lf 68723570745373) (lf 1957999) (lf 126458870415456)) (node (lf 4093878299) (lf 128106595147913) (lf 16980598971) (lf 8190993954647226564616)) (node (lf 1026919682161262724) (lf 1810525) (lf 141303956119745) (lf 129751768203276))) (node (node (node (lf 1155205) (lf 129753378816036) (lf 1155205) (lf 1155205)) (lf 1098981675319459988) (lf 131407277777063) (lf 15301959780)) (node (node (lf 99516339626131) (lf 127556637229126) (lf 99516339626131) (lf 99516339626131)) (lf 4228243487) (lf 7449944113) (lf 9150341748868272947224)) (node (lf 121506572230805) (lf 5302181903) (lf 141304224653533) (lf 129751499767816)) (node (lf 57727112224777) (lf 1826911) (lf 3211535) (lf 122055320911886))) (node (node (node (lf 13355901063) (lf 120958090969136) (lf 13355901063) (lf 13355901063)) (lf 12416622745) (lf 8121032805) (lf 123155503644696)) (node (node (lf 10268893331) (lf 127558247841886) (lf 10268893331) (lf 10268893331)) (lf 141300197744817) (lf 2007267) (lf 864776894657429532)) (node (lf 87421577519247) (lf 1744981) (lf 141304358887615) (lf 9445777875628221857800)) (node (lf 26941055082509) (lf 70925010329693) (lf 3473719) (lf 9445804900524521013262))) (node (node (node (lf 1155211) (lf 1802332) (lf 1155211) (lf 1155211)) (lf 35738222026805) (lf 15906726115) (lf 136350717116456)) (node (lf 101165338640520) (lf 15302557828) (lf 16443547861) (lf 8486529186987256873000)) (node (lf 1297089473536032792) (lf 1794139) (lf 8658083905) (lf 96766418878476)) (node (lf 105015240155279) (lf 140752589652176) (lf 3244369) (lf 122055723565076))))) (node (node (node (node (node (lf 155655) (lf 8560280123490093989908) (lf 155655) (lf 155655)) (lf 1071961176731410598) (lf 15504007331) (lf 3277149)) (node (node (lf 1206988890263601156) (lf 2097280) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 33539064504349) (lf 1941613) (lf 15301640236)) (node (lf 120407194837147) (lf 127008023060679) (lf 141303956283577) (lf 1135006070465789996)) (node (lf 1351717) (lf 6376087579) (lf 70926889394241) (lf 127552744914956))) (node (node (node (lf 872488965) (lf 127553684439066) (lf 872488965) (lf 872488965)) (lf 64325255864341) (lf 15638241445) (lf 3219847)) (node (node (lf 10134659219) (lf 129754184122416) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 131407411994799) (lf 138553766936676)) (node (lf 51129237069837) (lf 12175328519692063621130) (lf 16846119099) (lf 8559982879317617229832)) (node (lf 11342766215) (lf 139103322218715) (lf 3383707) (lf 8707863078881247084556))) (node (node (node (lf 1006706695) (lf 108862657576996) (lf 1006706695) (lf 1006706695)) (lf 1564839) (lf 1071984270166999206) (lf 711654512359882780)) (node (node (lf 99516071190661) (lf 8560289158177139441734) (lf 99516071190661) (lf 99516071190661)) (lf 12819325103) (lf 8657936465) (lf 1116976278525018136)) (node (lf 121508719730837) (lf 15034097864) (lf 139104127525053) (lf 8560136001704948105224)) (node (lf 128104984289447) (lf 123710025195679) (lf 3277077) (lf 8560181040999756775438))) (node (node (node (lf 1188963496369373188) (lf 120958896275516) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12416524441) (lf 128108608659625) (lf 98966515908636)) (node (node (lf 14429642899) (lf 140753058660456) (lf 14429642899) (lf 14429642899)) (lf 869299194305118384) (lf 137455329886418) (lf 7084360458003596869660)) (node (lf 855771350710796430) (lf 14832803989) (lf 1153061709118554302) (lf 81373255860236)) (node (lf 33538124849165) (lf 6510321745) (lf 3408193) (lf 90169885884436)))) (node (node (node (node (lf 1106053) (lf 108861986488346) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 59930430971941) (lf 3318163)) (node (node (lf 9463480452) (lf 130856648556636) (lf 9463480452) (lf 9463480452)) (lf 35738221977645) (lf 13429788191944845590572) (lf 105565196386356)) (node (lf 120409073901723) (lf 126457260597382) (lf 140754200461496) (lf 7084387492795500675124)) (node (lf 88255274414894044227608580) (lf 14832853147) (lf 8657838145) (lf 8560081960708442816524))) (node (node (node (lf 2483134469) (lf 9445777885523826507802) (lf 2483134469) (lf 2483134469)) (lf 103916265447573) (lf 9003074085041039229092) (lf 10470121500)) (node (node (lf 945840594210685075) (lf 8707854091473201627184) (lf 945840594210685075) (lf 945840594210685075)) (lf 139100905971869) (lf 139654017663150) (lf 139654889193596)) (node (lf 4093878285) (lf 15705260170) (lf 68726792364093) (lf 8191093033839028895752)) (node (lf 11745419399) (lf 123709890928797) (lf 3178765) (lf 81373390077966))) (node (node (node (lf 9597689991) (lf 129753378816036) (lf 9597689991) (lf 9597689991)) (lf 1515577) (lf 1908841) (lf 136352864755832)) (node (node (lf 7822122132367603810436) (lf 129756331606096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325167) (lf 8657903665) (lf 9150620972045170425880)) (node (lf 990895282651824268) (lf 15034097864) (lf 9335178535360133824700) (lf 122054918258696)) (node (lf 128105521225897) (lf 1144037465621479638) (lf 3277089) (lf 140747018862606))) (node (node (node (lf 1188972293469052932) (lf 1622086) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1531963) (lf 1117020816129425576) (lf 126454307012636)) (node (node (lf 7895918115861830975622) (lf 8707908158857985982556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 581699) (lf 16980582645) (lf 1008916278163537948)) (node (lf 2080612377) (lf 1540282755446358038) (lf 2105473) (lf 6936669403027247153164)) (node (lf 1433647) (lf 141302345490653) (lf 3211591) (lf 130851816718356)))) (node (node (node (node (lf 1138823) (lf 96767358402586) (lf 1138823) (lf 1138823)) (lf 35737416605737) (lf 15906676963) (lf 3441009)) (node (node (lf 9961593105863866925062) (lf 130857722298476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 68723839311917) (lf 16913375466) (lf 138551351017536)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 17114833147) (lf 9150621013826612281444)) (node (lf 1026919682362613922) (lf 14698569883) (lf 141304224751841) (lf 120955675049996))) (node (node (node (lf 1122437) (lf 108862657576996) (lf 1122437) (lf 1122437)) (lf 1098981675520925860) (lf 131407277777123) (lf 12483387450)) (node (node (lf 83418980840616371454885892) (lf 8707854098070271393852) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1135012671898681500) (lf 7449976913) (lf 7084306412609045069848)) (node (lf 51129237020685) (lf 5436465167) (lf 139105067180221) (lf 103363220307976)) (node (lf 22542605918217) (lf 1135030266232520860) (lf 3293453) (lf 103363622961166))) (node (node (node (lf 10134610055) (lf 9445804912619148918820) (lf 10134610055) (lf 10134610055)) (lf 3825541145) (lf 8121032807) (lf 85772107743256)) (node (node (lf 7822230220957885309060) (lf 129757136912476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8657575997) (lf 13577380159482652917808) (lf 783712100156801052)) (node (lf 2080563215) (lf 14698602707) (lf 141304358985967) (lf 140746616209416)) (node (lf 8560118005452542083208) (lf 1144036915530088606) (lf 3457327) (lf 8781650056275731136526))) (node (node (node (lf 106507) (lf 122059750096976) (lf 106507) (lf 106507)) (lf 137451705696443) (lf 1925227) (lf 95668786282536)) (node (lf 101715094446217) (lf 14228717700) (lf 16980549861) (lf 900825489865179176)) (node (lf 6509797401) (lf 122060220809366) (lf 8658083961) (lf 9445426597056309575692)) (node (lf 11142328850567662002214) (lf 123709958095056) (lf 3342667) (lf 8117414150532183326740)))) (node (node (node (node (lf 1335435) (lf 8707709964190497603610) (lf 1335435) (lf 1335435)) (lf 12886352046) (lf 15906709733) (lf 3408249)) (node (node (lf 95667109314694) (lf 8560181059691454447664) (lf 95667109314694) (lf 95667109314694)) (lf 95509714830349899919687708) (lf 8523735143) (lf 136354475212896)) (node (lf 6241361947) (lf 15638077641) (lf 17114816747) (lf 8559928836122088685576)) (node (lf 1026919682362613892) (lf 12839366271999406669852) (lf 1157564759124410592) (lf 130851279847436))) (node (node (node (lf 11074183301) (lf 130852890460196) (lf 11074183301) (lf 11074183301)) (lf 1396149973103722518) (lf 128108608413863) (lf 16644137080)) (node (node (lf 117108525670547) (lf 129755660517446) (lf 117108525670547) (lf 117108525670547)) (lf 12953575611) (lf 8657952849) (lf 783709901133545496)) (node (lf 103914386186381) (lf 6375989263) (lf 141304224653501) (lf 140746616209416)) (node (lf 57727649128457) (lf 105785658228184424664186958) (lf 3244303) (lf 127552879132686))) (node (node (node (lf 13356032135) (lf 127555160834096) (lf 13356032135) (lf 13356032135)) (lf 16711622837) (lf 7047258153) (lf 138548666662936)) (node (node (lf 10671562903) (lf 129757271130206) (lf 10671562903) (lf 10671562903)) (lf 106115557171377) (lf 2007251) (lf 109961632120860)) (node (lf 105014032031887) (lf 64327672045589) (lf 141304358756543) (lf 5682236762817187397644)) (node (lf 59926672416805) (lf 6510338141) (lf 3522871) (lf 6936669407425293664276))) (node (node (node (lf 1171595) (lf 1818718) (lf 1171595) (lf 1171595)) (lf 35738222026797) (lf 16846266603) (lf 138549740404776)) (node (lf 101165338624136) (lf 1630279) (lf 16443547829) (lf 9150611973642008690728)) (node (lf 1335331) (lf 6376104027) (lf 70927023611969) (lf 103363488743436)) (node (lf 131404458762415) (lf 15504023779) (lf 3342673) (lf 127553281785876))))))
set_option maxRecDepth 524288 in
private def p15141 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13941bb499588f626524f3c4e70872102a4f2c0ab06b5278e010819893c310ac4be49cf83ba06e44e7819e81af0c0c2f8890881a3035c00980d093bf2554313895293bb002447f49db882e10a4178881d07722766248832e93af189c04349d58926150c40e832e8a3b0b1c28e49d3939e25ea4e8c6270109273e3138954937700dc4dd49cd8a72139a4e5c53d092527262958492938f16bc04549c5808610ac17e422b883a08aa4d5c3411355270e1bf839e9383108424a45ef8bde16c404249bf8bda16a24dec41f092926ee18b805500e126e62ad83ce936f241404a45cb8b96170404a49b58a56123a4d9c43b061526c629084e6935f13f421749ad839a088a4d5c047123526a62b685a0882b060c20a430586da0c124d3c36309cd269602082fc885b106c21684e693470d741cf49a188660c0a4cfc0a9022526760138084933701041b382fc933308044974997862a253a4cac43b0959264e0238094882b105421b840a9323011c488492780b6028a329c0a9019d18a61e986258a460b2c13b438782b60e1c00380948c2710ec187460f80b602720e0c0270381183602789268beb01ec32945e58906184a1c3c07b070d0c16177830486070bbc181410380f6040a04cc0790131025603c809486030bbc180408580ee0212044c0770111022e03b808a8b8717942e144d98c5213622f0c6290bc1178e30785e2864f189419345dd8c4a1832193c5f5064d08fe2ee823e92130cf403c8908931f00dc17c494786b2251a2a8c0810aa104460408110822b020408a41178102045a051c07f0145044e0408112812301f4048409d80fe0272046c07d011926360218365131710b417e481d871a20724c4c1f90499261e209842309cd036e19282f8812f08042564053809a01e417785ab0b7a17bc0338069012a025c18080db057a06840e0405180a2014c12641c192a6019c12b81c0906b07ac41a498589ee152a297c3f306990e8629783a0833f01244a94197833e00540cb409f80fe0164101809e8daf1b7410a86d693070d4c1cd48f982ba093240ec38b09cd17ae47c846e8bbf08fc2f585de85cf0984173476f903a1dbc08f8790903b046c098881c930307943bf46278b5616c631385b092ff0794435497d80860be24bdc0270c350b6616c88b492af02044ab497987120ed24bbc5210ad1172601385c88ee7157410284ae823b04bc08e81330ee525d611280d292e70fb41a6497186a2139a30dc1bf1229136630d84d884cf037c133406f8c0a17ea036c06f000201b24b7c31f068d05f62da85cf02f918761b0896c8b8b18742e2496d865e25ae241848109cd028603f80a092d3066c118824c8a2f0e244ae851707a5259e2ad84ae92cb0b2428ec51d04ed258e027892e92c3149413b495f87e20d322dcc5e50b71184e2ab84ae8b9f184c2e746058c4e18124aec3890ab60fbc1e9495b810202a42a8495980fe013c04e495781520e540894955804e021a2e4c0850b5e16c431286270b9216ac081800700d1142628484e692a7009c03446538236253405286528b97184c2e5495188760c54187494f80820d9c17b494d80ee00b4094808484cf01cc038826701f51846307861085f7010c17d494b84ce03f24a4c32907a1251e0738376928b09a40ec45bb8b7618942d446238c4618fa2fbc5f7064d20b604387df868a17fe2dc85e50bfd1dd616482748ebf16cc03485ad8c3a16b2195c32b07a60f3c040807f058603ac0b34387870e056c08146538206240c2d7464986a20de22f8c5f10c3a16fa315c60d0c4a17e20b9c63102e618b22eac1a90891163e0c9849484571044273416d82da08aa2c6c2cf095915fe2c7858b0b1219222bcc5790afd07060e0823f0c5617522bcc5790b191936040807f02d201f43ba875f02b218c2156c2ad04b213ec11c46238c82160c31c4621810201fc1e581688b1b19342c686528bd317a430fc6230c4115e62bc857b0c91145e28b854a8bb3046c3ef416d8bb2187a0b4c169049205b22e6c1790b62189c2e64651905a046c3d145db87fe11222ecc6290bb1169e2d385db047d192e27f823a8b1f192c2c7865081df03bc1264943906621840f5877c841707b442c42098412091c10545c78c26171a2a8c38f022515362a884db0a992506071893f86a20dda49ec4f90a9d0bb60d68407088d03fe26d84e306d503e607f824501f10bae176824105d524ee134893989e6144249bc26703b124d603e80390119023e17282dd049900ee03e803b011d195601e82f88c3301f401e808e8aff1954328857f0c95175e30c85d69267038c07e41db8352112a0eac1d50486076a289c2690a2109ae1358512926309ac288492f80fe027a496c1b112570ffc22344f189e21432494c37709c615a2493c07f013a027c039807101d60b3413388fa924b01f4047480581e62012491c5b50c0f184c3034921805606f4034491f88f60cba2e9c60f0ba5247623d8494923707c44884919872a0cba47fc02f11fe021e03b8086922f06e448ac04900d1244e277850e922301e404b490f83a201ca2f6c6250bd918ae31585da921b0b04106490b839601ca484c04d012d241e2d789058c4a16ea481c6250b912406308860f0b6d23fe0c588fd8b66174630e85d091f706a412648f983621132380c45108be1c0247bc1a9088d071e0e781c70499) (q (ReplayFast.packedGroup 6 0xd12386c3330e1923f60238a0c904b0c4c1a5476f89e61432321c1730b511906032818b8012062a1d2c361074a25b231dc31f0c6d18e60f78a428c6f109c4be462d804e25ec3138a9e8c430bbc1bf8339064d179e25684b105a2120c1e5856881b7010406d45e1863e107c17c45c1806e0c5c17b4599867e02522c7c35106e9161e190834a8aeb013c4cc451583ba022a247c1590b81047608e876e8113123c480808888d713cc23542db8b32099448942b989de1432112c08104490abe1638278814b26dc4ce407d80fa02943c1418d91fa0632155c159104909c60138047143601a20c9c25b09fe064c11d42538632184a10bc4f5042d08e612f8238842f097c2884173867a27b2061c56909550296061862f014a0cb42c7827b055e0aac15286350c8218e431b8515057209c42f085e702e607940ee8217110620e43198193093105ce316825305b615d42c381730c86188431d458f90ca0cb431a81e703c207b441c885b110627042c788808c7f07bc110458f865a270424b84950b1e13ec0c982590a2218cc231863e8b1f0cb42c782229047046c09888228fc3046c09487e08243048440949f38a7e125a052c0a50187020403e881302361e0a052c0a5018618ba3b8c5ad00c9089616382748247054c0aa87c8814b01f43c18081014a204a059c547092d029611280f10fda00b4052812113ea02ca07bc1230ee101c6166807100e629fc13380f7034a0932498c4f3126117c62f889a0926b00bc4f94139827224d236ec33f0db92aa64b58a7882af0804282404b8096055c04a4a6394c6019a553c01b05da0c3a4fec02b13f911161ff8444937f26fc0354aa5801e249248ac049122a26fc4d04a7d867a29f24f6c04d120a17b44f68910874304cc1ef837f07412a8e097808a95430c8c4c74a8386260bd253ec5ed120a013453e809506da2a0a181c04906050d261f68348953f07940434a9d8842126a54dc31305ed2a66056835a89f313e41b54a978a7e126a54ac2df0392088a508c38907de2952491c9230111017602e8a1095270e1c2d74a91808e2742547c125070d00f601e82fc86030cec18042c5804200540694263858a098a546c7df01092a2e02d830c84c7098c1744a138492090407e483d801e284a387c02103351c361f183448e1700dc17e4709867a29f2382c33706891b760ad89928a93051c068442d875a13e42a44295885a0a4602182fc850f0a5414c828b0e1d09f614882810db209f436e428185220a041438704850707b41414707808e298c0344703912607b443442918db61c0c14887088527078410588608507079c41e40e181c21c34383827d0e150386070870905121c12070c28305261c0a06ec0e101ba008a481c54107750e1e4818905067e0e1a544c41110391b8607380228d931b8424486e28c3f1b2424486c48a4713b429146178c3e185a543c04700d1291602e830e8e2b00fc06646fb88ca176a03ac03f148a033a028c05100e91be637c845f08c61c5237cc6fb08ba1be24dbc047136e16ba542c16112b12a0e0a883d09247248c1cf4a81809a0c0a53fc0e901be01c2019c033124929f602683008c1b00dc18b860c8c57009c0238991012a254c03382bd01b208440d081c08bd300b409b80848a270124180446b88d6144a28dc1b1088d06ae01181ab0499146628c851b065d15ee007801b03390c7618e80550c25141602d892e89d713ac2bd85e90a090efe31583be94f711ec24b4a7987120cba528c04314a129de01781eb010d293e0988a4f14b129d6168856c94e711ec2494a399472267a538c329092929be1c783b494db015c04745e98bd20b6a4fcc3ef137100a601489f8934f0da44d34a6b82a209dc08b45ff94d217fc52c4a69804e299e098808494cb0e3c08a4a63936e16a2530c41f1335297e20f891c94bb0ecc52dc47f08fa0d941b084e694b30f9c1a24a578092274601389d094ab14f41d94a538856065a528c42b01b5293e2ff808480df01bc1d14a4d87fe0c3a525c33f02b20262524c47b095d291e1dc85190909255e0b08956948b029c1264a43836a08720b1c163013929064f78494947f0e4c1c88a30947b013419e809493e30c8c4f84a3b864a253a306c055061e1834186491b8682246a291c2510a050b2e29182cb0acd28e61648114946f0d441b54a3582b20f7c2e04a3387320e5c518c4170852139a517c049005226844df89f8945b02d450685c30c15099e13380709457054c4c94407835a101c0c24a29862e253a513c0eb06f5289627b842e931302744c4892e9447080c102824c9443058c0b2824c93130b344c449c386b20de205ac3df1385001e00380b4943f04f4054811492c30cbc4b08114943b0e241d94a1b8b5616c44ce4a1981560dc41ad4a17848205aa4e8c12913a227e250ac05700b209324d0c33b134123e60af88f88b9727bc1974103870a054c2e581029427006c0cd45c1941a05e42e785c08ca704f43294a1180be0932506c33f1419283e07c8656941b056404a4a0b809a0cf40a9811b141302544838084940f11ec502c0811231280e0798656940310ac48e49ff8856266a4fec1bd122927ee023806693f303cc03349f7860617c404a49f5810a171e2e385b493e7077404349f1883e263a4f7c47f08fa139a4f6c30303de10c425649eb903a139c23f832e93d3) (ReplayFast.packedGroup 6 0x2c86279850e8cef19e410a86768f830c5c3e04b1f80b60c3a58ec33713212c560e68421032d29e623d8a789613107c18a82f88d23107c249468f820e053231cc68f0d220a2434b4175804e05d20b8c337004e05bc31c834502e2267231cc027066e18e257fc31516052aee2d885fb0e1925b6100896c951b00b454649b580b601fc5458aa7157509ce20689b50765043605482730219169602d8a428abf16942d1850b0abe093231bc3150c6d2a262028446948f0ddc075860e9483091453f4a3b86c60da45204145809e051439c49bd93de26f2222c41d15110cee027873c83b7076c22282ed0331051657f8b09067621d43c185ff0976051451d88d4828b0cec43a87830bfe2c240a2841f133621f20a2c33b10ea1e0c2ff8b1510ea1e0c58483671336109c2098423028a12745234145804e2c740a285fb0b622674043812f03d622ca0a2c33b00fe12dc1a288b307b2207409783b3133a14642d7814509cd2c7625b884e94770bfc0278a3a9637051c4a789db13352c6621580da948f01fc0a383671336104c211881d148e0cba143c1cd084e0a1a58bc94f1336109c1924b15896e223257fc925161105160558afe807300e40a24b098c322c22552caa514852c4e0b080a296230e540b083d0961f0bfc5284b0d896e1d4a555c53d15552c265848af4961714f424d4b098f06295c3f64b07903a0fbc1d985a306c215642734af5809e1ce21ddcaf507752c1613781169607107c17a4b01883e2ab2559cab301452bfe1ad85ed06da2a8a4dfc39502c2044a48ac02b1229249601c8924922b06f448a413f827e02424d0c049037a26fc4d04afd880212124f4c4bb117915d64f78aea809f013c2ba4871896e21c2475c2ed030a27a418840718802121426d842e809f01c402784bb10e9013e027888080e300dc1908070831b138c2a540e381c60dea027c04f121d04d609a8229031a022a2bac575110920ee25f88ea835f06bc41d4afb83ce20e22aac5550d41037e06f816a90af12ec266885695f313942234223822e044c151822295ef152c41ac4dd09090a0e41a828295eb0e3c0a447c5826204bc3e248b7917e282c414481f823604bc40f4869808e00a2141c28310d5070e0e481c304991fa60978131116d06be0f38868835706ac0d7824c8fcb1fa40f387e48e6f1cdc0f38728956b07342108ab5153917ae10d824315e90b6e24d8495123a088c10e847d05b617aa56cc3ed15b12bd6120820c95e7126c2a28a4095e30ca41dc47d7866a1f5a1d1c52d07452bbe19f8a6292f30fb44bc40d5854e03520bbc34502e305c40bb8a628c7316bc2d989050b5a18e2576c53109cd2bae2a384988c732a1c31c899095d3011c54383370c7224424b4c159147907ee0fd8968933f04ec4cf434f87e20d3a573c2e304452ae60a88a3c92d307fc12644a1921212844fa4965807e006c02b896892b7256c50f89651571242e4e887ec82eb021c2d885fb0b5e241419b890b132605d43824ae5898622020b7c3370bf617e42fe85b1120a16b44ce899302de27ea571c2e3043d2b86259883a95bf12dc43a4add8966239a494c43b13662914255846712512b6e0f5883880bb01741b9831094c7011c5314ad9871229f2485c9550c4e27ea3e0c055121507061a080470b5e16cc48285ad012a24440e080668c2724142d6862a80bf10ec02f8a4512c6071a27dc4b71109109621284fb032d11ce25b87c080bf10ec3098473148a017c285824d12c707fc2ae84b08383036415e81f3038118fe0da863e92b30e3c0a183b689ff08cc27f4071809e258c0388958957304f455c4a1d87da287256bc1dd03ca213a481c14712052b360538acc95ab06fc48a4ad38306008a568c1b108952aa612c824c906707ac41940d18462034229dc53b15512b3e1f388a0959b02a40b54933928e0354067825d12652b2e0c1840a8a5315842944ac9958221d2563c4c111d105160a2808c958b091c0b5410d82760452072c0e502192b0e0a383b49583216c55fc4cb11052af616382068a9308cc2a44abb928e008a320c385157502de2e985ad0c81003600680b69577047c1cf4ab9871e0ee227fc0a902761c52164c39509fd0436164810d02d5287e1c78a1e82f70fa416b817a956f07f405082c3043d1f8e094811b02621f8a55ac197055a088a4f1c01313c5176609781290bb1058e02b81629567006408b4ab18652125a557c24b00b22622436c1fd014120fe41f81e710d92ab62a3849a816b04c405a4aab89260ca41d94aa38676144a4b3c47b12cd2a0602489a091130f9c1f1888894ff02740ae89889487058404e48fb815204ec01f823301a913fe0548116846f13fc11b40e9840211ec04b8999095e087410f80a101d20b4413088fa94370ac408282b689d7087410f826103ad0a1e119819684ab09542754103823e040a140c287050123de0138aa2852709ec149420b83ca082a41ac1ed1069102620488f693eb0cf454046af81c6192220ac4810829160e35686990b061aba4f6c54712f50f061bf83c086370c6c1a548f78a4a1212252c4a5078516360ea826c88cf163425543ff87fe119c47b42fb884e0bea4adc13d12b5270618b898e936f0c844c7497b871e050c1dc496d88f612b2485c0351215243e01b8323121d02ee05d8022874f0e9c1974913838e088a480c33307b6))) (q (ReplayFast.packedGroup 6 0x282a0d6c1ad0366008a2b4c9770ee215a237ac16b0de91d7e013875f011501a60138068894304c425049b391be05643e648cd8ea620fe07988008b230f8c46642638b22098a3c5c83f0f15107642688510866211a09ac24504960762018c03102690c86190841c91a30e24468496586422782029c02700a5070601381c0864f0cf4193413583ce04d24a6c05912c90176122805c82f704cc0bd47f7804e25542d880528943056450442e9920a17b4250422185d208820cfc19f11ed16ee0df85ba8f2701fc373c3930dcd1e4642681eb03d21e4a141c2830f051df6040838f123d063626f818c8ed3011c504476589a21334455412d825a04bc099812b0ed106c60d885db095513b621984ec8ac7096417c44058892112c2028563095d1c1e383894c84bb0c544d9419584ba0652096c7f7025a1e4219dc8a706761f32160c2c30582028237aca15014506c625581b1095d1b662158494825b04b4099876487d300bc0f38086874711ec255428987d20e8a0f1c6f50526078c3be41df85121b620e2c1c503bd278601b82f6903704bc40d46d5825e21922a2c38d0a320ee20cec5370a8a271421583630daa06724ebc5c106c20d944e08055062e0e3452684e6937313c43b782fc9357296c348440b87160e344c382f506ca102a004c1dd0011102e194881d0872102c00d830e9303010c20ac98d084e105417e861d903a1872082c241048a04140b549618562038444c45c78a8e171a4a8c04106ce035212cca3f123d094612c8261033505b6128816c9293091c12081d882270e54089494783860882380c1eb0e0101ce01b80728feb03cc3fa494394b6272a48dc391065d1f8e18989e08f2f201c0b545bb808e2a1c2dd891a8e2f11ec0594701805e275c4fe46f383d625521d2c36507491bc60b582d10962190e2578405089101a6024864300d11b8618f82f889eb010417e89610c2d0996132859d164108e627a823884bf13d412f823a81db03b437046e9839a065a369c2070141189e0138ad4833f189c0cf46d1809a26aa346c6e90cf91a064a8800f062a26cc24182f705f20d444c345a7857a03642d346178852185a328c1c50f0515c62b886808b8f2bc405945038ae21a3207bc7e301ed07960f2885c81f700d407d41df83be250a05cc02d0171116e1968022838b2b5c4a140fb838a140a064c25d019203ea08fc651023e209a07bc76701ee1e5a05cc1370bd2171c05c41a3865a068a0d3c45b034e1bca22dc45b0da2114c369445b88b6118437846f59132260445946ed8cda19c423086628dab060c27345038302066222ac4590d51069e37a84550da9031e37687010a061c5a05dc0c70175068e0d381a291f329f42d4416f804e05ba254c32907ae252425482cf07e2159a373c483065d182e373860a8f670fc44b7471182b22bba383c90714191bfe19e8709064e0db419489b881af013419e80d689df143427884ef092505f6534813102f9068e0d180228a73147c2b2441d86261d22208c07f123d100e18f834a855714f4348406f87ce01bc52c418f8c1e027402b837a8247048c15587b2831306244f78539083a126a0c4c495092e10742088aec800b063c0028188830b100c0c2439b89ca13841cd46fd8b3a0fe2281c4590dfd0a5e14b85028ddb118c374c45708ba1bf2184c94700460c24076837a8dcb09d413b80a907321722314c15b0e0d185e51f85ca8bdf28fc538454b872a0b244cf86288a4706f413844ed804e17bc4fa44d7895e12ac0d8844889230e244cd836711a2287419784f70a3212442a5446580822c2206fca1301bd0a7653e832902e50a6e10280a285332c8c0938a928407080c47c42978c2e135a147c25b04990a36232892a85170a2c142829b05321bb2145c28b0dca0a74388428b851a0a2c374416d89da05b4291427f84fe0a5c14787108eff0a0c3bf4a198486092c07e49178056245a435c1b9037e21323fbc13102521fda149c29310d521660ee88589067079441949c3815228e24b0c3911431039e07389c280a70cf402945c98102258203dc07b0b911dc628f832e801306e4013893511fe16cc0048770934300ac4d04ac386c6261a193c04d0ab6035e25784ab03de10c406b400b867e01e4482832700162832435c20b10d529b601581b900d129162208b2680bf0c5402f4a379332027c5364a3592a2003c584442f89ca10ba49fc4e509ba0daa3bcc4f10ede2692389c3670d0f010454d4583863e253a185c30b148a24fa244c68b09121a1a0efc1df0ef115ce40382068577160c2bb857d0ae61c4a12ac2bb04a928b60968a34876b0e3c09e83b492f7129c0d88a88800302d40988a2d0c160004373c5b914cd04361cc810c8b9b270418b8055149a1b9a0a0c1290b9a253206ac0d512f502460a08090943f0d4418649af81020cba4d5c90512350ffe52d832e80e7015418783ff00e523461f68ac28dd70c841a441c18b5e24144d581c08dcf27044d785c08117009c04540d5828e02a406a8a1e850313cc51b427d84fa0a0437586e504fe1b9a375c28f050a1baa42cc1e710b1067601f823303390f761ee88db07b623421eec3dd07c2232a593c47d0815201e49782cd01391dae3b587a30252201a3b5c12d02621daa1e2c3c5065d2c9629e8a7a9647049c0424359866217fa057c35901ce02ba2ccc0470b31) (q (ReplayFast.packedGroup 6 0x1cfc239419988e612743fd802905fe12ec2b9804f01f61ffc01680850b5e0ba43e540fb809e072c01a8421162a2a740cc80fb084a0ab40c1821b089a0834237824104722a5c287457393e211cc25d8a148ab31304239c473110600a40e5803514020bfc4f881db14a610ac10b80c711c911ce23988828a6704344d388fa8a270d5c4c6842b0ae911ce2398445115106764e2836906c627bc215819c88e727c422284d111c911862b9892e888b11ec36c802888470484546441586ce25444ad43eb81020e3c19743d580fe105206bc56101ad0ede487801b12190d5e1b089c486770edc528432388661a3435184610d510c16009870e83a311fc51f417188fa2b2a018c35706e900a63fd883900520cc40178a4e805321f40b8802903a200c423d80b3066200bc43281e7105a133444382ab801a28e2139cab114ba125a0e8c7c3005105c601484c3110501460f3805080df04c4037405188f62c9405988b480531fec41c888100a2074401481710e7200a40268171005e282c1558331026228240a8815914ce16bc482890903de09cc4f8888284e700bc53385af0bda0cc425b84c7060a1c943a787550eae0e541394305805e299c2d785ed110a221c2f2887e855700bc0b882ab02e2013419880870e9a16bc4f889050bda235c4848a3d12d2131c0f7815111a6236c2f2888e855707ac39d89f1111909ce2ad830509610746028802903a20d6443e41d195ea1eea028c881005201440f581d102e2220c58089f10e6d074602881eb03a2297c44141d1805201440f581d10686225c2394051805201440e88171055507460e8844513c2298438d8a570f5d07461a18a6113e2270c52b89f880a300bc04385af120a09cc0b88969147a054402881d10e9e1d4c4ae84c70ead074648481ef006e0c8c4c782f708460d844c3896b03a2158425741d192d221fa028c02f010e16bc4828a3d02a225a40b882ff00a22c343aa40518e5201440e882dd907623a20e8c4c7096e23b2028c323131e00dc17b8361130e104c21181d107de14cc2ac8b0707aa0b9416e86af00a109ce01780870b5e17b4198827310ba0cec39c83030a2620b4218836d07d6184410084b1110e156c43f46118f9214443e7433b805e1c2a139c02f010e16c42fd85b70c220cc41a1870d0676270c52b882d07b21ca41c4847300fe05144748803065e0d9c4cd847704e511ce23987cc8e53237c25b88e08677083c031804f08e60cea385cabb010d18763ed84bf0fb10aae4f88738823f079c3db40298c320aac3c682ab023e22a4155884100520aac0178331159e0d142fd85b114ce2282014c2ab1082187415588a5096e229c20f8a610e1600bc04385b30b5a00a43a0470b83ce2ab444c461d855622944f884b7114d14c629885a08557130408f8884853b14041b5411f90b61fec14e82ab023e1ca430e8a4d08f610441c6838b14621c2c395c3ab092516462c888dc8c3b00dc191861c8e53273c39c461d80fe0bdc30e82f8823f0aac4e786190e7224d42d885fb0b6a181c39788d50996238c48088dd07ce047a155c2ab1099187621184130c390aae2658a5f109d0a763dd8881053a27c4560429d8ff60a741558a5f10c10aae15581eb02ea1d02155c72b10661fda14ec7fb053a132c15589cf14be1cf2155c4d3109e214c23d82aa853b1cc445287310ff60a7442189f1114e0134198884114ee16bc48285ed122228f40f78151114621542f2c55b0bca12c4394830588620c141eb4855898e22aa421c7310ff60a744f88841114e29dc2d7890512d11cce46e896711cd1cc6440829d0e5f27c455f47298722261c550429d90aa1d0442a873b115a215442187291202134c397802f03ba0a743a7472f8e621ccc39747298bf616c449a8728915b256442ac7fb10860d6442a88af14be22b242ac9cf10aa297c42649598c321c62421c73906621fec2ff8175099607ac42144158b3e10541924691875a1a42084c10900451f0e268885a8baf13443e141f78bae07da39ac4d10e69217602787ba8e672564399473f89822172068c4d30e7d01d60688074949b132c4714a3f87260cba449ca5111251d9e0798766947311ec4e54a15898222924fcc803028a1eba48bc41f161500a6024891700521fc216cc2d911560b5c44c49e193e21f2a4e1c755028a1c6a479c3eb07c623ca4d1c0a913861722388c0f30e21225e0a28896911f12dc44747fb8c321e0a1bec0f30ff5047e208837d00fe27c412c8a070e16047c4d1428982660a2221bc437164d26b642d89778982221216cc2d505b125c626088d889330df419743b7806e072c4e2842b06c2296c24c8535076d14de29b8a7a853b0cc4043882d0b5e0f6414e490d83a200dc2138198833b067424c421d8396013c21089ad043a03ec48644458822111453841ad835a11224acc47b064d167e4c6807f05f20bdc20d861c81b7036c55a4511871227e216dc42b0935036e21580db039a0b6a1dbc199032e060c28084e684b702a402080228477140412d823a806312ec442400d87b214f41f1800d142213f420b841f06c22c1c27382e50ab214442cf400d881a14f421584170852212c40e802f07660edc1ae836714b604643fe80b3010a22c42d982290062171400645f588fa0cba153c4fd12e106ce1c285f48207299415389588007013419e81030006) (ReplayFast.packedGroup 6 0x1dda02ec3bd0efa28e42148417103a247c0b4864d02aa18c2028c01700aa055c03d878f164a134c3d5401f803e005c02a8787037a1d8419b804700562a1c2d48905122207bc1058784803f005c02a807f14f21e6200bca5f002e01540c1801f00560ccc38b81e507c620b200fc01700aa00cc0c1801f03aa014402e81bd0c6629e4268889c80bb227c09387c680a3060c03f8a79113a1344463401f802e00ac02a81830e2e07944aa85b30b5a007c10681bd150e1ee200fc07f14f2028a00bc0550066005c02e801f146a0754028807b964a1d92028c77d00a2025448f405187160e3423d805107160e34199802b12aa28c441685af14720f8448287db0dba20ba00fca3500aa005c019847b03aa01ec0de8633065e0e341c58051003d01ee03d80958c6606e442f407b94f2237202ec05d00a9007e0de801e80bb10441c5838d14622472028c85914622baa00fc21d081a28e43b2401782ae005c51a8717093a007c0de805d008e01444ef405d837a047c10e84cd081a28e43e7401f8666083c0158487035e255441685af0b660f8448285ad09aa18543e58b1d150e27ec2cc81bb036e169a00bc15700f607ec206807b14f2005c00f805d0e2e02540de821d00a31334028421d93ba277a105c1fb14f2007423d8a49095a1584220842901a107ee53c801f003a11ec24985430a6a2914068c38909ce0dc41b0835a80bb265421d81ff074601741888561038e07ec1b8822b08de10dc2844095871229e423d81af12aa16bc2d889050bf61f2c19b80470e0a2c7404a83d903de05444b384ad07a213bc183864f0b12225203dc71711620fa42d985ad005601ec0de8a870f7901ee1f485af120a01ec58e81ef132a224203dca350fa9015641c887d00aa00cc39c405580f61e0c02a80d10bae05be19b85fe81a301540de844f0f0600bc105803308f6034454385a9120a2c740f784ad088613aa068c07b0f75015606880550f05049e0dc81dd008e277a068c07b0f06082c06883e5146a11ec01787cb066e1ccc0f789910b7a16c404381af13e62252068c20b00f61e0c51a87bf02de1c1203dc20b006601ec10e812706fe0f6c06880330ea1087603d83330bfe1e0a068c33300b610ec1d183110aa60db41df834480f7082c019821d00f6055c3a7875108760e8c2ad80d10e8101ee1058783043a055c43f805b0c1e01ec21d83a3079a0c4203dc60f02a2016c521885f102a06e403d412782ae1cd203dc127070a01ea10ec20b02ae1f0a10dc0330e31084e02384a084231e5c04e403384161834019420d830622f202ac02f0666293a019c03300a9072e1e181ef0aa6292202ac20d0f060844105877d14f228a402a85d9039508463c1820b041a1df40b48a2900aa275c2ec8149123e048c323420d80aa082c106847b006e0c5c502811d029a18bc2b1420d841a082a02ac20b00aa17044e08317082e0c3429b82a6841b01542e08317061a25044dd41e5906e07943c0420b830621ba0fbc127101d07960f3886283b7060c3c041cb829218ba051c2011492104403f847b039628e4249856907560b4417e800f01450736076837a8397080423d896d00fe096405e80350bb6092c12186f48333269c17e4183805221d20bbc1d50ce9040e2b0855707f1036e1cd832e817b0204519832e817706f4422407588c61152037c183007e01fc4a68ad3033602ec05e80c100e9019e33d845d0cf9014e2ad83f107a500d612385db08cd00a617f8343005200d43fd806f01b6019c0e58053162e25540ed819903ca0a1c0f6886680cf1fec03780db099600a40c3833102ee066422784270396014c3fb899d00ce07b408c8345096e131c245848d07b218f40fb81cd0dd221944f18103130204843f741f79156082c2a086a68397036c25b8885005206640bb87bb00fe26020cccae501b505de0ed887c828b10ac51d89c481b70cc403787fb01b6014c4ce802700ce05da06dc03500520d0c17f8145162e06640a281db006a00a41a182ff13fe2c6422280db005227fc0ed8970828b01bc3fd8a57028906660ed88d6828b06640fb820d068620343f981450f61066601481cb03ee00d41a182ff033200a40ed80350686036e17f80db1141072e106806f0ff6084452b81ca83ef08340fb8ac70052109c0ed89c50982134c46c894311d9084601a8211005108360ed806f006a1fec014834305fe111452b820c84230d0c587420d808620241ea87b083ef134401a802906860bfc44941db8ff60d6403741cb901a12ec40541a1934e279206cc08101b106664c68a5106ae26f206cc0a9008608cc2998ad3083615ea029c7fb009200a40c383310b5e16cc2d889050bda16b4484830312a6084c22c805280cf1fec4aa8027009200a40c383310bf217f448285ad121228f44a980670422068406c82bd0c56095c11f84bb03ed01be39c8035806a00a41db806e806b2204261803481f70fdc335406f90b6132c01ac883006a01bc4ff802880df00a42b98473093a08740148573039600d42398a530856271411a835d06c61fec19884bb111601bc4f789c8806b0bfc0148473093a066407d803506860cea0ccc03508e6156401489c5085612fc52d89cb115504de52d8494806b11cc24e8029006a1fec17f8199026e072c07d81db14a610ac10b81290052072c19187fe826f06643fd87ed026e)))) (q (q (ReplayFast.packedGroup 6 0x12ec47441758bfa16b42fc8905004e2ba200ac015026e09fc0ef81e303f6073c0f3817483c7187425d84cd0fb9077e29e800d092e2ac452d83b903b704643ef899c839f215c42641c98f3a005417f879e83671f4c25d87d083271e9425d87a282fb064c2f5864a801b0f6400689cb14b62aaa00acb0915fe107c0be801506ca0d8429a81e282fb26ac57f416f87c6237a08ec3670769044627b89a480f7216c03d873881f7119402d8145060903060a981b280f718640b7817d04b2030403d40db8a4a0ab2060c34315be0f9c1a1825902fa030407d80f9093a0e7402d85050c1e290c0fc80f7029619ac32b83fd079220fc54b80db151503ee1a18adf04b205f4060807f110617bc11840c1896e030206dc28d062103061a1825902fa0e741fb888900b601fc24e860f018203e432e883f05a203ec06d821081f70e741a1888907ee016c53f82df0d26183c0ae850503f2201c13d849d05a203ec5458311051a146c54b84dd127e15ac286869b0d42095434f40fb873a22241a183f7093a0ddc27184e50ada146c08840c180b6201c307807f00822b3401180fb042203ac06040fb8276057407d41118d42127c34e407b896e01ea07dc05b12ae076c0e480c195160c4418a82ec817b10a405e407b873a01ec060860f02a2044407d879d100206cc41440fb862a2a2c0758b1f087e2bfc07d8351039e28841bb411189761ffc3cd83e701e6050206dc24b01d60c442238a8901b503ee18a8aff083e0a0423a40c1873a04b40a783430c1e058407d405584ee149402a407b80b601fc1ce80410222053408e81df062a2c2458f88b3087e086430787751442092401182f7018209f403d82e50a99092631b840684330d0c44483f70ddd077e1ce8111023a053424e82190c1e1dd412481df066a17fc3c441df80fe016c0208023073a04740a684f50182077c432424980b60bb418883c907ce19aa118c1d109ea17d44d34219873a04740a6834301f7222407d41c9808224cc1b183768223010424e81c9023204445848133116504464ab80a900b6076c02082ed062224cc1b183770492057437281108393016c0ed81c9062a2c7c545840705f60d8c5218a4106ed072602d8a4300b6076c19a80a9073a22241a285fb0b62267410c805b093a0cd41ce888914fe076c176831101520914120823103920ddc52984e3072e29ac1694219893a0cd41ce8889068a17ec302805b00fe0c143c4818506ba0da41b1839f13de12620c2c041134a061410c8a1901a50c16122824311d50b4e1768311068a0db42fd85f90b6217744ce83c10f4d05f630c84b704b20b4c3c1839d02fa1f1425d87cb0f9a11940a780f914061eba0bec4b704b21e0c174888308ca05f43f642ff89761e6a169c4b705a60ba625d888085a7096444182d1862a2bfc584841f001e287c57942cd805227a205ec9ef017905be0b78884847f01044d282f7083e0c920b7c16f02ae09620fdc34303f622d202fc881047e017a15ec34304bb005c441423f862a097421d837306e21a0425584670ac2071c4c3847080bf0c5402f823e82df18643dd816f0f05002e1bf800a82fb0f9c079817d05a617a42d985ad0b5e24140168047163a18fc03242ad8a4e0cba002c40f00090aae18e85cc854f170c55c42a18666238213fc33304fd0a760f0897e815f0c3455380ae85372b2400b89ad10e90a1e01488b8850b00bc28a427f866e1f5a13ac0f30fe1096e19f8213804e084a12cc02910dd095e03680f30fd508fe3408928831f289c0c742398b2e019a11bc4df085d08d61bf813107be248a119c24b030908b607980088457153c49e898a844b060c1ff8afe80e7270403985c0843b25ec063421b8852124a10cc42b046d08361a08a2a841714e42b28521065d07ee43a84bf002e22120f1c9ef13cd077e3338669050a199209bc42b026e271202ac055135e09d208fc585023d076e040825a82e310640b841c5890e078a0ddc487038906de123840483070c54205407385e201ca0bdc1a50961055618280c10539049e34485030d15049611682b0823f086445540e181c216142c586aa81c31a542c08696812b02542c5857d0d5902be057802281a319fc2b8867c8187057c14d40a38a6227342d040958d2a15dc34c406780ce118c22f86a4810f0b4416684ae80f70a2c37181df0db5017602e8638802f280400b405d85a609fc07040558a4e09da028c0f3008e28b200bc619002d00ce23d80bc802f005c43a401f8a5a05ec16b8151160a0a8200bc183002e211c02a847b164a29ec48e85430a6a014420b8a3100ba20741b0801d00220bdc1ad830708ce030a00bc0330306005c3a4801f002e086a02ec47b123e2754214881c80a31c5c03d401f946a015400b803300a20174043801f14f21c5c42c8634810f1c5c017877d10b2021c2d7873501290176028802f00aa005c019871700f61cdc02e87170efa021c2d787250e360e1c0928864812b1c7c3938a8f0e8d01ee23d8a79071207ec105801d044a10a420b80d10a6a14a202ec7170e3a1d6439b8337105a1334155875a80a301543be8017006601fc208815714f20e341c5801f066601442688a311472266c455872107c2108a028c745146228e4269875c803f1d0c2688758802f005c0ed8a3500a2007c02a801706661df40158787037a017426687630c52) (q (ReplayFast.packedGroup 6 0xe9c0d8400180022a4439c4001849604dc0588001005e00b4022804d064222ec3a48159006e099c339402f808e00b600082548017238c51788be80032a4409b80010dd61ce2000c87d00160ef4000886f005a299c2d78905121207d40f985ed0682013403c82ef009616e418089f5094610d42fb838107060dbc300860309b2021c2ef400b800200b4017805114ce16bc45d85dd120a0d040054051917200be000804d005e1c1c469402f805a01341a084a110fd000601680a50172000419e804d005e236425088e0805f04a409b802d01ae161c146802f04fe02641398a5f0a462372000c0b9014a04dc0008587051a014401740b9814a02e446080d7117e22e450380c1104102e609b802d1416221406b858714ae03d2052c129026e00b40418173014a0e241f680b91416052412c875482930fb41c480d704b203d63a98a070e4902e605880f907121d2446080f301ae22fc48f8717140e052432240a582e604a410780b911921d2c19f8159014902e6107804d0e0e2382043c0f506be089c05c400191920004043821280170f7c1bf81590016129452541418282097606b825c852b209c5408820846312cc27688be83d302142d785ed15020c4c44d406988f601a202fc1bf00bd06e652d80b28317078447b402b837200ac2d685d1031629b204cc1e9109100be06b82810e5a1d3c3a6802f02b20264533420f8ff60a3406b825d0b0e083c23d871707d62194097823115f6022c2d7890511fa21fa118c72d0e9e1c9439b802f0461083e06b88df0ea6213c0238a0d0b7e16b4107892111c5083e06b8753008e09744b7858307b223341078800851b035c12dca01110508a6420874111361c0445241e99096096c39641cf9142226c001881681af035c3fd8173026e20e439c86f30b6616b4412840310de27f444041738b0e04da06bc13701ae18ec44084c510b5035e09b87fb0b0e07a443e873904b629a4023887f0b5e08a441281cf10de035c0b9422992161ce20f4c7fb026e161c24380930e72011c01381e910fe0d2418989d1031a1fb20f4c33f02b21c1c50487ed0236105440941a18eae0d3c0d08320800b08a40f481bd00090a1e019891c85031d4c46f825b11ad09fe026833d11be128446b427d867a01344fb4273804e1c42028c8bb00a222e204cc37f07be026212cc8f910d10956383887e84970c6c09b41b1892600d623d841f036200d42b440fd887603f2124c9a70d0d08ae1a989b0844b0c7c1a382250906040c25741a18ab60fc411541738bda05cc3848329034108c654789c684370cac2bc4099813216ba0c1c35302cd005e00b847b03061a444b74213867e1d2c10988c483970104189868705f20d8c05e400191920004462416789f2086c1b54099867e24142ee81cb0131042604084090211021e1ae896480f70d7434340298a2225740758167010e00a4196807a831b0e241f68367133604742c188d1143a13dc28b818d0a220f3c2b08984831b03ac0b38379005206320ccc48309020662115c3270dfe0ca42f982a707a50896020831f0dc22b0c17b40d78906035a0d0c48112d60db40d0421980821782104c2090ca21a0a107c129091d07fe021822a81fb0c4c07e41fb84862aba0fcc3971531079e1a3801683c70d3400b41338696005a00fc133003d077e021859e82ab0d540aa41db804e16ea0e7c4df09b60da414a41c988520da44d241b3804e298a0c9c4b30ea503f6187830b001e2a6a06ec0dd01f9061615d805d1169060e18f8b02801b003414b417d801a233a0bbc00d102105d6006887682df003443d4141801a21e209bc00d10e902be00688ca805307fc0db8962801b0d0c14d800d00521f0412c4029868600a400b800d05560962039c07f015e26d2014c02910de01cc00640af963e02bc4968b128243083c328886b02ed00360068abf001a0d0c00b897681f70e3c09e89a280f70fbc288895d0ab60dcc1b881670a7601ea055c08f122501ee16185a280bf06f4420400d90b6003439c402381e61f9a00ac0f30fd9003630c800d04b20af4261805e801b01ec0068287002a00a401182cd1181008e01488c1005212fc48b88c2802b00a4460802910e1003600a807b10fa13ec0a0816f0f06073c09b802301f60a84055800d11e503ee1a18335015612ec2c840ab868601fc07d80ab03be0fec0ed8a6e815701fc0908b1f05ea02ac495892704962b1207dc36506c2296c4f5832f082e1caa055cb1f125a0bd2011c05b00fe01041b3899b163610a420b89eb0156008c07d818482df05040b781ce82432714013882d068a17ec2d8899d023204844ed8aad0fc905be03f8389065e296c23e838900b601fc282860f12f60c441b883c913d6150c1d9414180fe0c540c18225163e2a2c1978439028201fc0c1832f062a2c7c21c843f151608941b984850a320b741f7808f0abd050624284e3148d005612c807b002a13ec43e888507120ba44418b0915fe00441ff401584b201ec00a87bb0f0621f443f84b7008e130c47289970e0e200a00ac01502ea0d0c0be879d039e265c0b7883f100226cc0a0417d8a2602cc556854704e611fc52d89ed0b8e051c1fd82e315c605f415782b082eb235c168827f11120d140d981750325005643e827f0392005445981cf089e18dc0b78027105a0d140f385f90bfa184c3da41cf91c6) (ReplayFast.packedGroup 6 0x40758403013a015c04c80ed87f20d3204cc00101d2013c04c81c315cd03ae00081fd02be0282073c40311010366215841f03a9025e45f88bd098a226a03ec097000101ae4c4800080d300040278a0e802300041ca809302c22c441eb801107e20b2c5594055852607143c44053800204dc03580d9040a2a140298a0700160e540b080930022039c4df811700d201f402a899f01f203ac32c865f023e196a075c73904ea2334264880480d700040b080a080d30aa428e400b826e03ac000807f02c2028410080ed00ae003c1ca801900d206ac55289bf022e016c022804f0e72024c06d895f00aa12a42b3813b05520a8c152836d06f2192407c84df00162714286826d057606d440280f5004e01ac2d485ed10e60c0452b880281eb1e543d5877b13421eb2075c0eb01db290c00040eb80020e540b0801900ae045c03481c70446022206cc5a5000101fe03f800081af020c031812081ab1b2c22b86cc81a70aec31185688183035407d40bb87e6240a028c39b00a2260a05cc1250ca102d626d88348167257c0fd8201069a02842f383cb0c8502be1a6882503f60d2c297807f04022664050800f074a179c37d82fc8157036c13c40a585b60eb44e2409983f614fc4f982e315ce2adc23f81d704d226a2049c07f065d022602a815f058e0282017c02f074d021e43580ba810324f4088854e80fb0afc151805480f704ac097876c802301fc19484a900220f5a01ac07f006a247203cc0bd05f901ce194834b05e21252034c16510d9014e1ca816100a50186189805b008601cc4be404b94ea15b416780a0808f118402b816b0da500fe4a482e6806f1464216402d8c1602d2014c2011332028451b805702be251a000c0010f75007e00c800f0199007602d88070c1e07ec18c8a8b01d602aa00bc50b08e9000630c800080230e4c3b8400b89ca121448d4003900223a4005875280031e0c09b80010fda0074409801102e600b400b8027008e000c1a08395015204c45348a090b6e16d40a885e30b9e181c2a5899f05920fc4432826f00aa221c509801f0a5a0a2416b8afb06ba0a7c01f8974803b00440808017004e000c0148b22802321f40b987390022000c00087ed043205143898078802300740b98753008e0044016817d07da000440080030e2604742c188bf1052238c2f8820c805f146457b401d826e00bc0018479002205cc016899b06ce103450e897911a214ac08c886503da0222008c13700021fb40b980030022209400e834b006e061c02580610ea2070453488d480c3000c0b981db0325012e3a088a1114a009c09881e8806f05cc01b8229114d00de001804b15c2213a00ec63b000612740418093041207c442d4011802e0044020831305f20074411802700060214014c5af120a0834409401d82e600b40138003068212740548395140a100424280290a4a268c08b811902a21da200bc1730e710046001849d002e0104370841302e600b43d9801d010224640148395004e268c24281190a3e0214483801080530434242401d804e000c41188b7010a16bc482820d096a20aa00bc0171046009c02380030682021450485af0bda054c14a401782e600b40018341072a005c432801d03da25542d789050bda12d44c9815115ba0fc41e8836d154612cc45e401d8006238c3f48230802f000c06c8078802305cc016808112320e54054804100060d0424e8093132626440a881ef0592044c1eb83d30812042407683f100c2090c12381a30441000e0b9802d0002024c0a0888501ae02640018753006e011c013801111ae20940988a69117e16bc19e8a0b120a28244c8882902a207bc04083950592267c11286e70c4a09dc0db84b080231c4c0c6400382e62214016814101320004049847b140e000c53c83ed0166005c014801d002201f44dc80690e4606841b3857f0436287413180d280d322145008173005a050423d80030166219457d812f06920c4c00b8047011616bc2d98ad90b5a22f44908846800721f40b98739110a0504001831303ce0f640b9802d140e00040138a670b6a181c3f6881300f61902001c86f110a05cc0168a0714be021c500881300061d3442481bd00d1026644280d7028205cc0168099114e281c4b98825039d026644280d7110602640b9802d02822214201813303c6281c18983ed00d206fc043c8bd104e000c46a4069910a05cc0168a0700d2021c45c409982e600b40a0888508061d040d084cf0ea1021e442827100d207da028c55709ad012e49a84bd0b5e1b4445e40379006035c400402d8e7200b402389550b5e2414506887e805b21fc0168037026e00bc02585830e26014447188bf08660262028c367068207b40f5886512a220e42a480f10366056c409404b806e00bc025804d110607b406c8864809b2b6c4414037805a00bc24e804d043211945308175047e00dc1b18081031205bc1ee83f504161552026c02d009a04dc43f849d010e0c4c028841d108e02660ac827c80a300b409b887f010e0c4c0284087805a00bc4a7804d009604dc0e5807990720146440891510dd01360a2802e8097009c43e8299102500de01380af053205da017c0010fd900b644280d7005a083c140402d850e020c0168823012605a4091847b04ba0d3433083f913e60532016c47b04ba024c1f5812302d220940f186310a5e))) (q (q (ReplayFast.packedGroup 6 0x19e37c888080a700040498353006a1dcc1ae83f3007a26dc1a58403013e2094028802f0732014c1b480a909ce01dc48e806700ad01de00281d5126e0a3c38a40578002001439c806f0ca2015c043867480cf00040028773013e0bcc1268369016215bc243807700f224c449b80c900de194403d854f04f6019c344816d0d0901ee00284870ca2122203cc005090e0334117808100aa187a03bc005090e03c4066822f01020154244405380020014028802f013e0d4c07c893f02ce13e41b584d7089214042798595095a288c13681d50af6014a03ac76b00e701ac038c275098a20fa035c07901a9014e0008005013a043c15a805d025a015436488b2806b0004002807f007a26dc029829105ea2a0c4d282fd063e003c0ea809f100e15a41fc80350ca2199403584dd090214341d383eb024e1f843d0406b89ae112457882b90089008600084810041017e270848309ad014e01e83f900fe0e92022c0c7110100de03f8036807b00044db873900a61e4c1a683ed07e200f4022831f0c761b8432a804101f203dc0a587ed00be29cc002865101e61aca02fc001085a13e41c88410808b1864000807f000a0d341f88053007a1dbc1f68793136e1ce402d804106c60da417c8313013e017c08c814d019602fc48e842d00d606d40ea894903b2098405580b912d6139c1e28ad305760114038406b80fe001448e83f100d6065c455896b078a1944093406b80fe001448e83f1032e25ac1e2865101ae049c035405f87e21dbc02f80671101017e002800102c6027c4a48937051e25ac00f8093078e027202dc00507e200f43b783ed136e03dc0a588810dda0754021897d0626016a01ec00507da26dc39c829105ea00f44d2831f029603dc0ea866300be2202031c063110101c63af806b8f56018e00288c31156274c3d0405b8ede186449f80f70296220402d80630baa01a6337867108a619b2031c07f034e05540d6405b800a220439c81d500be198a02bc8ef0f5208d4478404f800a06a423489448097001416a8063089e06fc025804f03aa1f8c07c80570ece196a02bc18b03c2067c2d985ad04ad013e03182d50dee0c4c07c86b70ece03cc0f0819f0ff1012e002803b03aa19e2016c00510b6189c316825b110900a642d8005826e00144428825080600b40144005904a21bc00288130002013c39c87fb0806009c08d80850b5e17b45408880805b00040ab80b2805300040fd80050402266405080570de100861cd8092803b091450b400b804e00b2002c1370096220c010852f10fa0004073800b009e1ce400e8783124a04fc01d886510fe0e8430485d30fda001441c401d8002039c0278739003a0124010800b14d216bc2d985ed0b5a2a04490805b11c200a4425405b800217b4027873900ee0ce4310830308ee2214218807c803b0084005802f00d201ac437800100b6094c18c801c80d7209445e406980d612cc034406b8002055c4374069904a2302026c04d0d76117c365404d88a2116435c401d800207ec5458b1f06ee007457c40218016008400080af01d900862018020805f000402b815d013900860008021013a0064007834d005e01342a883af05f900be000804b0042027400c802f069a002c1f583f8805f01fc1948401022e036c24240218002002c02580eb02a20574010802f009a0fac1a6806b0232050c1d88291027a000402780f909e20d341ec81fb151200ec2b58739038601c403480d100ea1c0c0564071900a239c03886bb08ae1af2038c45908c61b3a035c07f07d6012c2a28afd052100be017800b082a03b2034c739011e022c056404d801603b2017c001009e00840ae800b03f613ac04d80ed000201fc02781fb01f203ac005856b00961ce41f58091069a2a2403580b50a1a00bc0a182df0a8a1214272837706220254000804f01f21ce440280f5009a1962017c00100fe0fac05a850d00e20224017823d030a09840638069024e201430f88f480d31c0c3c8878880430004005834d07f20ebc010801914ca022400081fb02ba008404d80eb049a0b7c10f402180160d341fc83eb06960bcc025802101ca102422d402180020574075804b03f6002c1a683f900d60e3c1d7834b05e60bc44cd83ad104a112c3b7856b022a00840398001011a07ec03480d315520944093828b0efd01a6000804f0e7222d403d880500d101ce3b782df152a0aec159823b018e239a025c00101d60d341a58403001601cc0ae804b01320fe455682f113d9012e000834d001601cc02583f901f602440a8840307b203a40278825014a02f436a80a2817b00040058403104a0d3402583f9014a013c07d80e901221ce43b380f5015b1e6c25c879e81471ce4047808b0f1607940d78a2f0fc9023e39c85b50b9e00540bc407988a21174367404b800201fc297807301d6100c1a580e903f6209430c844b00f20bc4025808f03920d8c051868f0b95028e00080eb0a5e01e420180e903f62094225834b05e2012c0478a711345023e30c814f0b920ca40c1404b800214bc039815d001603a407581fb004202a40568b2706d603fc047824d0a0e012c051407980e6002c4128a2703f202f40098078817b01cc00580eb104a289c30c852f017a26940a78a710b9102f60fc80bc80e70004005809d0032003c0808089022e01cc51982fc820304040dc89ec8203) (ReplayFast.packedGroup 6 0x8b4400400b8012100c2c387390e260d9c005802f12f2234450881190035002e005800906ce161c39c8027000e004400b80f100da16ac2d8818b153e0064459884f0176254414284cf023620c200cc3670031005e005800906ce001c00b8019882e10a440e89e5003d005e004804106ce194c20185870e261ce400b8147019e0064053803e802f006c08d881a802300241b387130082100c2c38739000e10ac00880170ca6152400d811b025e207c316881880370a743af804900a1005e02084030b0e286400e8195008d0046003800906ce01042c3801b03220b1406080df0021002e00483670e260104003800b002e011407181910589005e004895f005d002e00387130042005c200800b06ce100c11b8a25143a0dd2010c3890061002e1b38713000e00e450e804c8013001c029842b00560c4c0128021001201043438363006e0ddc11980348013014c00580070856161c39c840d0011002e02a85870e72039c098802b000e014c002842b0106002c01180f90d62052c01984bd10a1002e003842b082e161c39c868704920d74027800b109501562c3873900560c4c010802500a6001c20681dd045a23fc0bf87ed00821a1c01a8363006d00ae20188810b0e1ce4013802b0c3616ac2d88a6710f900ae45c800700a610ac2c38739004e103453385b3108e0774015405391061314073400f801e0a12002c00501b10146002809680030184000404f80fe0742026c18f0001011e03f80dc808b01fc0e6403f8422000201ec00505b100ee0ef8000807301fc4ec403780fe185a01ac07f061100be03f8490804b2c7c00040219516000200fc07f13d500760028936802f01fc1974013800a0baa008c09d0001003e2db80b70b6500261be80091091001e2018029000a22041a6800f000e209401780430522007c4db80c7002607644a480250e72007400b897300220fc402d8021097a1e7a010c07f000a031c1308291104601a40a6819d006e02ac07080b900c5005e00289b7001e22040038825005e010c148801f018e04d439c894b00d6005403f8001000a26dc1a6800f1102001c412802f00860a4400f80c7026a252c00981d904c225244cd836907f2005c2d08519134e05c402384ff03fd005e2b6851f002d007e10b893b0041007601d800f91020004002834d007a0fc400789b703aa001c412802f018e085c2ce8597006a269449c82450486090400e8039027222640b580a1157a017200ec001000a0d3401e83f1136e07540038825005e031c10b800f006a01044d289311272090400f82430b2e16743698005020a007409d849b0506258200fc001003e0334566809c806b001439c80f9006900f6002800f136e07540038825005e1ce444080c704d61de401ac2750099003e0008005110226dc39c886b03aa001c412802f018e003c403892f040e090c49c89a501f20054026400f800200140038825005e031c1a6800f00b20bf449c82650482081c33b402f80022b442258059125d0096000864902c6163a010c001000a066c41e818108c1005e0008093159608aa009c00100b20694497400d837e2202003c34d0c3224740008005007a001c4cd83f900820be404f83130dc200344db80130b36165437e805f002e04ec170802103b2011200bc001000a0b0404f89a5007a01041ae86e1133626dc01f8055134e122402b40138002001401e800713360fe402082f9013e2694189835d0dc2003406589b7002e11ac2cb859312720664120809309ae0144085805700de06ec0098960802f01fc00389a506d2266c006803d002e14642a7813b0042269a00bc001000a26dc00380410dc2027c01e899b07f200344d280cb018a1684081855d134e06640108093005e041c126809d0af61632009c1210e71001e0008005001a26dc00383af07520ec414882f508220c7c0ea8052800f00044db80f9001a046401e83f9029e052c13d891d006a113c18f863b0dc203f417a8013001e00942c780c3000e11d423880170dfa165c12f843d143603ba003c00506ba0fe42b780f90e7206d411d804f000a19443c1808b0b66019c2e285ad0d821b1c032800702d9019e1be80f3046a1ff201ac005123a26dc07c8739006a07544be8291062611ac49f85d5110200140394035923a00f41fc89b7006a085c2cb819700a72204002865101f21ce4029861f010e1ad2029c00500e21ce201ac001001a052c01a893f00a60be4189809f008b1124022405385e6019a01ac00100fe003417e800f125e0274083832f043a2202006c001000a26dc39c803507e6003414882f5134a0bf418f80f9001e0754497809d123a194403c8665094e03dc096876b0126080c170810f04720ad2006c053001a01040cc400d800a014c23d803507e600f44db8075063e18ec328800d08ea1b7c37e825f0b2e0adc096400d800a0034027c04f04d2164c0bd81d2801b001423d8651089e03e42b7849d0e7211b4253843d03a6093c130807704ea1b1c00686c480ef03e403b86c3042a1afa03bc7390dae0df4098876680eb00040028035136e03e4029847b09020fcc01e873900ee0c4c04f844900f611ac03a806911010036274800c80f70fcc07c873900f2011410b819680f3001432886650ed6031c026859700f620fa03bc005136e0fcc4be865103aa1b7c096876b0df21bf412f8597056d)) (q (ReplayFast.packedGroup 2 0x8b4427803b0002000a007c417003d00162c3800b00121ce40418007081a0044215800513da00543f08839004e077400740058b0e001c00280f90e72005c009801900961fd200bc3f3002d006601e80130d6d005e52a853d0775004600584c50b0e001c206801100862a6c2c38739005a22fa008c739109e) (ReplayFast.packedGroup 1 0x4dc30c87830806161c39c8001001a00a2000c0290806220400480070016131400282f109fa0d8400785870e72100c003840d1002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15141 : (runProg 6 (evenMask 217) (s15141,get4 s15141 0) p15141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h86 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s15141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7275 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1184,(R u121 Z2519 121),Z3718⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1503,(R u101 Z2738 101),(R (R Z4798 u8 8) u72 72)⟩,⟨Z618,(R Z1787 u36 36),(R u121 Z2982 121),Z5409⟩,⟨(R u65 Z859 65),(R u37 Z2281 37),(R u56 Z3275 56),(R (R Z6962 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7363 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1252 u72 72) u120 120),Z2580,Z3860⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z7667 u44 44) u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1524,(R u56 Z2813 56),(R (R Z4888 u8 8) u72 72)⟩,⟨Z676,(R u98 Z1857 98),(R u121 Z3143 121),Z6752⟩,⟨(R u27 Z941 27),(R Z2353 u38 38),(R Z3312 u120 120),(R (R Z7021 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z7505 u44 44) u108 108),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u91 Z1379 91),Z2632,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z495,(R (R Z7780 u44 44) u108 108),Z495,Z495⟩,(R u91 Z1584 91),(R u56 Z2869 56),(R Z4953 u86 86)⟩,⟨Z706,(R u37 Z1974 37),Z3200,(R (R Z6822 u44 44) u108 108)⟩,⟨Z1011,Z2404,Z3386,(R (R Z7105 u21 21) u85 85)⟩⟩,⟨⟨⟨Z139,(R (R Z7575 u21 21) u85 85),Z139,Z139⟩,(R u91 Z1425 91),Z2662,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R Z7825 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1645,(R u121 Z2939 121),(R Z5096 u86 86)⟩,⟨Z765,(R u98 Z2148 98),Z3251,(R (R Z6888 u21 21) u85 85)⟩,⟨Z1109,Z2443,Z3591,(R (R Z7181 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z7280,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1197 u85 85),(R u121 Z2532 121),Z3747⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7618 u21 21) u85 85),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1507,(R u56 Z2764 56),(R (R (R Z4810 u8 8) u72 72) u86 86)⟩,⟨Z650,Z1811,Z3093,(R Z5443 u86 86)⟩,⟨Z905,(R u101 Z2304 101),(R u56 Z3281 56),(R (R Z6968 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7380 u44 44) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1324,(R u98 Z2584 98),Z3875⟩,⟨⟨(R u65 Z437 65),(R (R Z7671 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1536,Z2847,(R (R Z4895 u8 8) u72 72)⟩,⟨(R u16 Z682 16),(R u101 Z1901 101),Z3155,(R (R Z6793 u21 21) u85 85)⟩,⟨(R u91 Z971 91),Z2359,Z3351,Z7031⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7546 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1388 91),(R Z2644 u123 123),Z4526⟩,⟨⟨Z501,Z7789,Z501,Z501⟩,(R u91 Z1591 91),(R u56 Z2874 56),(R Z4964 u86 86)⟩,⟨(R Z718 u80 80),(R (R (R Z2059 u72 72) u102 102) u103 103),Z3205,(R (R Z6849 u44 44) u108 108)⟩,⟨Z1026,Z2415,Z3441,(R (R Z7153 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7584 u21 21) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1429 91),Z2682,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z7830 u44 44) u108 108),(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1655 u80 80),(R u57 Z2948 57),Z5125⟩,⟨(R Z772 u80 80),(R u98 Z2163 98),(R Z3260 u123 123),Z6911⟩,⟨Z1113,(R u16 Z2451 16),Z3616,(R (R Z7216 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7324 u21 21) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1202,Z2568,Z3816⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z7623 u21 21) u85 85),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,Z1512,Z2784,(R (R Z4838 u8 8) u72 72)⟩,⟨Z665,(R (R Z1817 u97 97) u103 103),(R (R Z3102 u108 108) u123 123),Z5596⟩,⟨Z918,(R u101 Z2313 101),Z3294,Z6986⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7396,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1347,Z2594,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z459,(R (R Z7713 u44 44) u108 108),Z459,Z459⟩,(R Z1548 u86 86),(R (R Z2857 u103 103) u120 120),Z4905⟩,⟨(R u16 Z686 16),(R u37 Z1959 37),Z3186,Z6803⟩,⟨(R u91 Z980 91),Z2371,Z3373,Z7050⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7550 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1398 27),(R u56 Z2648 56),Z4662⟩,⟨⟨Z508,(R (R Z7802 u44 44) u108 108),Z508,Z508⟩,(R u91 Z1598 91),(R u56 Z2878 56),Z5082⟩,⟨Z724,(R u121 Z2093 121),Z3210,(R (R Z6865 u44 44) u108 108)⟩,⟨Z1034,(R Z2430 u103 103),Z3491,Z7159⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7602 u21 21) u85 85),(R Z189 u72 72),(R Z189 u72 72)⟩,(R (R Z1469 u21 21) u25 25),(R Z2696 u120 120),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z565,Z7843,Z565,Z565⟩,(R u98 Z1752 98),(R u121 Z2974 121),Z5178⟩,⟨(R u16 Z781 16),Z2207,Z3265,(R (R Z6925 u44 44) u108 108)⟩,⟨Z1158,Z2469,Z3645,(R (R Z7231 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7344,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1216 56),Z2574,Z3830⟩,⟨⟨(R Z324 u8 8),(R (R Z7636 u44 44) u108 108),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1517,(R (R Z2804 u86 86) u102 102),(R (R Z4858 u8 8) u72 72)⟩,⟨Z671,Z1850,(R u121 Z3136 121),(R (R Z6724 u44 44) u108 108)⟩,⟨(R Z932 u86 86),(R u101 Z2322 101),Z3303,(R (R Z7017 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1356 u89 89),Z2623,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z485,(R (R Z7776 u44 44) u108 108),Z485,Z485⟩,(R u27 Z1554 27),(R u56 Z2864 56),Z4946⟩,⟨Z702,(R u37 Z1969 37),Z3195,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z1001,(R Z2380 u102 102),Z3380,(R (R Z7098 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7567 u21 21) u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1421 91),(R u56 Z2654 56),(R (R (R Z4736 u8 8) u72 72) u86 86)⟩,⟨⟨(R u27 Z518 27),(R (R Z7821 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u16 Z1626 16),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z5089 u86 86)⟩,⟨(R u16 Z733 16),(R u121 Z2106 121),Z3240,Z6874⟩,⟨Z1040,Z2435,Z3564,Z7168⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7610 u21 21) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R (R Z1499 u85 85) u89 89),(R u37 Z2703 37),(R (R Z4788 u8 8) u72 72)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u121 Z2978 121),(R Z5376 u36 36)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z2220 u108 108) u123 123),Z3270,(R (R Z6952 u44 44) u108 108)⟩,⟨Z1180,(R (R Z2484 u80 80) u108 108),Z3689,(R (R Z7258 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7276 u44 44) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1193,(R u121 Z2523 121),Z3724⟩,⟨⟨Z247,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z247,Z247⟩,Z1504,(R u101 Z2740 101),(R (R (R Z4799 u8 8) u72 72) u86 86)⟩,⟨Z640,(R Z1788 u36 36),(R Z3074 u59 59),(R Z5431 u86 86)⟩,⟨(R u65 Z866 65),(R u37 Z2284 37),Z3277,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z7377 u44 44) u108 108),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R (R (R Z1253 u72 72) u86 86) u120 120),(R u98 Z2581 98),Z3861⟩,⟨⟨(R Z352 u103 103),(R (R Z7668 u44 44) u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1529,Z2819,(R (R Z4889 u8 8) u72 72)⟩,⟨Z678,(R u98 Z1860 98),(R u121 Z3144 121),(R (R Z6757 u44 44) u108 108)⟩,⟨(R u91 Z964 91),(R Z2355 u38 38),(R Z3314 u120 120),Z7023⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7506,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1380 91),Z2639,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z497,(R (R Z7781 u44 44) u108 108),Z497,Z497⟩,(R u91 Z1585 91),(R u56 Z2871 56),(R Z4955 u86 86)⟩,⟨Z707,Z2011,Z3201,Z6824⟩,⟨Z1016,Z2406,Z3390,(R (R Z7111 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,(R (R Z7579 u21 21) u85 85),Z141,Z141⟩,(R u91 Z1426 91),(R u56 Z2665 56),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z7827 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1647,(R u121 Z2940 121),(R Z5100 u86 86)⟩,⟨Z768,(R u98 Z2152 98),Z3257,Z6900⟩,⟨Z1110,(R u16 Z2444 16),Z3603,Z7182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7287,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1198 u85 85),(R Z2537 u97 97),Z3749⟩,⟨⟨(R Z272 u38 38),(R (R Z7619 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1508,(R u56 Z2766 56),(R (R (R Z4811 u8 8) u72 72) u86 86)⟩,⟨Z654,(R (R Z1812 u97 97) u103 103),Z3096,(R Z5452 u86 86)⟩,⟨Z906,(R u101 Z2307 101),(R u56 Z3282 56),(R (R Z6969 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7382 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1330 u25 25),(R u98 Z2586 98),Z3881⟩,⟨⟨(R u65 Z441 65),(R (R Z7672 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1538,(R (R Z2853 u103 103) u120 120),(R (R Z4901 u8 8) u72 72)⟩,⟨(R u16 Z683 16),(R u101 Z1902 101),Z3158,Z6794⟩,⟨(R u91 Z973 91),Z2361,Z3352,Z7033⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7547 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1390 91),(R Z2645 u123 123),Z4542⟩,⟨⟨Z504,(R (R Z7797 u44 44) u108 108),Z504,Z504⟩,(R u91 Z1592 91),(R u56 Z2875 56),Z5042⟩,⟨(R Z719 u80 80),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z3206,Z6854⟩,⟨Z1027,Z2418,Z3446,(R (R Z7154 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z7585 u21 21) u85 85),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1430 91),Z2693,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7831 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1656 u80 80),(R u57 Z2949 57),Z5127⟩,⟨(R Z773 u80 80),(R Z2166 u108 108),(R Z3262 u123 123),Z6913⟩,⟨Z1114,(R u16 Z2455 16),Z3620,(R (R Z7218 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1208 56),(R u98 Z2570 98),Z3823⟩,⟨⟨Z300,(R (R Z7627 u21 21) u85 85),Z300,Z300⟩,Z1513,(R (R Z2800 u102 102) u120 120),(R (R Z4852 u8 8) u72 72)⟩,⟨Z666,(R u98 Z1845 98),(R (R Z3103 u108 108) u123 123),Z5750⟩,⟨Z924,(R u101 Z2316 101),Z3296,Z6988⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7489 u21 21) u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1350,Z2600,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z480,(R (R Z7715 u44 44) u108 108),Z480,Z480⟩,Z1549,(R u56 Z2860 56),(R Z4906 u86 86)⟩,⟨(R u16 Z687 16),(R u37 Z1960 37),Z3187,Z6805⟩,⟨(R u91 Z982 91),(R Z2376 u102 102),Z3375,(R (R Z7061 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7551 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1400 27),Z2649,Z4670⟩,⟨⟨Z509,(R (R Z7818 u44 44) u108 108),Z509,Z509⟩,Z1606,(R u56 Z2879 56),Z5083⟩,⟨(R u16 Z726 16),(R u121 Z2096 121),Z3211,(R (R Z6866 u44 44) u108 108)⟩,⟨Z1036,(R Z2432 u103 103),Z3495,Z7161⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7604 u21 21) u85 85),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1483,(R Z2698 u120 120),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R u16 Z576 16),Z7848,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u98 Z1753 98),(R u121 Z2975 121),Z5180⟩,⟨(R u16 Z783 16),Z2214,(R u56 Z3266 56),Z6926⟩,⟨Z1167,Z2475,Z3651,Z7235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7346 u44 44) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1249 u86 86) u120 120),(R u98 Z2577 98),Z3835⟩,⟨⟨Z343,(R (R Z7653 u44 44) u108 108),Z343,Z343⟩,Z1518,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z4869 u8 8) u72 72)⟩,⟨(R u16 Z673 16),Z1851,(R u121 Z3137 121),(R (R Z6741 u44 44) u108 108)⟩,⟨Z933,Z2325,Z3306,(R (R Z7018 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7497 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1357 u89 89),Z2626,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z488,(R (R Z7777 u44 44) u108 108),Z488,Z488⟩,(R u27 Z1560 27),(R u56 Z2865 56),Z4947⟩,⟨Z703,(R u37 Z1970 37),Z3196,(R (R Z6812 u21 21) u85 85)⟩,⟨Z1003,(R Z2381 u102 102),Z3382,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1422 91),Z2656,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),(R (R Z7822 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1628,(R u121 Z2931 121),(R Z5090 u86 86)⟩,⟨Z739,(R Z2112 u97 97),Z3245,Z6877⟩,⟨Z1041,Z2437,Z3572,Z7169⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7611 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1500,(R u101 Z2729 101),(R (R Z4793 u8 8) u72 72)⟩,⟨(R (R Z614 u80 80) u108 108),(R u98 (R Z1762 u97 97) 98),(R u121 Z2979 121),(R Z5379 u36 36)⟩,⟨(R u16 (R Z801 u8 8) 16),(R (R Z2221 u108 108) u123 123),Z3271,Z6958⟩,⟨Z1181,(R (R Z2486 u80 80) u108 108),Z3690,(R (R Z7272 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7277 u44 44) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1194,(R u121 Z2525 121),Z3743⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1505,(R Z2748 u85 85),(R (R (R Z4800 u8 8) u72 72) u86 86)⟩,⟨Z647,Z1791,(R (R Z3075 u44 44) u59 59),(R Z5432 u86 86)⟩,⟨(R (R Z878 u85 85) u89 89),(R u37 Z2285 37),(R u56 Z3279 56),(R (R Z6966 u21 21) u85 85)⟩⟩,⟨⟨⟨Z35,(R (R Z7378 u44 44) u108 108),Z35,Z35⟩,Z1307,Z2582,Z3866⟩,⟨⟨(R u1 Z411 1),(R (R Z7669 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1532,Z2821,(R (R Z4891 u8 8) u72 72)⟩,⟨Z679,(R Z1869 u108 108),(R u121 Z3149 121),(R (R Z6772 u44 44) u108 108)⟩,⟨(R u91 Z967 91),Z2356,(R Z3316 u120 120),Z7025⟩⟩,⟨⟨⟨Z88,Z7509,Z88,Z88⟩,(R u91 Z1381 91),(R Z2641 u123 123),Z4050⟩,⟨⟨Z498,Z7785,Z498,Z498⟩,(R u91 Z1586 91),(R u56 Z2872 56),(R Z4960 u86 86)⟩,⟨Z714,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3202,Z6825⟩,⟨Z1018,Z2411,Z3415,Z7122⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1427 91),Z2676,(R (R (R Z4753 u8 8) u72 72) u86 86)⟩,⟨⟨(R u91 Z550 91),(R (R Z7828 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1650,(R u121 Z2942 121),Z5115⟩,⟨Z770,(R u98 Z2160 98),(R Z3258 u123 123),Z6906⟩,⟨Z1111,Z2449,Z3613,(R (R Z7202 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7290,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1200 u85 85),Z2541,Z3750⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z7620 u21 21) u85 85),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1509,(R u56 Z2768 56),(R (R (R Z4812 u8 8) u72 72) u86 86)⟩,⟨Z656,(R (R Z1813 u97 97) u103 103),(R (R Z3099 u108 108) u123 123),(R Z5462 u86 86)⟩,⟨Z908,(R u101 Z2310 101),Z3283,(R (R Z6975 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7384,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1344,(R u98 Z2587 98),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),Z7674,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1539,(R (R Z2855 u103 103) u120 120),(R (R Z4902 u8 8) u72 72)⟩,⟨(R u16 Z684 16),(R u101 Z1903 101),Z3174,(R (R Z6799 u44 44) u108 108)⟩,⟨(R u91 Z977 91),Z2367,Z3353,Z7036⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7548 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2646 u123 123),Z4550⟩,⟨⟨Z506,(R (R Z7799 u44 44) u108 108),Z506,Z506⟩,(R u91 Z1596 91),(R u56 Z2876 56),Z5044⟩,⟨(R Z721 u80 80),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z3208,(R (R Z6863 u44 44) u108 108)⟩,⟨Z1028,Z2427,Z3470,(R (R Z7155 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z7586 u21 21) u85 85),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1446,(R Z2694 u120 120),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R (R Z7832 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1658 u80 80),(R u57 Z2950 57),Z5136⟩,⟨(R Z774 u80 80),Z2170,(R Z3263 u123 123),Z6916⟩,⟨Z1115,Z2463,Z3642,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7328 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 Z1210 56),Z2571,Z3826⟩,⟨⟨(R Z322 u8 8),(R (R Z7629 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1514,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z4856 u8 8) u72 72)⟩,⟨Z669,(R u98 Z1847 98),(R u57 Z3112 57),(R Z5776 u36 36)⟩,⟨(R Z930 u86 86),(R u101 Z2317 101),Z3300,Z7008⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7490 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1353,Z2606,(R (R (R Z3990 u8 8) u72 72) u86 86)⟩,⟨⟨Z481,(R (R Z7717 u44 44) u108 108),Z481,Z481⟩,(R Z1550 u86 86),(R u56 Z2861 56),(R Z4937 u86 86)⟩,⟨Z688,(R u37 Z1961 37),Z3192,(R (R Z6806 u21 21) u85 85)⟩,⟨Z989,(R Z2377 u102 102),Z3376,Z7092⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7554,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1401 27),Z2651,Z4726⟩,⟨⟨Z510,(R (R Z7819 u44 44) u108 108),Z510,Z510⟩,(R u16 Z1620 16),(R u56 Z2881 56),Z5085⟩,⟨(R u16 Z728 16),(R u121 Z2100 121),Z3219,(R (R Z6867 u44 44) u108 108)⟩,⟨Z1038,(R Z2433 u103 103),Z3508,Z7163⟩⟩,⟨⟨⟨Z191,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z191,Z191⟩,(R (R Z1494 u85 85) u89 89),(R Z2699 u120 120),(R (R (R Z4784 u8 8) u72 72) u86 86)⟩,⟨⟨(R u16 Z577 16),Z7850,(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z2976 121),Z5184⟩,⟨(R u16 Z784 16),(R (R Z2217 u108 108) u123 123),Z3268,Z6927⟩,⟨Z1168,(R Z2482 u108 108),Z3661,(R (R Z7241 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7347,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1250 u72 72) u86 86) u120 120),Z2578,Z3854⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z7655,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1520,Z2806,(R (R Z4884 u8 8) u72 72)⟩,⟨(R u16 Z674 16),Z1854,(R u121 Z3138 121),Z6743⟩,⟨(R Z934 u86 86),Z2329,Z3309,(R (R Z7019 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z7498 u21 21) u85 85),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R Z1358 u89 89),Z2627,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z491,(R (R Z7778 u44 44) u108 108),Z491,Z491⟩,(R u27 Z1570 27),(R u56 Z2866 56),Z4949⟩,⟨Z704,(R u37 Z1971 37),Z3198,(R (R Z6815 u21 21) u85 85)⟩,⟨Z1005,Z2382,Z3384,(R (R Z7102 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7572 u21 21) u85 85),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1423 91),(R u56 Z2658 56),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R Z7823 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1641,(R u121 Z2932 121),(R Z5091 u86 86)⟩,⟨Z761,Z2117,Z3246,Z6880⟩,⟨Z1107,Z2438,Z3577,Z7172⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1501,(R u101 Z2732 101),(R (R Z4796 u8 8) u72 72)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z2980 121),Z5403⟩,⟨(R u16 (R Z803 u8 8) 16),Z2276,(R u56 Z3273 56),(R (R Z6959 u21 21) u85 85)⟩,⟨Z1182,(R (R Z2487 u80 80) u108 108),Z3691,(R (R Z7273 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7279,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1196 u85 85),(R u121 Z2529 121),Z3746⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1506,Z2753,(R (R (R Z4807 u8 8) u72 72) u86 86)⟩,⟨Z648,Z1799,Z3091,(R Z5441 u86 86)⟩,⟨Z883,(R u37 Z2291 37),Z3280,(R (R Z6967 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7379 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1323,(R u98 Z2583 98),Z3868⟩,⟨⟨(R u65 Z434 65),(R (R Z7670 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,Z2845,(R (R Z4892 u8 8) u72 72)⟩,⟨Z680,(R (R u37 Z1888 37) u38 38),(R u121 Z3150 121),Z6775⟩,⟨(R u91 Z970 91),Z2358,Z3341,Z7028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7532 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1387 91),(R Z2642 u123 123),Z4122⟩,⟨⟨Z499,Z7787,Z499,Z499⟩,(R u91 Z1590 91),(R u56 Z2873 56),(R Z4963 u86 86)⟩,⟨Z716,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3204,Z6835⟩,⟨Z1022,Z2412,Z3417,Z7141⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7582 u21 21) u85 85),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1428 91),Z2677,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R (R Z7829 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1653 u80 80),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z5116⟩,⟨(R Z771 u80 80),(R u98 Z2161 98),(R Z3259 u123 123),(R (R Z6910 u44 44) u108 108)⟩,⟨Z1112,(R u16 Z2450 16),Z3615,(R (R Z7208 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7323 u21 21) u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1201,Z2554,Z3756⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z7621 u21 21) u85 85),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,Z1511,(R Z2778 u38 38),(R (R Z4827 u8 8) u72 72)⟩,⟨Z660,(R (R Z1814 u97 97) u103 103),(R (R Z3101 u108 108) u123 123),Z5587⟩,⟨Z909,(R u101 Z2311 101),(R u56 Z3284 56),Z6978⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7394,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1345,Z2589,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z455 u89 89),Z7675,(R Z455 u89 89),(R Z455 u89 89)⟩,Z1545,(R (R Z2856 u103 103) u120 120),(R (R Z4903 u8 8) u72 72)⟩,⟨(R u16 Z685 16),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z3178,Z6801⟩,⟨(R u91 Z979 91),Z2368,Z3372,(R (R Z7046 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7549 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1394,Z2647,(R Z4578 u36 36)⟩,⟨⟨Z507,(R (R Z7800 u44 44) u108 108),Z507,Z507⟩,(R u91 Z1597 91),(R u56 Z2877 56),Z5048⟩,⟨(R Z723 u80 80),(R (R (R Z2063 u72 72) u102 102) u120 120),Z3209,(R (R Z6864 u44 44) u108 108)⟩,⟨Z1033,(R Z2429 u103 103),Z3472,(R (R Z7157 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1447,(R Z2695 u120 120),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z560,Z7837,Z560,Z560⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2973 121),(R Z5150 u36 36)⟩,⟨(R u16 Z778 16),(R (R Z2193 u44 44) u59 59),Z3264,Z6921⟩,⟨Z1148,Z2464,Z3644,(R (R Z7225 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7336 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R u98 Z2573 98),Z3828⟩,⟨⟨(R Z323 u8 8),(R (R Z7630 u21 21) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1515,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z4857 u8 8) u72 72)⟩,⟨Z670,(R u98 Z1848 98),(R u121 Z3132 121),Z5854⟩,⟨(R Z931 u86 86),(R u101 Z2320 101),Z3302,(R (R Z7016 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z7492 u21 21) u85 85),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1355 u89 89),Z2621,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z484,Z7720,Z484,Z484⟩,(R Z1552 u86 86),(R u56 Z2862 56),Z4941⟩,⟨Z689,(R u37 Z1962 37),Z3193,(R (R Z6807 u21 21) u85 85)⟩,⟨Z992,(R Z2379 u102 102),Z3378,(R (R Z7096 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7566,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1402 27),(R u56 Z2652 56),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z511,(R (R Z7820 u44 44) u108 108),Z511,Z511⟩,(R u16 Z1622 16),(R u56 Z2884 56),(R Z5088 u86 86)⟩,⟨(R u16 Z729 16),(R u121 Z2102 121),Z3239,(R (R Z6868 u44 44) u108 108)⟩,⟨Z1039,(R Z2434 u103 103),Z3540,Z7165⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7607 u21 21) u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R Z1495 u85 85) u89 89),Z2700,(R (R Z4785 u8 8) u72 72)⟩,⟨Z605,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u121 Z2977 121),(R Z5363 u36 36)⟩,⟨(R u16 Z790 16),(R (R Z2219 u108 108) u123 123),(R u56 Z3269 56),Z6931⟩,⟨(R Z1170 u21 21),(R (R Z2483 u80 80) u108 108),Z3670,Z7242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7350,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1251 u72 72) u86 86) u120 120),(R u98 Z2579 98),Z3859⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z7656,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1523,(R u56 Z2811 56),(R (R Z4886 u8 8) u72 72)⟩,⟨(R u16 Z675 16),(R u98 Z1856 98),(R u121 Z3142 121),Z6744⟩,⟨(R Z935 u86 86),(R Z2351 u38 38),(R Z3311 u120 120),(R (R Z7020 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7499 u21 21) u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2630,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z492,(R (R Z7779 u44 44) u108 108),Z492,Z492⟩,(R u91 Z1580 91),(R u56 Z2867 56),(R Z4952 u86 86)⟩,⟨Z705,(R u37 Z1973 37),Z3199,(R (R Z6817 u21 21) u85 85)⟩,⟨Z1008,Z2403,Z3385,(R (R Z7103 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7574 u21 21) u85 85),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1424 91),(R u56 Z2660 56),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z7824 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1643,(R u121 Z2933 121),(R (R Z5092 u36 36) u86 86)⟩,⟨Z764,Z2136,Z3247,Z6885⟩,⟨Z1108,(R u16 Z2439 16),Z3579,Z7177⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1502,(R u101 Z2734 101),(R (R Z4797 u8 8) u72 72)⟩,⟨(R (R Z617 u80 80) u108 108),Z1765,(R u121 Z2981 121),Z5405⟩,⟨Z830,(R u37 Z2278 37),Z3274,(R (R Z6960 u21 21) u85 85)⟩,⟨Z1183,(R u121 Z2516 121),Z3696,(R (R Z7274 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15141 ok15141)
